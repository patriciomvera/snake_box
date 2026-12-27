import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22658 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 8855419026968287068190) (lf 1597579) (lf 1597579)) (node (lf 3288719377) (lf 1098962979258777626) (lf 3288719377) (lf 3288719377)) (lf 1098999269854716100) (lf 1144052860663316666)) (node (node (lf 113810124955787) (lf 9372026971011221946454) (lf 113810124955787) (lf 113810124955787)) (node (lf 1531963) (lf 134153572876356) (lf 1531963) (lf 1531963)) (lf 6376087631) (lf 3473693)) (node (node (lf 6107389979) (lf 17248337958) (lf 6107389979) (lf 6107389979)) (lf 1450145) (lf 62129453998121) (lf 3473761)) (node (node (lf 100617059377319) (lf 1125974681821003784) (lf 100617059377319) (lf 100617059377319)) (lf 981897982156300482) (lf 137455464251635) (lf 918841538850160698))) (node (node (node (lf 109962438312073) (lf 7600977387255553949740) (lf 109962438312073) (lf 109962438312073)) (node (lf 16174686353) (lf 91270471270436) (lf 16174686353) (lf 16174686353)) (lf 8120901705) (lf 17114816759)) (node (node (lf 97316511015053) (lf 17248092168) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094009373) (lf 127556905664586) (lf 4094009373) (lf 4094009373)) (lf 761945) (lf 3326247)) (node (node (lf 10478164998020239958028) (lf 1157560357318737988) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1026932878649893058) (lf 9150634525732254580904) (lf 3244397)) (node (node (lf 128104984289447) (lf 9076897037348888281096) (lf 128104984289447) (lf 128104984289447)) (lf 990906280989769924) (lf 9298276040563618513108) (lf 8043699229632225706000))) (node (node (node (lf 42334217805837) (lf 9371846809433940754486) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443220149) (lf 909818391442309158) (lf 16443220149) (lf 16443220149)) (lf 67626072629275) (lf 3187075)) (node (node (lf 14228357272) (lf 141296640294924) (lf 14228357272) (lf 14228357272)) (node (lf 4228243487) (lf 137455463252086) (lf 4228243487) (lf 4228243487)) (lf 2105553) (lf 3547567)) (node (node (lf 122606218076303) (lf 17248878696) (lf 122606218076303) (lf 122606218076303)) (lf 40136939708425) (lf 13429788191944845393964) (lf 3408249)) (node (node (lf 11745468555) (lf 127552744914956) (lf 11745468555) (lf 11745468555)) (lf 14966972615) (lf 9372063017957968363734) (lf 9371657643955939688476))) (node (node (node (lf 918828891648401546) (lf 9371864833728054919240) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639449) (lf 15570108466) (lf 3825639449) (lf 3825639449)) (lf 8389369941) (lf 3326221)) (node (node (lf 1515673) (lf 10335035418) (lf 1515673) (lf 1515673)) (lf 1056831) (lf 16443547813) (lf 3162443)) (node (node (lf 29140078370853) (lf 141304022384748) (lf 29140078370853) (lf 29140078370853)) (lf 128107668906181) (lf 13577380161131920359472) (lf 3506559)) (node (node (lf 846773498580074636) (lf 9224281842053018107918) (lf 846773498580074636) (lf 846773498580074636)) (lf 14027432137) (lf 136905641107641) (lf 9298140883638609985564)))) (node (node (node (node (lf 40133852274697) (lf 9372026940224896368670) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 882790196608270362) (lf 3288670225) (lf 3288670225)) (lf 16577667287) (lf 68727732084845)) (node (node (lf 927837190414786698) (lf 9372063014101892137072) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107355) (lf 1126007667170312260) (lf 12685107355) (lf 12685107355)) (lf 8523603999) (lf 3408159)) (node (node (lf 120407194820747) (lf 141300800766002) (lf 120407194820747) (lf 120407194820747)) (lf 1614019) (lf 1621361843598065704) (lf 3162467)) (node (node (lf 126456052433063) (lf 111059801817096) (lf 126456052433063) (lf 126456052433063)) (lf 1679437) (lf 68727597867061) (lf 1144052856904466556))) (node (node (node (lf 1155211) (lf 9372026947921477763116) (lf 1155211) (lf 1155211)) (node (lf 7717953587) (lf 111061680865316) (lf 7717953587) (lf 7717953587)) (lf 14564384969) (lf 17114783967)) (node (node (lf 114908697043081) (lf 1157560353292206088) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107373) (lf 137452510462026) (lf 12685107373) (lf 12685107373)) (lf 1827037) (lf 3391789)) (node (node (lf 12684861581) (lf 1157552660871446598) (lf 12684861581) (lf 12684861581)) (lf 47834058006599) (lf 7315742795) (lf 3441009)) (node (node (lf 128104984289445) (lf 693631311784656908) (lf 128104984289445) (lf 128104984289445)) (lf 990906280989720716) (lf 9298276040562678857908) (lf 6862891440528599253016))) (node (node (node (lf 86321394720907) (lf 9372062982216054931510) (lf 86321394720907) (lf 86321394720907)) (node (lf 34638307680295) (lf 134151559610406) (lf 34638307680295) (lf 34638307680295)) (lf 122610245001371) (lf 3416479)) (node (node (lf 14429708441) (lf 1157509776159227918) (lf 14429708441) (lf 14429708441)) (lf 12819325087) (lf 23757471850) (lf 3260741)) (node (node (lf 14966841503) (lf 17248977012) (lf 14966841503) (lf 14966841503)) (lf 99135754527527676485861384) (lf 16174932143) (lf 3506553)) (node (node (lf 12483674284) (lf 137448349712396) (lf 12483674284) (lf 12483674284)) (lf 5436465229) (lf 9372063017957162926262) (lf 7600896313666168111132))) (node (node (node (lf 25840603766799) (lf 8043708269816829296716) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639513) (lf 16778215474) (lf 8120639513) (lf 8120639513)) (lf 8389369885) (lf 3375377)) (node (node (lf 12416393353) (lf 1157552657918656538) (lf 12416393353) (lf 12416393353)) (lf 1564861) (lf 16577798375) (lf 3342667)) (node (node (lf 160532187676709) (lf 76974940848136) (lf 160532187676709) (lf 160532187676709)) (lf 128107668906121) (lf 16174948529) (lf 878300893584719896)) (node (node (lf 1450159) (lf 135249460641806) (lf 1450159) (lf 1450159)) (lf 14027399313) (lf 2056315) (lf 8043564129339985739806)))) (node (node (node (node (lf 1188989886728896521) (lf 9371765736944066543656) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702697) (lf 111061009776666) (lf 11879702697) (lf 11879702697)) (lf 16577650887) (lf 114852675792889672658288700)) (node (node (lf 26939175854093) (lf 141302814277665) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845889723) (lf 127556637229126) (lf 16845889723) (lf 16845889723)) (lf 14967070879) (lf 3227941)) (node (node (lf 981886983818403978) (lf 17247862834) (lf 981886983818403978) (lf 981886983818403978)) (lf 46734412161093) (lf 128108474212521) (lf 3309923)) (node (node (lf 57727112241189) (lf 9076707886164538376200) (lf 57727112241189) (lf 57727112241189)) (lf 59928551661581) (lf 13724936101522781667380) (lf 7526983229984559317008))) (node (node (node (lf 13624270987) (lf 9372080992216517935150) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 135250937036836) (lf 64324987412517) (lf 64324987412517)) (lf 14564368537) (lf 1056895)) (node (node (lf 7674638256168252850312) (lf 1157515273583230988) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058205) (lf 134155988795496) (lf 12685058205) (lf 12685058205)) (lf 1826977) (lf 3506485)) (node (node (lf 34636696870927) (lf 1157562556476244038) (lf 34636696870927) (lf 34636696870927)) (lf 118211393167559) (lf 68726792478765) (lf 3539313)) (node (node (lf 128105521160329) (lf 9395650572) (lf 128105521160329) (lf 128105521160329)) (lf 114912858300615) (lf 65428660084791) (lf 9371765728147973521432))) (node (node (node (lf 112710479093899) (lf 8043708259921224646714) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577405111) (lf 891820483057057842) (lf 16577405111) (lf 16577405111)) (lf 999920078253801626) (lf 3547567)) (node (node (lf 117659959279768) (lf 1157552657113350158) (lf 117659959279768) (lf 117659959279768)) (lf 17114325175) (lf 1990887) (lf 3211591)) (node (node (lf 270365) (lf 16778535034) (lf 270365) (lf 270365)) (lf 110514274869385) (lf 139654084739246) (lf 3244411)) (node (node (lf 1417261) (lf 90169483231246) (lf 1417261) (lf 1417261)) (lf 7583965261) (lf 113643749955258445950943288) (lf 9297996768450533867548))) (node (node (node (lf 1215997190170869775) (lf 9372026965513663807564) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622839) (lf 1126034055449444402) (lf 16711622839) (lf 16711622839)) (lf 14832853149) (lf 3490065)) (node (node (lf 32437673631771) (lf 1157536165915082788) (lf 32437673631771) (lf 32437673631771)) (lf 2105535) (lf 1892551) (lf 3539285)) (node (node (lf 98967590600869) (lf 9224065665972369047560) (lf 98967590600869) (lf 98967590600869)) (lf 8560262142083443753096) (lf 8255348851) (lf 918841537910636588)) (node (node (lf 11745419407) (lf 90170288537626) (lf 11745419407) (lf 11745419407)) (lf 64327672045637) (lf 68727732068443) (lf 8855274911780210950174)))) (node (node (node (node (lf 110512261243017) (lf 9372026945722454507560) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 135250265948186) (lf 11879686289) (lf 11879686289)) (lf 5973401625) (lf 1153060609606779068)) (node (node (lf 82209907429036952849072140) (lf 1157502079175065608) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 137452242026566) (lf 4094124061) (lf 4094124061)) (lf 17114587343) (lf 3162407)) (node (node (lf 10478020867438799962124) (lf 13154656324) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 178126521466949) (lf 136904835670185) (lf 3309929)) (node (node (lf 97318121824421) (lf 134149546344456) (lf 97318121824421) (lf 97318121824421)) (lf 112713566560397) (lf 139104933028021) (lf 7527055287578597376016))) (node (node (node (lf 1155085) (lf 9372026952319524274228) (lf 1155085) (lf 1155085)) (node (lf 12416622757) (lf 91266713272358) (lf 12416622757) (lf 12416622757)) (lf 1794139) (lf 2105599)) (node (node (lf 14295474329) (lf 1157536164304470028) (lf 14295474329) (lf 14295474329)) (node (lf 16980091037) (lf 16509747308) (lf 16980091037) (lf 16980091037)) (lf 1810593) (lf 3408193)) (node (node (lf 86441664369572614550798350) (lf 141300801044554) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1646665) (lf 62129722466349) (lf 3211639)) (node (node (lf 8560118005452542083208) (lf 108861046964236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13893198023) (lf 140204444672183) (lf 9372080980121890029592))) (node (node (node (lf 112711552868493) (lf 9298140900131284402234) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287311014) (lf 1098987168514752562) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1126021967331803290) (lf 3326217)) (node (node (lf 1261056277933719577) (lf 1157562552718147598) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 9371806279240076607646) (lf 16443580645) (lf 3342663)) (node (node (lf 1319069) (lf 1157560359734657128) (lf 1319069) (lf 1319069)) (lf 119310502125705) (lf 1974385) (lf 3441021)) (node (node (lf 11879686285) (lf 107761669537806) (lf 11879686285) (lf 11879686285)) (lf 14027448525) (lf 136905775554793) (lf 8043708243428550230044))) (node (node (node (lf 96216999387275) (lf 9298140911126400680014) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416524441) (lf 909834884116725828) (lf 12416524441) (lf 12416524441)) (lf 16980353229) (lf 3490073)) (node (node (lf 50031738724379) (lf 1157562554194542628) (lf 50031738724379) (lf 50031738724379)) (lf 2105533) (lf 15503777959) (lf 3318163)) (node (node (lf 1368103) (lf 747672312182259720) (lf 1368103) (lf 1368103)) (lf 1486246157188956235) (lf 8255332403) (lf 981891933230809140)) (node (node (lf 1433743) (lf 882790193923768346) (lf 1433743) (lf 1433743)) (lf 14564368581) (lf 114248139091603013226938426) (lf 7600977379558972555294))))) (node (node (node (node (node (lf 1589386) (lf 9150566932148176764958) (lf 1589386) (lf 1589386)) (node (lf 7583703087) (lf 1107970178647736346) (lf 7583703087) (lf 7583703087)) (lf 1761367) (lf 1135045111048782010)) (node (node (lf 113811198828687) (lf 9372081014206750490710) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624059232283) (lf 135253084520516) (lf 67624059232283) (lf 67624059232283)) (lf 6376054863) (lf 3490077)) (node (node (lf 87421711769739) (lf 141298385125414) (lf 87421711769739) (lf 87421711769739)) (lf 2105521) (lf 66527500509225) (lf 3490145)) (node (node (lf 1035927981531660455) (lf 7453367386077380771848) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 927853687049044106) (lf 2007157) (lf 981891933633462330))) (node (node (node (lf 900812294652559497) (lf 8043699245025388494892) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3691421747) (lf 11006263332) (lf 3691421747) (lf 3691421747)) (lf 5973286937) (lf 140204578889919)) (node (node (lf 97316511015049) (lf 1157552656710696968) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107757) (lf 13556875338) (lf 8389107757) (lf 8389107757)) (lf 761937) (lf 3424553)) (node (node (lf 10537361549) (lf 13288128545) (lf 10537361549) (lf 10537361549)) (lf 1026937276696404162) (lf 9150666052579047833768) (lf 3309933)) (node (node (lf 128105521160359) (lf 9224479997138087886856) (lf 128105521160359) (lf 128105521160359)) (lf 936861435992506508) (lf 9298276040563618513076) (lf 9371864802941729341456))) (node (node (node (lf 1207006483456327693) (lf 9371864823832450269238) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16443154597) (lf 9224281855247157641254) (lf 16443154597) (lf 16443154597)) (lf 138003542139083) (lf 3219847)) (node (node (lf 14228553880) (lf 1157559254048997388) (lf 14228553880) (lf 14228553880)) (node (lf 8523341855) (lf 9224480056511715786868) (lf 8523341855) (lf 8523341855)) (lf 1712289) (lf 3178821)) (node (node (lf 122608365592731) (lf 1319020) (lf 122608365592731) (lf 122608365592731)) (lf 57729259986953) (lf 17114734823) (lf 3424633)) (node (node (lf 12550774923) (lf 9396125708) (lf 12550774923) (lf 12550774923)) (lf 13893165199) (lf 9372063017957968363702) (lf 6715398554930970476572))) (node (node (node (lf 918828892453707914) (lf 9372026963314640552008) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639541) (lf 884786) (lf 8120639541) (lf 8120639541)) (lf 6241820701) (lf 3211535)) (node (node (lf 1777817) (lf 10805788698) (lf 1777817) (lf 1777817)) (lf 499769) (lf 15369543845) (lf 3195211)) (node (node (lf 1315079681447624741) (lf 1157560360539963508) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 119310502109321) (lf 111225898279994892218925104) (lf 3539327)) (node (node (lf 1433647) (lf 127552879132686) (lf 1433647) (lf 1433647)) (lf 16174948557) (lf 9445854497302812229816) (lf 9371927859933582409756)))) (node (node (node (node (lf 40134926016521) (lf 9372080983420424912926) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 108861986488346) (lf 7583703081) (lf 7583703081)) (lf 135804653068487) (lf 68727732084829)) (node (node (lf 927837191354310794) (lf 9372081028500401651824) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16845873339) (lf 111063962566726) (lf 16845873339) (lf 16845873339)) (lf 14967070935) (lf 3473695)) (node (node (lf 837756402579759242) (lf 1318962) (lf 837756402579759242) (lf 837756402579759242)) (lf 1630403) (lf 128108608430249) (lf 3195235)) (node (node (lf 1384489) (lf 8560199052099731406856) (lf 1384489) (lf 1384489)) (lf 59928551710789) (lf 66528305913909) (lf 6862891436130552741904))) (node (node (node (lf 13624254603) (lf 9372080991117006307372) (lf 13624254603) (lf 13624254603)) (node (lf 7717969971) (lf 127554355527716) (lf 7717969971) (lf 7717969971)) (lf 16711885015) (lf 17114783935)) (node (node (lf 6493974569610265067656) (lf 1157503178955145228) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107357) (lf 1044946171472969802) (lf 12685107357) (lf 12685107357)) (lf 1827033) (lf 3391797)) (node (node (lf 14832345229) (lf 141300532609094) (lf 14832345229) (lf 14832345229)) (lf 179225630408775) (lf 8255266891) (lf 3457393)) (node (node (lf 101716168319113) (lf 84671790792716) (lf 101716168319113) (lf 101716168319113)) (lf 1695823) (lf 2023543) (lf 8043483061248158040088))) (node (node (node (lf 95117487743115) (lf 9372080996614564446262) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258023) (lf 135251071254566) (lf 65424633258023) (lf 65424633258023)) (lf 138003676356763) (lf 3449251)) (node (node (lf 14429905049) (lf 1157536164438687758) (lf 14429905049) (lf 14429905049)) (lf 17114325179) (lf 1892581) (lf 3293509)) (node (node (lf 8191210140627843104910) (lf 16509747233) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912455614661) (lf 15503843503) (lf 3539321)) (node (node (lf 11678351498) (lf 1125976880844734476) (lf 11678351498) (lf 11678351498)) (lf 5436465225) (lf 9372058511608756486326) (lf 8043618171436002656284))) (node (node (node (lf 43432789811215) (lf 9371900864724097204300) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639157) (lf 1099005860212703282) (lf 12416639157) (lf 12416639157)) (lf 14832853205) (lf 3408145)) (node (node (lf 14564139161) (lf 141297579819034) (lf 14564139161) (lf 14564139161)) (lf 1564857) (lf 15638257863) (lf 3391829)) (node (node (lf 99517413531813) (lf 78074452492296) (lf 99517413531813) (lf 99517413531813)) (lf 8560262142083443769540) (lf 1153054011328954544) (lf 981891931620196380)) (node (node (lf 11879702695) (lf 137448483930126) (lf 11879702695) (lf 11879702695)) (lf 16174948497) (lf 69827377979507) (lf 9371765731446508404766)))) (node (node (node (node (lf 1188989886728962057) (lf 8043618178033072422952) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879702673) (lf 127553684439066) (lf 11879702673) (lf 11879702673)) (lf 1108007568621101254) (lf 114852675792889672121417788)) (node (node (lf 44531361898509) (lf 17247862817) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001528610971) (lf 13288439878) (lf 138001528610971) (lf 138001528610971)) (lf 14967038159) (lf 3260709)) (node (node (lf 981886983952621706) (lf 141303619682354) (lf 981886983952621706) (lf 981886983952621706)) (lf 1459212463857270853) (lf 136905372803273) (lf 3342691)) (node (node (lf 57727112241161) (lf 9224281838754483224584) (lf 57727112241161) (lf 57727112241161)) (lf 114912724082885) (lf 134706483601589) (lf 8043492064049366286352))) (node (node (node (lf 1269899) (lf 9371765743541136310324) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 137449960325156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16711885001) (lf 1056893)) (node (node (lf 7674638256168252833928) (lf 141296639819788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091061) (lf 135255500439656) (lf 16980091061) (lf 16980091061)) (lf 1810649) (lf 3359031)) (node (node (lf 52228882915343) (lf 13557309514) (lf 52228882915343) (lf 52228882915343)) (lf 1035941177416278210) (lf 59930564993069) (lf 3195253)) (node (node (lf 6789194545579406164104) (lf 76973062111244) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027448523) (lf 13798705064518622036022) (lf 8043618169236979400728))) (node (node (node (lf 112711552835723) (lf 8043735281518988918842) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819292327) (lf 13153894450) (lf 12819292327) (lf 12819292327)) (lf 1126021967399051418) (lf 3178761)) (node (node (lf 14362787992) (lf 141296774512654) (lf 14362787992) (lf 14362787992)) (lf 12819226783) (lf 1892547) (lf 3227975)) (node (node (lf 270361) (lf 17249026170) (lf 270361) (lf 270361)) (lf 128107132035271) (lf 131956832059566) (lf 3342715)) (node (node (lf 59926403915789) (lf 91268994875406) (lf 59926403915789) (lf 59926403915789)) (lf 7583965257) (lf 113643749955258445950812216) (lf 9371783744745506291740))) (node (node (node (lf 1216014783430656015) (lf 9372062994310682837068) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622761) (lf 1126035154961088562) (lf 12416622761) (lf 12416622761)) (lf 14832804045) (lf 3408153)) (node (node (lf 50029859676187) (lf 11007172644) (lf 50029859676187) (lf 50029859676187)) (lf 1548473) (lf 1892519) (lf 3424599)) (node (node (lf 125355869667493) (lf 90169080578056) (lf 125355869667493) (lf 125355869667493)) (lf 1663051) (lf 7852679219) (lf 981891932693938220)) (node (node (lf 1433767) (lf 7305658335394219212826) (lf 1433767) (lf 1433767)) (lf 1531274456747122756) (lf 68727731871803) (lf 9150422816960100646942)))) (node (node (node (node (lf 92369178460297) (lf 9372080988917983051816) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686381) (lf 137449289236506) (lf 16174686381) (lf 16174686381)) (lf 5973385289) (lf 1153060609204125884)) (node (node (lf 82209907429036952849072136) (lf 1157532865501102088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 1126008766681940038) (lf 4094074925) (lf 4094074925)) (lf 14966972575) (lf 3211559)) (node (node (lf 10478164982626875817996) (lf 1157552660737228868) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 117111747322053) (lf 9150666052579048063176) (lf 3342697)) (node (node (lf 101716168335525) (lf 135249057988616) (lf 101716168335525) (lf 101716168335525)) (lf 121509793849485) (lf 136905641074869) (lf 9371765723749927010320))) (node (node (node (lf 24740957921293) (lf 9372080995515052818484) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 107763280150566) (lf 134702591025317) (lf 134702591025317)) (lf 67626206978123) (lf 2105597)) (node (node (lf 14295670937) (lf 10805673996) (lf 14295670937) (lf 14295670937)) (node (lf 4228341791) (lf 16778215532) (lf 4228341791) (lf 4228341791)) (lf 1777873) (lf 3440961)) (node (node (lf 10551960982613844549646) (lf 1157560357721391178) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 44535120453701) (lf 68726792233005) (lf 3252619)) (node (node (lf 8560118009301034123400) (lf 111060070252556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14966972619) (lf 136905775308983) (lf 6862900449926877265948))) (node (node (node (lf 112711552966797) (lf 9371927876426256826426) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 13556596786) (lf 3825655861) (lf 3825655861)) (lf 6241869909) (lf 3178765)) (node (node (lf 10330573028833030774792) (lf 1157515274522755098) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 516157) (lf 15638241477) (lf 3457353)) (node (node (lf 1319065) (lf 134151224066156) (lf 1319065) (lf 1319065)) (lf 128106595147913) (lf 62129722695761) (lf 3506557)) (node (node (lf 12684992677) (lf 108861181181966) (lf 12684992677) (lf 12684992677)) (lf 14027448521) (lf 136905775554777) (lf 8043744272225569259548))) (node (node (node (lf 113809185431691) (lf 9372081009808703979598) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622825) (lf 9224281871739832057924) (lf 16711622825) (lf 16711622825)) (lf 14832738461) (lf 3522841)) (node (node (lf 3959676955) (lf 1157532867514368038) (lf 3959676955) (lf 3959676955)) (lf 1515697) (lf 1908841) (lf 3375457)) (node (node (lf 161631296618535) (lf 9127215112) (lf 161631296618535) (lf 161631296618535)) (lf 1486246157188972619) (lf 16577896691) (lf 1116999922052169780)) (node (node (lf 12819226791) (lf 891797393312727066) (lf 12819226791) (lf 12819226791)) (lf 16443449557) (lf 114248065300118170422165562) (lf 8043699237328807100446))))) (node (node (node (node (node (lf 1122313) (lf 9298140884738121613342) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 107762474844186) (lf 3288702993) (lf 3288702993)) (lf 1540295950055702615) (lf 1144052310303523002)) (node (node (lf 783713206245908618) (lf 9372026973210245202010) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67624193450011) (lf 137452107808836) (lf 67624193450011) (lf 67624193450011)) (lf 6376054815) (lf 3522845)) (node (node (lf 120407194837147) (lf 1157559255793827878) (lf 120407194837147) (lf 120407194837147)) (lf 2105505) (lf 1621361844068098088) (lf 3514795)) (node (node (lf 126455515512999) (lf 107761266884616) (lf 126455515512999) (lf 126455515512999)) (lf 981896882577490058) (lf 64329148440629) (lf 1144026468625399884))) (node (node (node (lf 9597722763) (lf 9371864818334892130348) (lf 9597722763) (lf 9597722763)) (node (lf 63225610018867) (lf 107763145932836) (lf 63225610018867) (lf 63225610018867)) (lf 8120901657) (lf 17114816703)) (node (node (lf 114908697059465) (lf 141296371859464) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107741) (lf 134153975529546) (lf 8389107741) (lf 8389107741)) (lf 729169) (lf 3457321)) (node (node (lf 12684861595) (lf 13288874054) (lf 12684861595) (lf 12684861595)) (lf 1026937276964839618) (lf 9150666052578913616040) (lf 3285391)) (node (node (lf 128104447402121) (lf 5682236762817187397644) (lf 128104447402121) (lf 128104447402121)) (lf 990906280989769868) (lf 9298276040563618382004) (lf 9372026932528314974224))) (node (node (node (lf 1207006484530069517) (lf 9371900852629469298742) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1098981675520925860) (lf 127554489745446) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 138003542139035) (lf 3318163)) (node (node (lf 14228553884) (lf 1157560353560641548) (lf 14228553884) (lf 14228553884)) (lf 12819325111) (lf 9445732885817342951584) (lf 3195205)) (node (node (lf 12819095695) (lf 2105452) (lf 12819095695) (lf 12819095695)) (lf 57729259970569) (lf 17114734799) (lf 3449251)) (node (node (lf 12550791307) (lf 134149814779916) (lf 12550791307) (lf 12550791307)) (lf 14966972559) (lf 9372063017957968232630) (lf 6862972507520915324956))) (node (node (node (lf 918828892453732493) (lf 9372062992111659581512) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825541145) (lf 16375513138) (lf 3825541145) (lf 3825541145)) (lf 8389369933) (lf 3244303)) (node (node (lf 12416393353) (lf 10335821850) (lf 12416393353) (lf 12416393353)) (lf 466993) (lf 1099005867796758692) (lf 3244363)) (node (node (lf 160531650773029) (lf 1157562559697469558) (lf 160531650773029) (lf 160531650773029)) (lf 128106595131529) (lf 16175145169) (lf 878294296514854936)) (node (node (lf 11879702695) (lf 9530343438) (lf 11879702695) (lf 11879702695)) (lf 14027432081) (lf 9445854497302006923448) (lf 9372026939125384740892)))) (node (node (node (node (lf 40134926082057) (lf 6862963506918730334248) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 8560181047596826542106) (lf 7583703057) (lf 7583703057)) (lf 14967038151) (lf 68727732084797)) (node (node (lf 1187857) (lf 9372081032898448162936) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 909835983628353606) (lf 138001394393243) (lf 138001394393243)) (lf 14967070927) (lf 3178789)) (node (node (lf 981871590655615114) (lf 2105394) (lf 981871590655615114) (lf 981871590655615114)) (lf 1663171) (lf 132506789388457) (lf 3228003)) (node (node (lf 26940786663461) (lf 909801898767892488) (lf 26940786663461) (lf 26940786663461)) (lf 42336231399437) (lf 13724936103172250681396) (lf 8043483056850111528976))) (node (node (node (lf 10403045515) (lf 8043618181331607306286) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 11006738468) (lf 1482805) (lf 1482805)) (lf 14564368585) (lf 9445881521099733975230)) (node (node (lf 7674566190327676371080) (lf 1157509776025010188) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091067) (lf 1126010965705195594) (lf 16980091067) (lf 16980091067)) (lf 1827025) (lf 3424565)) (node (node (lf 8117414157133615939724) (lf 1157559257941311558) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 179226167279687) (lf 68727060930667) (lf 3482023)) (node (node (lf 128105521160357) (lf 90169349013516) (lf 128105521160357) (lf 128105521160357)) (lf 44535523139655) (lf 69827109511223) (lf 6862900447727854010392))) (node (node (node (lf 112709673787531) (lf 8043681238323460374586) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512784544570728498) (lf 137450094542886) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 138003407790235) (lf 3482023)) (node (node (lf 12215107736) (lf 10805690382) (lf 12215107736) (lf 12215107736)) (lf 12819292335) (lf 1990885) (lf 3342661)) (node (node (lf 1318945) (lf 16510099574) (lf 1318945) (lf 1318945)) (lf 119310502125765) (lf 17114456239) (lf 3187075)) (node (node (lf 12483657866) (lf 693632411296284686) (lf 12483657866) (lf 12483657866)) (lf 7583965263) (lf 2039929) (lf 8855274910680699322396))) (node (node (node (lf 43433863553039) (lf 8855419052257054507084) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 137447141638194) (lf 12416639145) (lf 12416639145)) (lf 14832853197) (lf 3440913)) (node (node (lf 1269787) (lf 1157559254988521498) (lf 1269787) (lf 1269787)) (lf 1564849) (lf 15638257831) (lf 3424597)) (node (node (lf 125906229469349) (lf 693629112761401352) (lf 125906229469349) (lf 125906229469349)) (lf 7969930299079227113608) (lf 1990771) (lf 981891932425502760)) (node (node (lf 11879702671) (lf 1125977980356362254) (lf 11879702671) (lf 11879702671)) (lf 1744981) (lf 69827377979483) (lf 7600896314765679738910)))) (node (node (node (node (lf 110511187435657) (lf 9371846801737359360040) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686383) (lf 10335649818) (lf 16174686383) (lf 16174686383)) (lf 5973401685) (lf 114852675792886373586534460)) (node (node (lf 26939175854089) (lf 141303619682337) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845856923) (lf 134153707094086) (lf 16845856923) (lf 16845856923)) (lf 17114587351) (lf 3309861)) (node (node (lf 1286173) (lf 141304022384690) (lf 1286173) (lf 1286173)) (lf 178125984563269) (lf 136905372803241) (lf 3178857)) (node (node (lf 57727112224777) (lf 127552476479496) (lf 57727112224777) (lf 57727112224777)) (lf 114912724082829) (lf 139104933028069) (lf 8043537100045640073232))) (node (node (node (lf 13624369291) (lf 8043618184630142189620) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136882) (lf 909818389160411174) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14564270233) (lf 1056889)) (node (node (lf 417819) (lf 1157532865769537548) (lf 417819) (lf 417819)) (node (lf 12684992669) (lf 137454523727976) (lf 12684992669) (lf 12684992669)) (lf 1810641) (lf 3522871)) (node (node (lf 52231030431771) (lf 17248632906) (lf 52231030431771) (lf 52231030431771)) (lf 1035945575462789314) (lf 68727060930637) (lf 3277173)) (node (node (lf 8560118009301034123428) (lf 1125976880844259340) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14027448519) (lf 13798732086116386258998) (lf 9371864807339775852568))) (node (node (node (lf 95118293082253) (lf 8855419042361449857082) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577454263) (lf 1107993268392067122) (lf 16577454263) (lf 16577454263)) (lf 9224371956933029609626) (lf 3211529)) (node (node (lf 14362787998) (lf 1157559254183215118) (lf 14362787998) (lf 14362787998)) (lf 17114325167) (lf 1990851) (lf 3260743)) (node (node (lf 270353) (lf 141302814310504) (lf 270353) (lf 270353)) (lf 114912455614601) (lf 139654084542638) (lf 3391869)) (node (node (lf 90673421238059478307602444) (lf 9529868302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5436416017) (lf 113643749955258445145505848) (lf 7600977378459460927516))) (node (node (node (lf 1216014783430770703) (lf 9372081008709192351820) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 108864805060676) (lf 12416622745) (lf 12416622745)) (lf 16980353237) (lf 3424537)) (node (node (lf 3959660571) (lf 1157552658589745188) (lf 3959660571) (lf 3959660571)) (lf 1548465) (lf 16577781959) (lf 3490135)) (node (node (lf 125356406538405) (lf 7453232278088559411208) (lf 125356406538405) (lf 125356406538405)) (lf 58829174317131) (lf 8255365235) (lf 1116999921515298860)) (node (node (lf 12819226767) (lf 91269800181786) (lf 12819226767) (lf 12819226767)) (lf 1531287651155116117) (lf 69827243696219) (lf 9297996769550045495326)))) (node (node (node (node (lf 109961364504713) (lf 9371765739143089799212) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879653521) (lf 1125984577426128922) (lf 11879653521) (lf 11879653521)) (lf 8120901717) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849055752) (lf 1157533965012746248) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 9076897071433748742214) (lf 4094074909) (lf 4094074909)) (lf 17114587295) (lf 3227943)) (node (node (lf 10478164998020239958042) (lf 141300398391364) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 125907840344261) (lf 9150666052579048063144) (lf 3178861)) (node (node (lf 92919941079177) (lf 137448081276936) (lf 92919941079177) (lf 92919941079177)) (lf 114912724033677) (lf 139104664461493) (lf 8043618164838932889616))) (node (node (node (lf 42333143965709) (lf 8043618185729653817398) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187381) (lf 108862791794726) (lf 16443187381) (lf 16443187381)) (lf 67626206978075) (lf 2105593)) (node (node (lf 14295670941) (lf 17248124940) (lf 14295670941) (lf 14295670941)) (node (lf 4228309039) (lf 135256305746036) (lf 4228309039) (lf 4228309039)) (lf 2105561) (lf 3506497)) (node (node (lf 10671579279) (lf 1157562556744679498) (lf 10671579279) (lf 10671579279)) (lf 48933166964805) (lf 13429788193594314408012) (lf 3277175)) (node (node (lf 8560118009301034107016) (lf 909804097791148044) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 122609439694991) (lf 140204310192311) (lf 8043492070646436053020))) (node (node (node (lf 774704907479523466) (lf 9372026955618059157562) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655833) (lf 111057922768946) (lf 3825655833) (lf 3825655833)) (lf 6241869853) (lf 3244301)) (node (node (lf 10330573028833030774792) (lf 1157533966220705818) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 516153) (lf 15638241445) (lf 3490121)) (node (node (lf 1319057) (lf 141303619682412) (lf 1319057) (lf 1319057)) (lf 128107132035269) (lf 13577380161132188991536) (lf 3359103)) (node (node (lf 11611185293) (lf 111060204470286) (lf 11611185293) (lf 11611185293)) (lf 16174948559) (lf 136905775456441) (lf 8855419025868775440412))) (node (node (node (lf 113810124972175) (lf 9372026969911710318676) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 127556503011396) (lf 16711622809) (lf 16711622809)) (lf 16980353181) (lf 3391773)) (node (node (lf 6107160603) (lf 1157536166049300518) (lf 6107160603) (lf 6107160603)) (lf 1515681) (lf 66528037642313) (lf 3408225)) (node (node (lf 161631833489447) (lf 74774038855688) (lf 161631833489447) (lf 161631833489447)) (lf 120410416455883) (lf 16846332147) (lf 918841538581725238)) (node (node (lf 11745419407) (lf 10335174682) (lf 11745419407) (lf 11745419407)) (lf 14832804037) (lf 1144052860663513306) (lf 9371864810638310735902))))) (node (node (node (node (node (lf 22541666230281) (lf 9371927861033094037534) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 8560172040397571784730) (lf 7583703085) (lf 7583703085)) (lf 14564384967) (lf 2072701)) (node (node (lf 927828394321764490) (lf 9372081016405773746266) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 67623924949019) (lf 9224416979728653418564) (lf 67623924949019) (lf 67623924949019)) (lf 6375989279) (lf 3359007)) (node (node (lf 102815008776331) (lf 141300398063666) (lf 102815008776331) (lf 102815008776331)) (lf 9445588753034933305504) (lf 1621357445551554600) (lf 3539297)) (node (node (lf 126456052383911) (lf 108860778528776) (lf 126456052383911) (lf 126456052383911)) (lf 981897982089117834) (lf 68727597867093) (lf 1144046259834699888))) (node (node (node (lf 10403029131) (lf 8043708252224643252268) (lf 10403029131) (lf 10403029131)) (node (lf 63225878454323) (lf 108862657576996) (lf 63225878454323) (lf 63225878454323)) (lf 14564384981) (lf 140204578693311)) (node (node (lf 97316510998665) (lf 1157559253780561928) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107381) (lf 135253487173706) (lf 12685107381) (lf 12685107381)) (lf 106390194915959185433296928) (lf 3522857)) (node (node (lf 14832345243) (lf 13288611910) (lf 14832345243) (lf 14832345243)) (lf 1630279) (lf 8255283307) (lf 3408241)) (node (node (lf 97318121808009) (lf 78074720927756) (lf 97318121808009) (lf 97318121808009)) (lf 990904631520952460) (lf 9150688575524852891828) (lf 9372080975723843518480))) (node (node (node (lf 1207006484530167821) (lf 9372026953419035902006) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1499191) (lf 11140956198) (lf 1499191) (lf 1499191)) (lf 138003676356811) (lf 3350935)) (node (node (lf 12282224793) (lf 1157562552583929868) (lf 12282224793) (lf 12282224793)) (lf 12819325103) (lf 942187) (lf 3227973)) (node (node (lf 14966579343) (lf 16375881844) (lf 14966579343) (lf 14966579343)) (lf 99135754527527676485877768) (lf 17114734767) (lf 3473785)) (node (node (lf 102266259734666) (lf 135249326424076) (lf 102266259734666) (lf 102266259734666)) (lf 8191291231262545068174) (lf 9150697582724241866934) (lf 9371765730346996776988))) (node (node (node (lf 1171471) (lf 9372081006510169096264) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 16509747250) (lf 8120639529) (lf 8120639529)) (lf 6241755165) (lf 3293455)) (node (node (lf 14563877001) (lf 17248239642) (lf 14563877001) (lf 14563877001)) (lf 96718788214909369626001440) (lf 1908967) (lf 3293515)) (node (node (lf 160532187643941) (lf 7453115184498247565320) (lf 160532187643941) (lf 160532187643941)) (lf 128107132035209) (lf 16175145137) (lf 878296495538143256)) (node (node (lf 11879702671) (lf 134149948997646) (lf 11879702671) (lf 11879702671)) (lf 16174948553) (lf 9445854496202495295672) (lf 9372080982320913285148)))) (node (node (node (node (lf 1188989885655154697) (lf 9297933724652820332584) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702701) (lf 891797395863027738) (lf 11879702701) (lf 11879702701)) (lf 16577716439) (lf 68727732019293)) (node (node (lf 9346855575561) (lf 2105377) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325083) (lf 9224281872839343685702) (lf 12819325083) (lf 12819325083)) (lf 17114587355) (lf 3195173)) (node (node (lf 981886983952629915) (lf 141302814277682) (lf 981886983952629915) (lf 981886983952629915)) (lf 1613893) (lf 136904835899561) (lf 3260771)) (node (node (lf 22542605918217) (lf 9002920909869565952008) (lf 22542605918217) (lf 22542605918217)) (lf 59928551710733) (lf 13724918087124272185396) (lf 6862900443329807499280))) (node (node (node (lf 1171595) (lf 9372026949020989390894) (lf 1171595) (lf 1171595)) (node (lf 33538661834789) (lf 134151425392676) (lf 33538661834789) (lf 33538661834789)) (lf 16711885013) (lf 2105473)) (node (node (lf 7674638256168252850316) (lf 738678858970333196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 15570141288) (lf 12685058221) (lf 12685058221)) (lf 2105567) (lf 3473717)) (node (node (lf 1302559) (lf 1157560357452955718) (lf 1302559) (lf 1302559)) (lf 179226167328839) (lf 68726792478797) (lf 3506545)) (node (node (lf 128104447385737) (lf 91268860657676) (lf 128104447385737) (lf 128104447385737)) (lf 43435743043599) (lf 66528440148023) (lf 8043492068447412797464))) (node (node (node (lf 95118293049483) (lf 7600977394952135344186) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639143) (lf 1125991174495895590) (lf 12416639143) (lf 12416639143)) (lf 1126021967399051466) (lf 3514795)) (node (node (lf 14362591384) (lf 17248141326) (lf 14362591384) (lf 14362591384)) (lf 12819292319) (lf 1876163) (lf 3162439)) (node (node (lf 270367) (lf 16509837430) (lf 270367) (lf 270367)) (lf 128106595147973) (lf 139654084739278) (lf 3219847)) (node (node (lf 12483674250) (lf 84671925010446) (lf 12483674250) (lf 12483674250)) (lf 5436465169) (lf 66528440393833) (lf 9150422815860589019164))) (node (node (node (lf 43433863667727) (lf 9298140910026889052236) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639129) (lf 1108019656671526962) (lf 12416639129) (lf 12416639129)) (lf 16980353243) (lf 3457297)) (node (node (lf 2080612379) (lf 1157562553523453978) (lf 2080612379) (lf 2080612379)) (lf 1564833) (lf 2023655) (lf 3490133)) (node (node (lf 125906229502117) (lf 84671522357256) (lf 125906229502117) (lf 125906229502117)) (lf 8560262142083443769480) (lf 7986913395) (lf 1116999921246863400)) (node (node (lf 12819226791) (lf 7231862351899992031258) (lf 12819226791) (lf 12819226791)) (lf 64327403610181) (lf 69827377979451) (lf 8043618172535514284062)))) (node (node (node (node (lf 110512261177481) (lf 9371864816135868874792) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 134150754304026) (lf 11879686313) (lf 11879686313)) (lf 8120901719) (lf 139105067245757)) (node (node (lf 44531361898505) (lf 137449759055994) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004373065261210) (lf 135253218738246) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14967038111) (lf 3326245)) (node (node (lf 33537051025421) (lf 1157533969039278148) (lf 33537051025421) (lf 33537051025421)) (lf 178126521434181) (lf 132506789159081) (lf 3211625)) (node (node (lf 89464347826477860678565896) (lf 9127690248) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 121509793849541) (lf 139104933028053) (lf 8043555114444149587984))) (node (node (node (lf 1663115) (lf 9371864822732938641460) (lf 1663115) (lf 1663115)) (node (lf 11363716799950966136868) (lf 11140481062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16711884953) (lf 1056881)) (node (node (lf 12147990681) (lf 1157533965281181708) (lf 12147990681) (lf 12147990681)) (node (lf 16980091053) (lf 16375513196) (lf 16980091053) (lf 16980091053)) (lf 2105565) (lf 3350935)) (node (node (lf 10551960982613844549658) (lf 1157552661139882058) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 1035945575865442498) (lf 68727060930605) (lf 3342709)) (node (node (lf 8560081976655523119240) (lf 107761535320076) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122609439695047) (lf 140204444672215) (lf 9372026936926361485336))) (node (node (node (lf 112710479126669) (lf 9150566947541339553850) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577388711) (lf 13288128562) (lf 16577388711) (lf 16577388711)) (lf 1126020867820175514) (lf 3293449)) (node (node (lf 1253401) (lf 1157560353694859278) (lf 1253401) (lf 1253401)) (lf 17114325151) (lf 133056343867586) (lf 3293511)) (node (node (lf 1319071) (lf 1157559260223012968) (lf 1319071) (lf 1319071)) (lf 128107668906183) (lf 139653413453998) (lf 3416479)) (node (node (lf 11879686309) (lf 1125977980355887118) (lf 11879686309) (lf 11879686309)) (lf 7583965201) (lf 113643749955257345633878072) (lf 9371864809538799108124))) (node (node (node (lf 87420906365067) (lf 8855419053356566134862) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622837) (lf 111063828348996) (lf 16711622837) (lf 16711622837)) (lf 14832803997) (lf 3473689)) (node (node (lf 6107144219) (lf 1125990077601628196) (lf 6107144219) (lf 6107144219)) (lf 1548449) (lf 16577781927) (lf 3539287)) (node (node (lf 125356406571173) (lf 91268592222216) (lf 125356406571173) (lf 125356406571173)) (lf 1486246156383649867) (lf 7986896947) (lf 918841538447507508)) (node (node (lf 1564847) (lf 747682207786909722) (lf 1564847) (lf 1564847)) (lf 12544308438262711230532) (lf 69827243499579) (lf 9371783745845017919518)))) (node (node (node (node (lf 109962438246537) (lf 8043618180232095678508) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686377) (lf 9076897047244492931098) (lf 16174686377) (lf 16174686377)) (lf 5973385241) (lf 14093889002893577273406)) (node (node (lf 79724190736521) (lf 10805641224) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 9224480031222948347974) (lf 8389107765) (lf 8389107765)) (lf 778329) (lf 3309863)) (node (node (lf 85837127663781805736280076) (lf 1157559257807093828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 125908377215173) (lf 8855486620552901755048) (lf 3195245)) (node (node (lf 128104447402149) (lf 9224416946743304585224) (lf 128104447402149) (lf 128104447402149)) (lf 121509793800333) (lf 134705544077493) (lf 7600977371862391160848))) (node (node (node (lf 42334217707533) (lf 9371783759039157452854) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058213) (lf 111061815083046) (lf 12685058213) (lf 12685058213)) (lf 67626341195803) (lf 2105585)) (node (node (lf 12080873624) (lf 1157552656979132428) (lf 12080873624) (lf 12080873624)) (node (lf 4228309023) (lf 137455329034356) (lf 4228309023) (lf 4228309023)) (lf 1777825) (lf 3522881)) (node (node (lf 12819095707) (lf 15570575464) (lf 12819095707) (lf 12819095707)) (lf 57729259987013) (lf 13429734148749316948012) (lf 3375481)) (node (node (lf 12550791341) (lf 9224281840953506480140) (lf 12550791341) (lf 12550791341)) (lf 13893197967) (lf 135805189939383) (lf 9297870667660967264284))) (node (node (node (lf 918820095555379338) (lf 9372080998813587701818) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639543) (lf 1126010965704917042) (lf 8120639543) (lf 8120639543)) (lf 6241820749) (lf 3293453)) (node (node (lf 1253513) (lf 1157536165243994138) (lf 1253513) (lf 1253513)) (lf 516145) (lf 16443547845) (lf 3539273)) (node (node (lf 1351717) (lf 141303753916524) (lf 1351717) (lf 1351717)) (lf 114912455598217) (lf 13577380161132188794928) (lf 3383707)) (node (node (lf 12684992653) (lf 909805197302775822) (lf 12684992653) (lf 12684992653)) (lf 14027448465) (lf 136905775325369) (lf 9150566931048665137180))) (node (node (node (lf 96217938911371) (lf 9372081013107238862932) (lf 96217938911371) (lf 96217938911371)) (node (lf 9150418326558640242840) (lf 13154222148) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6376087639) (lf 3440925)) (node (node (lf 50031738740763) (lf 11141390374) (lf 50031738740763) (lf 50031738740763)) (lf 2105529) (lf 66528037642281) (lf 3440993)) (node (node (lf 161631833538599) (lf 1098953083654127624) (lf 161631833538599) (lf 161631833538599)) (lf 120410282221707) (lf 16846348531) (lf 1144021519950659638)) (node (node (lf 12819226767) (lf 84669643505690) (lf 12819226767) (lf 12819226767)) (lf 16443416773) (lf 1144052860663513274) (lf 8043708244528061857822))))))
set_option maxRecDepth 524288 in
private def p22658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1faa18ec9450c721dfc26084b7063a1fae1d083a90abb00ac00141338efe000a08fc63b0c72212c15284690c7e211c1eb820d02aa18f4424862f060a175c3a087430c92192c33e866d0dfe047c04c84a701da04cc03386fb0fd50c7631c863b10962e0431e88490c5e0c3c18d88450b0e1074230831d09f6175c3a086490dd60fda18ec31d000a130425e830305fe0dbc0dd84f903e6062218ec6390c7a212431f88470c76212c26084bd06060bfc2ae84fb09fe204418e88a506e206f429b853509c62074421816b063620cc2d48589114d0c7631c863f108e18f4424855d09fe20445ba8b770032005c3d8879b02a610941eb831d10862e0c31c863f108e18ec42585350efe12dc18282f9118200f43e3883f96aa04b218ec6390c7e211c31e88490aba13fc40880170f3600643d88b7716ea1dfc26084b7060a0be45c283a9074a0c6c18e8b87107e207401d87c7171704b45c4c035000520fe31c863f108e18f442484ff102218ec18182f903c220fc0b585a8970f18ec31c884b0c7a212442285870c7e211c18182f91182230c29b85a9103a05ac0f04b858c7218fc42383d70c7a21242128153170700e45b9c09d16e319b4325867501b5157631c863f108e18ec42584c1096e157429b8535103a210c5c08b7116e60ea401c805900b61e6c3e38155041a11a415288930cd6192433e8120970318e431f88470c76212c29a88430a6e207431e88490efe0c0c17c826704c62044419816b03c22dfe029800296e318e431e8849108a107431d884b0b0e18fc423855d0a6a210c29b881d0c5e0c0c17c85d70e86192c3368b7111462d9c453879b09b208342d485a1112613440f0816b0a392dc631c863d1092211420e863b1096161c31785d70e8e193435287430c9619b431f88470aba14d44218537103a130425b830305f22dd444983a903c20c741b2815f12ae065c2d4816b1021224e01c80590f3605545b8455d8c7218f4424863f108e18ec425862f114a2dd42ae87290c961d0c5bb8893108a161c20e85d6912718e431e8849114a2ddc4aa835b06ca2474495833907da224c20b8b7d865a2dee18b8b7995b61b3a5bbc26704d2204400c87b09127229431c863f108e2dd42ae87290c961d0c33a88930c7a212431d884b0c5e175c2c4883301b62da22aec6390c7e211c317855c96eb082c1068811002e1e6a5b9c6390c7e211c31d884b0636210c29a88a506ca25525b8c3d701392dbe33980d896db0a9423485d70c2a1d045b5c7570ea92da605d87b096cf1304182830300b202ca5b2cb6106312d8e273851c96c31b345afcaf502d12d76584817c8d2f1a54323c6f90d95058e47a891b02c61a5c3238318907f18ec31c884b0c7a21244228587107d19ee328867a96b711a40904b5989921b0c5abc74d0e1120fe31c877f16aa18e43bf8305107e1bec5a9c02f000520fe47688c30c7212dc17c8305025a1f1c26083030fd6033407880df107e02cc5a9879b005e00ec04281bf10392d56019800296a7235431c84c1060a0c0c45380b1011e1e6a5a8c02d02252d3e277854e969b13c45a14ae9871a2ba2580c0110d32194e3a686528d431a84580832c969700b40014b498486168a23fc2c9020e052a22dc45d08fe116a5a3c21702d606ca5a2c4170c6a097c15e85af05ce175459686ba96870c2c19b445b88b6048237dc2f1095e052a376c4db06491876253861d0dda1bea5a0c6ab046d2cfe0ac82ab058a0c1a59ec04f02ed2ce626e81749663009c001437d86120f6c2468b39166213141be842d064915ae31f83e70ad52cee31f856a967311ac2368324966f1ae41734b3187b62cc42624b3586120c8a599c16b03792cc61a683c68b930c2c00145c58b8a13442e44b2f804e0172383c6510e0d2cb6325874288b7129c33e87570df90fce22d847f07e52cae0ac847b00b604b21f9c415094e0fcc37e8b298eae1baa381c64f0e06129a3aec4ab078d1bb63af875c85c7107423183f70dd61bb4324864b0e8219fc2eb82e3024123e626d8322916314642f348af842e0abc0b588b1115e0c1a47bc8f711f20c1a593c121046e19fc3a286ac964b15fc26b4b2382d60abc1224b21855e085c1834b1f88f2186a58ec239033605d258dc3af14e92bc62648af102f5199603a86650da52c6627784d6962f01d458ac69d0ccb1cec3324387861a0e1a589c62109de172a588c7570e4d1d4639d8750961f138426b471d8e9a1c72586c24302ed2bfe57f832a8daf1be436b4b0b82f6059c584caed0d312c1e06f80c08c8f191c3664ae195c20caa582c6470d412c0e350832f1603191c36c46638e9e198a57cc3af15f12bfe36b86f90d3d2bf6273851a95f70ce419f832112412be6294837b86f61322372c73b0dc92bde473890d816a243257ac6470d2d2bce2648af18d361d3c3854aef8322059a576c74d0d19196e3a6865a95d714a4572cae506f12b2656486e495a70094044437b8e221b9c1bd470d8e1a2b4a574c37915cf2b7418a46e78df21b9a49bc8f1032224da572c6e7099219143884ae3865e2b8656786e295bf0e2c1bc831915bb1b8456dc74d0d852b66012809f01112b5e012800295ab0e2c18c4ad38ade1322568c70b159f1d3c3684acd8e1a1322565c6430d3605fa564c73b0e192b1e3a7869a958b18fc31c81f30aa125264a485731219) (ReplayFast.packedGroup 6 0x5c3d18155041a0f5c04e866b0c921aa42e8883702d6209429b82a303a9174631c806500321ed400b87a30c7a21cc31d88750b121742032c2330c7218f4439863b10ea19042c48587106e21ac0b580bd09820c14181806500c600940584641846600e40af863d0c7221cc31d887509820c1418186410f4602c401286ab0fae018c23482a502d620dc13186c382a22c9a355c2330c7218ec43a863f10e2015436146418c7218ec43a863f10e219040b588250a6e090c4ae46418c7e18e443883d7041a0554119803902be18f4439863b10ea18bc41b829f04c617443da82370d561ab4324864b0cd61ae433f809905ce19045ad87d68c83019c31e863b0c720c1409180b90df604cc3fe813111d9174631e863910e61094131863b10ea0a7c0aa815f046e1aac3248b6e8467057c31e863910e618fc438823309fa13fc43088170ba21e8c32081550e5205ac41b863d0c7221cc131863b10ea0a7c31f887109fe205c27e8861046e1aac32486730e86001400c87b50eab109406e474389f6130425e830305fe0dbc0dd84f915891ca632086390c7e21c431d88750d87209429b895d0c87138458646418c7218f4439863f10e208cc27e886109fe205c2e887a30c7621d42c48587106e21ac0b58825007602f43eb45d189820c141818017016508ce31e863910e618ec43a863f10e208cc41b86410c8605ac2e888250fae14dc4ae80bd0b0e21aa321c941094218e426e863d0c7621d431f851d09a213a432182ff05e2096408f87290d86240c125895e8d871824480863b0c72092c36189648e5318ec31c89110c122454361c5ff052a2bda321c9410c7e137431e851d0c821d0c48946418c7208cc12188368ba318e41198837128218ec43a863f10e21304182830302d606bc41280b300761e8a250c4dd0c7e18f4276819f0a3908ce4a084dd0c7a18e4439863b10ea18fc17f82f1045a1624119895d0b462444268857b0a3a257c0cf83138e52240a119c63d0c7218ec43a822d1282137431f887105fe0bc429682330b4613442b6857b0a3a146c0cf8259023e132419c822d0c7618f409983ed0e121904361831304460ffc48342338c7218fc438863b10ea14b431e887304c60a7c2c4822d128213740af862f0eaa08cc35586ad0c92192c3a087590bae174425084210c2221842ba84c902ea142c3214755928218f431c88730c7621d42c4863f10e214b43a18643129213223a1c2ff05e213b4274890512c61ca612c86d18496047a321c70b0c861b4434d87090c821b0c31e863910e618ec43a8589112a0a7c4a084dd0c7e21c426083050606147428d818b035e067c19c80b3120a1e8c0bd817d041a0c545a2891f065a0d3c4964727921e02d447446eb89922b241bb46df862a1a5c0b245a98cfa1d5c33945a58c9a1caa292c4c1060a0c0c001852302d6007c025802f015d148e18182f90052078201dc11503a214dc01d806511810d2629284cb0a450c7644e889b067e228a0b1c72d0db504ce2d484cd0b49047e31c863f108e0c7442083d30c7a212427e863b109604cc40e85370c5e081c2b187290c9619d408f87b104d2054c21080d8826718e431f88470c7a212418e884109fa18ec425877f06060be40b18589106604cc421853512aa0d240f086158052000a1a4c63f0c7a05bc0b58524826718e431e8849023e1ec41348153063a2104210863f108e04cc1a480590f3608345b88892869304cc31c863d109218ec42581630b1220cc08f87b104d218fc423831d108213f421083d3098212dc18182f907520784187815f02d60d2440886df0416065c32886a682c718e431e8849023e1ec413481630c7e211c18e884109fa10841e9863b109618bc26084b712ba175c29a87471086193436d813306921bac18783a8826718e408f87b1063a2104002800916ce1e6a08fc1330c7218fc423863d10920c7442084fd084218ec425862f06060be43938615017602e441987c7053e098c2eb811f0e820784324815f1681185609986390c7a212431d861510951c9e0b181330c7218fc423863d109218ec425881d0a6e257430ac589017620ca0b1c1330c7218fc423863d10920c7442084fd07a618ec425862f0b06058c26c851b09a2168c3a1881d040e14dc15185630e4e19243aa861508d202f43e3474382c6136431e863b0c7e0c7428d84d10b4613b42928583026618e418182ff05f22d1c0b5800503c22da4375c0390c7218fc423863d10920c7442084fd08420f4c31782690bae1d0c325811f02a619b43e380550f36083404e411f807218e431f88470c7a212418e884109fa108431d884b0c5e2db408f85350f36016442141638b0604cc1f686390c7e211c31e8849063a210427e84210c76212c26084b712aa14dc29a881d10861bac1d4803900b2016c3cd87c7023e099c1318811106605ac0b146eb87fe04ce31c863f108e18f4424831d108213f431d884b0efe21142c38133064623e426f8956826718e442284b7098218e431d884b0c7e211c18e88410dd6210c1d483a1005604ca3f5c4d10a351bae29a831112390c7631c863f108e18ec425831d1086118629a894487ef137c192431d8c721dfc26084b7063a0c6c3f5431d8c7218fc423863d10920c7440884ff04ce18ec425877f0c5e130425b88450b0e107423085d70e82192437583f7061e)) (q (ReplayFast.packedGroup 6 0x13ec31c863d0c7e2224131863b1116162411682a508d2054408a86d10c5e130425b84af060a0c0c17f80df01661e9401e829f0f0a218c05c83d5037a129c0af82370d5a192c33f8759023a1844076843f0ddd1e1626084bd06e20c6c06246c389f618e431e863f1112098c31d888b0b120a9423486d106060bfc36180df02be22640de819510311d5e1318151084a0362352c6770e5a1a92291c1530a451ce63a286748e5319ac00146bb8d760b9a335c305004a19aa368c63f0c721e1c36880028ddf17a422988848da3009c57b46cb89b6146a35ac63f0c7213c42a846b382a62dca327c64f0ddd1aae26e851a8b0f18ec31c863f111618f444485870b1221f405d88388ca3194435a46978ebe1aca29ac7490a071c1433c45018062000a005c501001504861528120863b14d418e89170686246a05cc63f0c7202e427e8502817318fc31c80b910c5193618182ff1665191625b830505f22e2c06045a98cea1d1437f45938c9a19ba05bc0df0f7100364a2800d016e18ec31e813304861aac032452381ba16a409044618e9e1ce205bc63d0c76133c26a85a0801b019431f863b0c7200343c384610f11003603289450d5200343658696801b01941fb800d016e251435485930d2e06743d1431389820c141818333003a012403d80ae816f02dc1fb800d00ca12dc18282f90a4619142bd859306261aa406f80cd017e000c02781030259191605b85230d96191431e863909ea170a365c63d0c76090c27085a28c8b1914032466b804e1bea322c6ab0625148e31e863905fe0bc412c857b09ea10442e040b787ee0034032863f0c7a18ec26084bd016e0dac26c866b0af613a42d180bd0a3a090c00b864506060be40f0852300bd19ae26c83f7001a0a8c25e84af05fe0bc4292c41304b2081e06f80d2816f0fdc00680650c7a18ec25e84af05fe0bc4292820709c21e8c2d181af033a15ec12c8413016e0c4c08f866b12b22bec497466b8c7e18f431c8784840f01941fb800d0a4a081c26c86970d5224744958955067e02da103c3f70b06019405b86ab123a24ac19f82068a4b1494322c6a912891196025800287ef0c241fb400d80ca003417184650a6a12f4260836d016d14d618e83450e5102de05b894488cb003417184bd09820db4032889b122e246c1a180b712390b8e25e84c106da18fc31e863b09b20d2428d866b09a22d2205bc63f0c7618e4433853510c50036032863f0c7a18ec17f82f10616003426c84eb0a3a146c19c80b708ca191417185a30af6248436584a104b21b4447d46cb923a1aae34b86a885c7019400684d909d618fc31e851d0a360ce418580b70c8a247417186a98c7e18ec31c86a90eae222a322c0650c8a090c4a2861506060be40f086a90e85191626c818b0c7a18ec09983ed128a019431f863b0c720e441c5879b062e1b2c32286950d5605923cdc79b11721ec601b80028f37000c01580bf167a23c2232c90708ca0192355c5390a76222a232c91107220e2c459855d121102de1858065016e2512189c91112be0bfc1788312816f0c0c05b85830c7e18f431d863909820c14355888b11121f9423286a9054a0b8c41c82630f62057c3618039007a02cc3d246ab860602dc2c1863d0c7618e426083050a6a14e444687e71056119c171883b04c60a74001852302be1b0c01c803d01661e9a171c2430d2d0036185858300ca18f431d86390c5e130425e8371001a02dc355879b0f6a090c05d87b10a6a223443387e70e8621fc27e815100720c4417147b58c7618e43d187b10a6a14e434b882a8f6318fc31d863911161a5c354479b898212f41b8863f0c7a18e43cd89551112218c281c50310311e8e27081748d570c0c17f830b037a06ec12184e102ee13e40018335019607040c4400d861612dc182830305fe0be400681bd048613840bb8003017e013c019812c801b130425e83710c7a18ec31c86ab0f3614d444688670f72206c27e800c8f37130425e83710c7a18e44aa891d114a0d1443280b989fe205205bc63d0c7602e405b81328017002c45147858efe14d444485af11011dfe31e863b0c7222342d78882817b18f431d85a3017a16823abc53910551d0e31d86390c7e222c260830506060be405981e10f4e20ac01f853911811aa631f86390d511ca61a089288d5718fc31e83490c7222243db881910c6140c006c00d11451aa629a853b1051019631f863b0c7221c443a878500ca251429b88250d2f148c001466b8c7e18f426084bd06060bfc0d9836d09da146a1fbc3ff07ed19062b183148ba30d9419045638d2e059a151c63f0c7a13b40d2851c853f019431c87850c7621d431f8871096e0c1418182f903c2209414f87a3007620fc3eb429f8c720c0c3c284c1060a07565a980ae80cb18e431e88730c7621d431f887100ca205c27f81d5104a05cc29b84dd12a908ce56884c883ab18f431c88730c7e21c4032881709fe250431e81d502de18fc0328b6283ab18f431c88730c7e21c4032881709fe18ec43a883702ea162427084dd12ad0196119803902be18e431e88730c7621d431f88710c5e0194430842107a613f40ea882502d620dc2c4829f04c6175c3a086491681081e31f863d0c7625544ae851b09a2168a0eac2070a6e0a8c0ea856316221aa2032c2330072057c31c863b10ea18fc4388065000a) (q (ReplayFast.packedGroup 6 0x2c04984ed1589024e04986390c7613041818305007e02c43d3800b09b618fc31e82ff03662d8a025c6390c76130401f87890c7e12f4257804b06de139c2a787b1078d012e02586390c7613041818305007e02c43d3863d111a024443384fd01322344451808f117d026604984e30c7e18f457e4093809618e431d84c1007e18fc31e84bd06da024c433831d09ba2bf2049c4c10c7618e425b83a90e8621d2025c63b0c721e2402587291015012e31d86390f12157431d863900961f9c01c809109820c0c182803f01621e9c1eb820d095e0f1c43d890d0131012e31d86390f12024c405804b0005024e31d86390f121ca2025c6390c7613041818305007e02c43d38091095e00ac0278051078e20ac43a887b0a72024a01fc63b0c7218f44468091000a00fc27e84ff10ce206c1058019002e1ee43d3815304d210941eb804b16e502de18284b705f220fa025c039012218e431d863d111a00fc27e886709fe206c00b87a707ae00643dc842504d2054c26084bd09f60dac10580050f120c1425b84af05f2037433a87450cda026c02580030182191409683c702060aec43d404b807218ec31c8789060a12dc17c831b10ea00f441f87e6807f18ec31c863d111a08dc05c8237041602dc1b280590c7218ec02587a702aa001417187050ce2027417287310d821a9c33c863d111a00fc40d80190eaa1ee2172c0910c5e158201fc0390c7618e426084b706060be40cb815f0752078443a803f10550b8e11b80590416024431782e4809708dc002863b0c7218f4446830509820c0c0578017002a206c3dc82670c7218ec19188750c7a223421280390f12000c024804b0fce20ac23382e2864718ec31c878901790166002863b0c7218f44468091060a130418184a509460f5c1e887a710ea02bc00b801500b2015c01c881b0f7220ac3f3826705c70a8429140b7846e082c048863b0c7218bc18284c1097a12bc181836b016e15841eb83cd07a21e9c43d8875015e0e641e340b7800a18ec31c872b0e5a02dc33b88910c7618e431e888d054709a43aa420b812218ec31c820b041a206c00b87a6846f18ec31c80b70c7618e43c480d7003a000c2608303060a00a405741c38c7218fc2aa41218e5e046e382867081b7054c06d40bd809a000a05cc26704d2206c00c87b8801b18ec31c8789098212dc00680b90996133426f81210aba0e8205cc1c306460a8c05c84bd095e0bfc17880bd0af6149205ec32309f618ec31c8789001a0b8c11b8b31007212dc2578003017a00ac335804d0fce114440587a70236221a191c63b0c721e2400682e3046e2cc405c863d111a024426084bd06d6219c27e872685c7070c05c800d0c7618e43c480910c7a18bc25e84b7095e0c3c1ff887f0b420c8c2be857b06ca0dfc20988871106251444789410ab60fca0e1c0b90c7618e43c484c1097a070c1b78867063a0ffc19141c3838602e431d863f0c7a0c0c17f82e307fe168432184d10a3a2b140d9437f889e0dfc00141c3883a18ec31c8305098212dc257830305f20bc422e8037006600bc0e181c108a204b4057814b023e20c43d3880b00d2232222ec63b0c721e24001441d801a18ec31c878916fd0b6e2bd84d909d2135a09cc50b09ad04661ff80c0813305540358487013219a4337875f0e5a1a1c340813905b6046208dc09107ae08340aa862f08ba03cc08d868307ab1c14172c72f0ac10aee035880a8017024431d8639098212f418182ff037a0dbc40d800b10cd02e605c829f8052172205cc30b0172000a04bc09700c9098e1858351064108de26084b7075108160a98269084a036429a85d683ab1c143414121898212dc09084d68277137c26b411f823e1f8c3e980ff0f81047e08f87f701e6216a090c4df075102e601b80b8823f03e407888068173130425b83a50019024617c86d1096e0c1431c863f01221f94096878716a9025e35488c0812701ac46940918c7218fc36884b7098202441d287870f61024631c863f0c76222c048864900ca19f423481510da21e1c26083050606048401e8092812b138c191409383aa1e92048c6390c7e054431e88890ce602443db842504d20362048c6d10c7218fc2608305060602443d280df0165024631c863d0c7e222405c8881082e1bf4344863b111611a40a886d10c5e024416e825f023e031c06f8809090a129c09d809701262262048c7410c7218fc04888390c7a222405c8881082e025435c863b11160a940a887870c5e0b9c2c385d30b5e047c063880900060b0415d882f038a217204ac63f0c720b941048205103220a431c863d0c7e2224317858701be02542eb40b98c7218fc04888390e821ae431d888b054a0544368863d111218bc2608305060603240658809023e097c15f82e70b0e037c05d80b310fa1e9420e8209040a175c40c8829012b13ec32640918d721a24339863b0c7218fc44582a502a21b4431e88890c5e1304182830304c61d5c3db80b9093e105c44080c90196202408f82bf05ce04ec03380af0f4a025431f863905be024409d80c91011025631c863f0c7a222405c842110c6105c440849f0ce61d5c3db82630d721a2431d888b054a0544368862f0192032c404811f057e0b9c09d8209012a206400c8898817318e431e863f1112098c31d888b0b1218bc3a085d70ce61d5c3db86fd0d86) (ReplayFast.packedGroup 6 0x10761e383f3806e0f5618680028387091c20181c287a72c5c0bf43cd8df2199a1bfc5cf0b650cde0c9817c86471c9439e431d87162baa189c169060b13245ab868c85cb2bfc0bf42e3958e1b1215dcb5906310a8e36b832e853304f406a42678e1e132211bcaf302f900ee01d820b89a6000a101c13d0115070e581817e83671c4c26441098e161322074c403065d01ae19f831480771304257802f006e03a401d863909a218ec2ff863f038a1552020c7990f3e01bc3c8403b860a00bc01986fb00520c0c26080af006e132c31f8639096e12bc22a84e709e613bc27883c70aaa078c0e081c5074a042401d8041127a23f449d89390a4e15d4264870b0e9e1a6c0bd818b02e624da020c4b705f20c1409681b30386080c22087970f4201043c6403b805e00cc01b80290c7e18e426084af09e20f1c2aa81c1021212dc1d281c503c613bc2798455060a1bec01d818b00d624f447e893b1272149c0bd857515e501ae25b82f9060a04b403581b3918222b446388c5036622da035c1c30406110403588270fb201044344203926225841d7838f10d21f5407987f8838723bc46e88eb075e0e3c03288690bee213a01dc02f006600dc014863f0c72130425784f1078e15540e084cb0c76042425b83a5038a13bc27984e708aa0c1437d82f9025a0c0c0578173038600ec46f893d11fa24e4478811f126e074c40785ef101900ee25b82f9060a04b401d820a8387070c45b403b8c7e18ec101844100d621dc43c87d90076209a035c3af00d624ac1c787fa84070c0c17f82f905e224c44b0820311ed082e45688dd11d6236c101c3af071e074c41041c3918222b445c88c7118a06ce220857515f1042626084b7074a12bc22a863f0c7622ac46588c911b2234c220838f10de21b429b8822820f1324568832a81d313c41e340dd82a2099406e40bd843202ba05cc0e9018502de15c861881330f8423684c4812f18dc2b0409187d202ba034c2030abd0166152861280a7136c2e8404b895212b41d2403f8852124c1ed84c4807b09a421284a70b520362005c00b005e117200bc6a102f900560f881ce801b0d3c365400b919e002c31d86390f1218f418284c1095e0c0c178803f001a0d6c05887a7002e00540a580c9018e212c2e2877f1152023c59888c4802b0054005803f001a0d6c1a783050c7218ec260830301621e9c3c484b7101601ac43d83b9074221d430a8742802f18ec31c863d111a1ee42128269001600fc006835b01221304181830501621e9c1eb820d02aa13ec31780d907aa19e2006c03f0c7618e431e888d0122003427f881b002a0c0c17f81bd00160d4431c863b002e1e9c1058059000a18f401e888c801b0054006895711ea18ec31c82ff05f209144878231107500fe00583270c7618e431e888d0122219c1e984fd084200fc1a386db0e5a19dc025889100a61ee413480dc80a718e431d80910c7a223443384fd007e012c06f88a2809718f431f800b09d6146c26d863b0c721e2400684bd096e228420080df01820c4c001403f8c7618e418284c10606001405887a7011e22f431d86390f12185200ac00b0c7618e431e888d01220054433803f09fa250200ac8cf0c7e014c26e863d001613ac28e834f0672026406b863b0c721e24001804b09820c0c182801501621e9c0af808f0052062c006863b0c7218f444682ff05e222d446180130cb21adc3668315062e0e242c58097115e20ea029c069013218ec31c87890006012c2608303060a005405887a70c7a223404884bd05fe0dc40dd84e3103605d40b984ff01762344192808f00a622fa034c0990c7618e43c48003009602442608303060a005405887a707ae0554005800d0c7a223431784bd095e0bc4250837101720cc4441841700d2052c0818107018e04243f3885f0b8a221c14c80b7011e116a034c4e30942026431d86390f12000c02584c106060c1400a80b10f4e003431e888d0122202c06a8257016e023c03488310302206c0ba817309fe02ec45f8053064902e6250800b09f2026431c863b09820c0c182801501621e9c006863d111a1e2443d833701921044405806b016f235446885cf11ad026631d86390f12000c02584c106060c1400a80b10f4e002c25782f10f72002400388671036026405c83310386060405b80cc81730c1425782f1019e02de019814a813318e431d84c106060c1400a80b10f4e055431e888d084a09a406c86790e0a1cbc0258007103602441eb820d0c5e0bfc0dd84fb0ac1012e450801582be18ec31c863d111a0244002804b041602dc00b801510361ee427f82670132054c21286a501b902de025800b06a2016410580050c7618e431e888d01221e9c05c84ff103600f600c87b904d2109435980390c7618e43c484c1096e02dc1d487e7007a21d205cc6390c761e9c0aa804b00b2082c002815f0c7a2234048862f0ac21cac398872d0d8219dc35380991036006415187b88133099c0cb409381be006a025c00500160c9c31d86390c7a2234048862f10ce0f4c27e8421068e1b74382872f00961e9c10685608097002c01f863b0c72219c3c4830509820c0c057804b09c602f4190404b812218ec31c863d111a13f400684bd096e246c200887f0c7618e43c48311017a21d201fc63f0c7a13ac355400b8c7218ec2608303060a00fc05887a70096)))) (q (q (ReplayFast.packedGroup 6 0x64c284882902f91446214843501a504e628881388c771c9c2f34639825202fa30fc49708fd187626984cf0a3917ae2bf8b188b1300a40e582c70399017e031805f043202c2005c00b0f810a36005828c8133002c04c403f801600fa1bec00b06f9158e005861e898b002c59f44c180161312183c00b060d12de57a8166895f0e241d58382884321c4402430381e61f420e2c59116be1cda01dc563062d002e01d81c50016254a0e2c421061618ec31c84b7095e000c01984510c0207142c442ff89120b0c30e42f9813e0072178c295039901960c9817a8017002c01485c90841002e25b85e9095e113c49a84c1074a002c295863b06060bfc17c82f1128a1ed41c78064801724d4295830305fe0be4178800b128a1ed41c7864480cb0de403285eb10dd148e016852290e715d4264487190b203c43f0486d80521f5a435c0330b9121a629486ea90cf133c5aa486595da059a431c38d0dd5218601781ca90bf2cb4325485d8c8e0c5a42dc0270246018a427c38b062a191c29484c88e571cac2a0484b80561f5a01dc03b08412126334853e908f063c00b4845879a1a52421c0370399210601b81ce907f00ac1cc838290330ebc40c483b87122062365c1dd02e5191636586448d170ffc59a45938b261a2a41cc19102f520de0ce8172906715bc2644831832220be0b2882b961205ea414cb050e3518fe5b08314807700ec31f86390772153a1bfc56f06fd209e5b58648904b2d6418b482380660a540e7482188222d0a40ecb5d02c9206e08486670a11206657083768cdb06740c245f5813609a4212866d0e72036a2f8c3890dd517ae37285eb1599002e2f885f50015205e19f86de88b70cfc22d481596f20caa22dc45b0655204605780ad043a0082407c12d0562030a406c477055604b2405c083100d2026280814a900f0b4c0a547fd8b9e14123fdc3390a3d1fe604580870fef084c05947e7811a01123f2ca050fc702d452947d7899e000a374c6610dd11f5628c85a68fa7092c0be47c787ba2cea3e0c2af041e0c1a3dcc4f106651ede1258a528f6b22f445d83068f4f239c47183068f4b173c284458d8b9e16323cfc3e316751e6e0ad84b902b212fc20080c08f332b3426486e50dae1a023abc4ed0ead1e5e06f80c28f2302d44d84789816a27523c3c3af06ed1e1659889a68eff037c00e475f816a28123acc3dd06651d5e0cf81848eab138c2b5821f043605ca11dc23b0f451d3e3708adb15a91d3626e81af06b6147a3a2c4eb06651d0e1f68ad48e770e2c39d4709876a1c223a0c2710bad0d4e1da835306651a061d7868106551cf61c584f10e751aa61d586a88e771c1439ac4c90756191c354468386721a0a396c27b0bad1cae38e84a08e53136c1a783208143028402e41eb89da07aa151c4c9075e0a8a0f5c1a3049e061a0d0c4ed03d606840c247278afa1c9626c84d68e430d9430d47178316061238ac315008a1c4e33086cc8e232d0c19a870f87560ce434d470b86a22cd2384c34b06651c1e0c781648e0b0e2c375470196b212f237fc23102d11bf618484db09ad1bee06f80208df32b741bb46f583262bc2379c18f15e11bbe19f832c8ddb133c59846dd8b9e163a36dc3af15c60dda368c02d052704f4042428d851a0a4a365c3ab0dd51b0e27181768d830f94058429385260c1a35fc23f02ed1af627981eb0332061235cc38f0d6f023c02246b587ba1ad2341c68306651ad610f8b3a8d5b06540b246ab83fa0612354c33306720c52353c2b70bcd1a960f186a38ab2154a34dcae706ed1a3636386690a811a2601386878612000a09dc3090afa04ea2d9c5cf021211842d9467f861613c433f453d8c0e156429e468589c60c92341c3ab06ed1a061bb833907120c8233fc57d161d19f60138123022119e61858b308ceb0d4400e463d871e0dda197c3af065d054e09180c4807b054c01e40dd883e0372034c63700d1081631a820480b318cc02c461f84e62c822eac63d1161054631a85d4823b054408e45d38c62187a0aac6350ba502760aa809c81b3054c06c46118c6618422afc6370abd19ce36086848ce31c1437a46618d6e198232cc6b70cb1197e37c865e8caf1be432b466f8e8a1bca335c7250e6919a639d87208cbb1cec32e46678e9e1c5a32ac74f0ca919363a6871489931c4426444a78e02129a325c6ff094d192637e84a685cf1af417346458c7e00ec31c854e829f0c2456b4137829e04da04dc155013502de31d80b6817b057405e409182ba0242317c3090dd911fe0ab847e8c5b09cc5a3461b861223e230cc63b163d184e1398b228167057405940ad82ba02b2055c15d015502c60ae80b086430c2419040af82ba02ba096c15902590e0e1868382864b0c24192433586160cd2199c30b06650e061868380870b0c341c245e78c76186a2f2c63d0bcd178e31e85e48baf18f42f1414b82ae052a2e8c6390c5916a631d861880a70c2402945898d6a10822c3c2b51655158601b83868ab71d14351453585ce129c38386be8a4b0b9c36086be8a4704f4043450b832205f2101c02d040513fe27e8ac10af2299a27ec5770aea29a225ec38b06291296567868e89470c140b244a18e12132200ac02f0029127e5bc832c88cf2dec195445d867e0c5a22dcb790629115609e8b50884300ec31c863f0a9e154425781f90982) (q (ReplayFast.packedGroup 6 0x3c43e581570fde0bdc25c829d054a20d407a887082a3056c3d981590f9605743ce81570fde12fc0a682e7166e140c5b58009109a175407f8853083e0362004c5030846002207fc5830b2e21c4234861081f705743ce8209041a204c210885481eb16642f340db897e12c417e82ef0b72178c49887408013002406d40f181ea03c207cc4b105de0b6c49840f182ae056407d87bc81df12c40ab82ef02b617a407785d101e216e42db80d081e7192c337840481e303bc25c82f70bd216a40ab815901e203cc07f80f90be61efa079c5e909620bbc2e885ab02ba0564170815102aa0a1c079878b07ae0f3c3e685450f910556142842504d212e417b85e90b520b7c319843f087a05740a6815909860c042f7870309f61d2459d81550c1a14d416e80f30f1608343e642dd82ba055c3c7820d0fe1054625c82f70bd216a416f828509620bbc2e885ab05ba0542170c15702b21fcc07987ce85bf055c0ac830285bb05740ac828701e60b043c587c507ae151c3e6428782ba055c3c783d7079e1fc42a287ec850b055c0ac815b0f5203cc3d6415185be0b74170843f087a055c0a6815909860c0421285ef0e0613ec3a4872f16760554304855f0fe203cc3e640f18bd212c417780ef0ba216ac25c82f70b520574261830102b6054459d85bd01e21e7442c87b310ae21541348425041a0f5c14382838cf60362078c15d02ae053414182850bee03c440188050f26145440045bd82ba05340ac815b0f961f843ef878d0f561f7414182850a2b18cc1348425041a0f5c29282878e961cc40aa86090abd05462f484b105de03bc2e885ab09720bdc2d4815702b213ec28a828705060a1430581510fbe03c440141518bee16ac0ae814d02b218d4134842502a21cfc3a3874b0d2e1694292860f0bde1dac0788487090a1e343ec87db049a08042a685bd0f851dae0ae81570f26025c10088010a8e1fa2307c15d02ae183c0788793012e0f3c40085450ffd183e0ae81590f1a025c1e787dd0a8a1f62305c4b905ee17a42d4815702b21ebc3b587e10c16183c16d895a8f5f03c423488048bef055c0ac815b0f5e03c43d545ef8c6a09a4212885f02a114560ae8157029a05640ad87ef0f3a21643e587b310ae18cc2348269084a05443a387490b4a025c42a854510a2121c1e787028843130c1808515167503be0ab8159023e12e417b85e90b5210843fa81570fde056407787ca8843055c0ac85f70bde10823fac15702b217b4181c3030fe924b610781e086e324b41b8493589a62d2a498c86f0ba102ce10c80b2925f07e40e74099969a02643dc492d866a0f6c5a145318a621642495c46d074924a6333868e92430d4419a491f87da031248ec1f503ce0c1a420c34d16690dd618a83750655025618480948a970e9c2a58840923713a437e491789d60d3c26d851e922b074c0b249138a320daa488c621169d243e27981f30aa524360ab815b04ae0332484c33903161482483c339003920ae0c7882b0e0d24162ec85a2920718242b8872a8e73036439c86ba92030a9430848fd89b2176429048fb84e609ac0c348f986b60cca47bc01b00420fa405e4715871a1c5247ac021003610a41f484c0812f08341eb809691e30c2c21484128eb30c2418584ad09560daa0c0c26d042206040dd4331885a109c19a403f86160cc401f832108e602522b5c56b0eb22cea477c3bf070523b6329801091d7094c0c448e989c605d21b8c3710669239e23c85a891c70b5c46fc49d029523761ef80b28d6b13cc35a4757839a073c0ed81d703de0c1a0e0c19f09ba05cc0e087568d97077436548db89ba23662748b248d97072c0e685890d95235e16a82cb10812356219842f0129234e30086050afa179a421c4e3006e22e40bb8173039a0a9c42148d189320b442e848cf85961742463c037118e0e9a2a7c54f0aae232e10a8b3a9193122c2608429084e025201fc03f0926025421384c0918f138c3428385064210b4246846b07b61302462c3a70ac20ccc5a1809989160262461c38d062922ee24b88068d97077436588b3117605da413c8270c2123060f181ca91770a9c45d48bf89e2154a37cc38d0df20c6245ec2950221210e42181cb058e22ee1088306917305dc1398172916f06ac0ba48b5868a0c52459c1dd0d9609cc0bb48b1811e0042457c19d115122b627981fd031122ae23984c0915305cc1578174914f104406943a7806e0e0a1d1c3a7096a0e8a32cc6590d9922961a08314914709e406648a189f2062243ec87d0a11223601781f109e6223400a489d839e0aa40e5489b83ca087c0c24899834a061244ac4f30aad02662148098912707cc411488b89f2222a448c28b0399222e0c2888b039d223e01b84f9108222360c2888b83960b14136888888ff073c44481ca859307cc279888d11160b2423f81cb031206141278888911707cc279888d10f2073c167888a911b126c24e8556911700cc0a54889842e0aa4183488786620f1a442c15d02b6067400d488382ba055c0f88084904313d441048818c86100243fc33f0a0e0cac43ec6d70e3121ee27c833290f307cc279818890ef13bc31085c08d6b15442ab86b5030921861c583768b5f2b1c567832d0b5e05f2056c0b3015a084c43048758b761d02437c4e70e4d175613d85d48fa3125416885bd0ba11f0615b85a88c8b) (ReplayFast.packedGroup 6 0x15f426b47bd8d7e2c7418347bb958e1ece0c5817c8f5f28a42958a32881713d42054635845a18d42d347ad86b625ba003c2ef09720bdc14b80068f5715dc52547a983a2078c418464b845a192a35fc1db0d7d0676442819c85cf07cc173479d8af617642d3479383ba190a338c6710d611e3e2ec85c08f1b11041bc478b8bb205dc3c1c5a70237046c2d1476b860e247414781c6833b22bc336819d106e061c0ba820f059a23ec18346cb91f6002a2dbc6cb03ba16da3b1c1f105cd1d86294838b0e211d3e50c874d8aea286a3a5ca310aea28ca3a4ca670ade29923a3c52915bd1d060e8815485bf1d3c16f473f871614a434146738ce61bc2341c6470dce1a0c18a440b88160f045a14739889a0e12281c1910a05115e2a6844d08ad1cc615b85fe8e5f088410f801e8e2709c42f2421b84361f1a382c291039d1c0e32f86948e0318840fc8556811307e404446fd8e26011a36eca7f09be2ada074c3ab01d11a5e34b84a08263087409845f389c213342268155052a0e140ed85f28d93006c04880208d83086c59d46bb872201aa359c1f302011996332832a8d2f2b6c03546918ae615e455f468b8ae628da33dc44d070d19be32a80128c1f0d04307464b8c0e166231dca610af22ad231bc32b095e01aa31ac5cd0a11140e0b28503107118ce0c4826d030918c604f805c8c5b06ac11c81708c3f102415046118996153a307c8151149183613981b48c170d0419545fb868a065436f45f793aa15e44f545f590921b1a2f9c6190c0517be10983068bc707640e645d58672100c10045d38246030202fc4b508e6017a2dec05d0d82018a2dcc2450562030213bc2770bc916de0ac815d00b916760ca81670026195c34a459b8c1217ea2ccc1690a8219a43484597899a132c29a439b89760e8402f4395872a0e6a2c6c0df01c2032c0c38189042206f22afc52906821c022adc44115c9152612788a3030d150e31085fc8a77056c0ac80be8163084c05845378a920d221e7c029079d04ae09584008a6b18842e1453383e60612298c1a50041143e26684cb04ae188415f81870b861024287827b0bc914be1a0831686af0d5c203833488d711ac23983848a4b06443d243b380560ecc1ca83828a2b0d045be4513831e1c1c0bd850383a2230204cc3b9070602641c344898b9a0a8221ec43d13c9121e1ad833488b3104419a4457852a181221fc2e3062d099e11881c584ce071418c86cd0d922bd4335853102d10716299852f0389099e13381b3057619ac57a85910a7605a221ec52907160aea212c4250a56149c4ef442593c214a44f6442393d6149c4f244218682063c01d43cf83be22421cdc39b0981001e229800686a707640f481ca821f043c0e44303861a202217fc5290e0900fe271803e85e30c2446442e791162282170c56f0b1902ce2b786dc815b02cc05642df8a52218216ec88f1141037627480dc81b713a406d42db88d224020dcc4df0d1506de0dc82fb036d0b2644688ac858700bc44142c182ae0b2215fc57f16250a862bf8876853b07cc44a428789d61d32142c4f106a5099627c8b42841313ac47c420189f20cd20eac4330ba9065e18488d482d710ac43a415580660bc20a8c4790f8105362718320816f11f405b41358b5e1422098c3df015d047e01b838482370adc23a85a8821f072c017810e822f11642548456821f037c103861f0199040627b8257031103c61eb80f081ff188430240fd8a9a180207dc4e70df903e6017892e81eb0efc1c340f1841a157a077c1af02e5037626c85d90a35036e26c85d90a3901660c88816807b149c481400782ae0564087800705de0bdc17e83010f4d00260ea811c800f002408080068013001c0ab8159001203dc3dd400981fa001e0ab815901e21fbc003885500120b0c160811f0a8e20b2004c15901e21f2c0ab87ef0f06130c180800710aa2cec01e8871054a11a40ad87b30012215c212826900b205743ce80ef029a036c08f84890ba61d843b187030a4a0f3c10088510a9220b206dc15d0f3a055c3f7814d0a8e151441688510402121c1e78534807b0bdc25c85a910de179a003c15b01e21ecc0048857084a09a402c878302b21f2c0ae879d02ae1fbc17e814d05ee12e4180820d07ae00f443885a90bce15f406e80db053a0a8408b8835103e1acc2ce8005000e204c0b5862d037a13b426b40dd8f06056c3d9815d0f3a055c3f78159058604c416082bf023e17d4416883d01f2001400381811025036e1068738807b08342128269054a00f409a8738807b11a41eb803c80130164078878302b61ecc0ac87cb02ba1e740ab87ef01de12fc17e814d05ee12e407a800904ca09741308813107a20d421080db10aa047c1eb848901ba179c2eb85d510e216ac426846908460bfa06ec15b0f6605643e581570fde05342c1859b0b32214c4388463083e209a02cc0f10f06055c3f780ef02b20bdc26184b9060218dc3188633112e215408f88711676150c31d400981e2055407a80fb02b61ecc0ac87cb02ba1e740ab87ef01de12fc17e814d05ee12e418082e7166e1aec08d850300122dac2ad884d02a2204c00380dd10a603fc2f385e510e213ec289846900b2065c42a815f07ae14dc04e881f007207820a8c0f102aa03d407d80ef02a105563c181570fde056416182bf023e036c41e40f582b2))) (q (ReplayFast.packedGroup 6 0xebc1f682de8543136427083150d8e1b942ca82a106ed165605a8a11154228a434b857904522aa43a0863e85430c5436386e509b202d41bc83af08720a84509885513c50a8627080b50d2e15e411485770f0a286c50c82a10b2a150a3c2c85513a2133c31f81d30f0921562678b4a8e23132c3884853871e00f2426c21f04da0c021ebc383070200d41eb4843854e0b1414b483d8c421542163c213015d048614b82c70395026e247844e812f025c090809a8fe3126c24980ce8f8f131c36d46b18552186e148830086c30d8430d43d78922052a04dc3d70135193e358864f07e91ef615382c70601001e27c8185030e23a435782cd000d121e01982e681fb121c411844d052a03f23dac02f028a04f404181cf113a0a5a3cdc40d060d1dae24b84128eb7125c066475787a22cd21dac3b5060d1d4641e814a801300243ad454986b60b22106c13d0215026e106809a897307cc16182c109e6073c0e5818511d6152425c404f81be02fc02782b510251c0e09e80ce8df300cc01788e28da7037c06740ff8afe03fa365c3d906ba0c82350c49306420f642b14465861603bc0d784650c7b0d6c00f45ef85e609cc409441d884e104a03ec49b00fa0f7c0a582ed015e00a420e45bf85fe28b220ec5c907be10721f3c3db07ce24421d9c3b308860c1a003c0070d95166e00385ee83d3001c0f44563800e1fc21e8c00707a10856003821484bf001c12f453b800e1ef2173c00705cd14c6003876a872b001c1ca4099800e0262290c0070ead130600388f4897f001c48e403f800e00fa23fc00708fd12e6003888885e3001c17844b1800e210a1f5c007118d0f3600388c485bb001c16e400b800e002a146c00705190df6003837c86db001c2b14307800e1302180c007060d0bf606f853081eb00c407a4141805a05043fc42f7898e1be205ec0af017a0faa177c7030d6d057629384c882b700c4477415983e6072a0abc5290c790466580817c821b063c0b3406f8d4205fa003c90b06da0bf417b8521023212fc48688ff0f360c2429d84b1048a16fc44f80071696233403781190f360c241b68521097e12c4003815b02b2030419c831b02ba1b4c3a8810d006612e2086c94702ae056401a867b021604344a882810872166c4a1415d82ae056c1968403019d01be17e82f7048a0c244a3815d02b20c04177814d0f8e062c3098b2f0f6a023c426817b0d3a1a7c03783cd00e121360f1803303951a760398b1502f501be0ab815907560ebc037893302f600d424383870d3a042c4a8894308721d44140859a8f8f0e240b981d10bd6254401e8942800f17ac00345bf82ba055c0ad80cd019e006c1238403035e2132258c2fd05ee14ec3cd84e3048904662908327023212c2261c18f02f504660ab815b019a033c2dd85bf0806091c4868521064e056447f84c30232227a25fc521064e12c625f84b102ae056c20980ce8f4f0d3c30d4521924a0c2c17e82f706020bbc05a8b550f4d001e258800686db15dc1b6894d113e130e0ab815b019a033c12382570806104447f892502ba056c00d801d03160ce400b436d8ae6251c2bb894d02ae05640ad80cd019e091c12b8403082216fc2dd88ff023304644928005097e130c1b689190f8e0d04479801709c2062c0c98521127d21461a186458b9e1912426c2fd02ba0c040ad818b0376241c00b44b98962055c0ac84b9021a042c14a844e8a8715fc2a143fb81c60fec06043d187f20ff4260427781d6030a0eac27b034f085c0dd4197832e07541a7827711d1008e27181a707a2008a424c43101a1211e0cf8b3881df1374077483d859e034a41bca990882282a41ac30d171120b6081814a8f830ce401045ef859a17ba357c4e302e5015615a80550d5e12d409646af80aa02f223ec47d0bcd0fae10981ca84430fac110458b83ae069c0b94539859e1f0212fc2b5060e085c12f43d1843205ca12fc219003501a60c8833f08b621fc29c832b08ce0f4436786d915da193458281670a1205f40bd829b04be162c11182350d5e1694034453988b614e443f482783f623aa40fc6570c8e004c18b80d7102f0fb4061481581be23da409c0bf018611dc096480989d6135a402c18f161507a60fb81e8900713cc44d8550900327c4519844114511ffe01b81ca8bc3155c2aa84e71675088611080ae842b0b3410a83068bb70a842f582bf04e2136c2f2442b8856176c2f047f5871a0de22f0c5e1086e034c06782cf04b11fce04680428fe32cd4190842711551fbe19f83748fdb042c24881108fd309542e1445788ae121a3d1c2430f451f1e1a088468ed700b43b54015805e00522dbc0290b6d17ce01b85f2834713640d1473989b21f1a2f1c0290bc50d4e01483528cf700d439c4487806a19ea1abc4eb06ad11662758486859313d422c42c385860b223f0c09f003d1f7e091810a84eb09d412247dd83e613cc0c241e983d20c1a2b5c21f0ad51d8e161802f0ec51f6e3e886b487730ee43dc47d9868a065445847cf832220723e6c3b91699005627680148d5700bc0e641f1861a14020d1c57b1209005616181f1002a1aac0e582910346222231bc5030dae191c31b427f836209fa3e5c4270b8d1f2619f885d0a051f1e2bd85d90b41166e293859a8f8b15ec58c45038d2a1a7c28147c3960a140a22bc45710451f0613682588f7f) (q (ReplayFast.packedGroup 6 0xc24001817700a20c7a272c0c5018208b406b859d13e2001c00986550cae042438c84e4800f062c0c9800713e9139650b83090a12173c50c84110bb61f3450d852b142102de05a803b020628141bc8a0b0e1625bc59a8339016e0314060822d0486035c2ce89f0816f02d40818a05061211ec2c3864313e202dc120812d00a2000a05bc0b50076040c502837914161c2c4b78195166a0ce406180d70026195c38c85090b9a169c099857d016d0de605a8103140a0c241bc849f96a6273a1e4c4b301c61bb2052c0df0da600740a380a507a10de605a8a15016a040c5028309093e0de43a083c8893f02d401d856d0aee2c6450c4379816a040c502803b07120c84192833907fe285c2b983b90792041e1d78529020d0c7e158812c82070fcc0814215806e0262081c0b5142202d450a80b5071614a4081856d0af215dc50d8a19063e282c24f806b08b6100c36383ab0dca0de431084ef057e244421c86050bfa155c12882ad04290c7e164870f1041040e05a8785141614a439e403b816a040c433831f007613743568a17142615cc2728a0b07e619dc50844e58f0a0f261f98a10877302d450a42fd848e1eca16fc5770ae6287a0e2c8eb04a60b4c066403b838a0c7c4338103016a285c4f882310076282c16f89f1061e133c50a84e507720d0417e896e877318fc30a89aa807727c4265803b0316061c0c283b905bf0ce450a863f05bd0ee60c584cb06660cd4065816b004225bc0ca8537142500ee4f884cb02ce1a5401d8339142a1cfc1dc8a10807727c40b3868f0caa133c01d83ed0f5a21dc4b741c590ce040c26780b5142e27c44fa8231038a0fb41e48a0b0a0a059c3478655158e1eb44b7887f067221de00980d710ed21fe43380b5059205f41258a1890ef1f5c06180c105620914175826b019a034c24b802f02951eb600180df01860304158824505d609cc135801b040e03342068077029514160c8818f10ee1eb450943c9863e219c08180b5142e27c44fa81c507e20fbc1f6823111ca238426785050792062c0c7896f0006037c50a80c1003618fc02489aa87930c7c0b3868f0d2a2b3c563864702fa092c1e448778316063c37d896e8a0b0ce428243c9865a0cac18a8483079203ca282c33f0682284c4b780df0042030c06081b10a0907164338103016a285c1188573063e071450a48758446059a438c0df07d12076125881c8b730e4415d42678ae6099a18fc867016a0c7c2dc84db1425217e0c7885e90c3163406180c111f614122dcc8670ebd0c7e43380b5063e281427189f0863f02d4433831f14290fa6010801b07d20daa18fc0b50206219c50b8103016a219c2b98231063d166e2dc80c28a0b0ac4122431f89f6057c272850514320b840c5819512de0c7c0c889f4863f037c26587d7030a061c127802100360c7c1af80790426166c0608129015d0b860b3868f0d262bb4333866b09421ff429682e08a0b132c28289f504ae061c0c5816715da1284293850f14351416265819102ce1a3c5768ac70cce128441c817d0a4e078c1238a1b0b2e20f42e685590a09217e12588588b330e440e9859890bb15e42b98ac28c8b092c322485996ba059a42bc2f505f60912320c341031e190233bc52909422b6c33b47358e6a1baa425c0df102200723edc29501f11e16294838b0d2d1aa61c588188cef132c1c586a905fd18fe1c881d30c7d0d662038359066912be36b8647065612bc18a45a5806a113445e40f1867e03c220bca2704622a52134c06b062a03c61a2898680db1954567834300da0caa06cc1950686059c3478acf0caa199c19680130022141c284841704d2036407885a50ced1d061d788688e23074c189449f867e127c03546ed901e030236ec1f30fb621e2081c1030d5b02d44338a148bf70cfc24f86ba820702d4081886705bf21b44d5410390ce0fcc05a84e109be28141c881030806136426784cb05be28445a989cf0db6282c2088683143215dc2644377816a2d5450942a182f601b603680108207040c15086ad016a040c1bb84d909c2137c5028a1313e2212c4d583910bf625bc369820703e20b3c0a5849b092212a425683a907011ab605a810306ee138435689f103a6212c4d546ad8542040a1bbca15054300d43eb410389b2138405a8103145a2abc50a8aa3054214ac55d8155104607440f181f31062291a150c103154602d450a84d9155e138451685830dba133c1508b3113860e343888a93067e1a5c114863e8543040c55180b5142a136455785830dba074437689c3071a1c4454981550d2e15e455d410389b2138426f84cf016a0b7c0818a2514fa281453b82a103a62cc44db42a1816a281426782a114762cc44db838f06ee1a540b4822909910dde26786e706ee0eac5a582650b3f2c6c4ec42a183221f3c150816485bf14a42938a11154228a4554882302aa078c0f981d1106228fa081c0b502060e2c1c88a110dda26ea150caed04561282081c4e1099e02d415082df062a1b143668adb0caa2bd40818711142228a459889bb03a618fc11484a0820713642708a2714162a44081819500221ab404681d103a626e42cac0330246017216fc4d909960ce419a8a91068a040e26789871416000c06f86d3020603042cf80be8543136426780b505420d0419f899514262a8400180df0da62d2c08189e30182) (ReplayFast.packedGroup 6 0x13ac1a784db0a3610bc3d3455b839a180423c86a686670d3c199450f8a1e17aa2a7c65b15b6011c18c8115123d0a0e0e986b884c309841fa82830de114de00087ec8a5b0eec2a745058ea2033a25bc393060d12460c8885883ab090c32187a303aa169a23ac123017d0d2e26584d10b4d0cce26d833506661b2c26d834a87830e4c1e843b587820ed2209c9210d420cca1ecc477080105762b8815c83f707ec35a82d103110f5e29486a88143009405043c9840603a414c439f835205ca1cccabf0aea2af21c1c3af0be20c9209bc4bb0eb901360d2804c8107124409b8453022e00c4041846d070504de2488806813b02742c98136870312341ec830685ab075c18082cb05aa073a1bfc21105f60bb423f434b8926158a131c4db08b21c841318209084e11cc24986cb060d0c8e2ec857b0f3a11d42d1431f8616202218dc42f0f950b1e274878e809b13b40c2830906ca014c00f83e5000601e402682c685e313bc41e42e1875e0caa16fc30d0ab909962b785cf1035094e135825905d209120fec52b0ab5071635f817502ee085c18041bb84960cda0a4c6211222153c2b4879e820f15dc2b98abc820713c41998b43069a1e6a05dc1e9104502de13c81ba816722e40f481ca815f05543d48822814b08ac114885880ff064402bc10909422b1c576887502f9008e1c6869a800f02d401d8103140a0c2427d80b700ae008c59a832507c20fcc5088007073e2854294807f060e0c7c5bf80c10c861abc06b80df142e062c4b7836f0ae6103405d407f864a038c18f80c0800f008c1e480b509f6040c5028057004600ec59a832507e628441f0833900fe11ec06280c1142a090c06b80df0a52285c4b7836f0ae6001c337810880ff02d427d8103140a015c011803b166a0c941f083390dda0c1c06f896f06de103418f80c5048601fc50b40718a522852011c023016a040c3438a04804701c401180b5020628144b78a0b06860ffc50b857307e62844052802f139d02960838a1480e302d4011896f020628141ff8a17007601c4190833906960f44206807f878202d44108265143219144fa4071863601c420682530f7101c627883348047015c05a8103140a0c2401d80030046282c29b8262804702d402b8103140a0c2400183fd016e00ec011831b06be0f4401789cf00e20eac1d78a1107020bc424886d280e30ce41938665065604bc36a86d306460dfa011c0b500ae040c50283090006037c01d8321003a008c1f2804d005e02ba02bc0b7016a00ec0818a0513e20b7c505807f00ae06e459a8a1707da15cc11880a512de037c03840a5868606540b3868f0d262bb4333866b0942141c2c8852d01b101c605286d3004200744e7812f031602340b3884500e1015e03f80b513e20b7c50580b70206281427d8339038a015c25484ad09560dbc369812f0936051c0a489cf0cca0ebc508883f07ae0c6c3764057816a040c50289f105be0714170807f141602dc01d8413143215dc02b83ed07fe0f4450b835f016625bc39b8195096d015e19c832501820e241f0847b101e0c1c1cc805706c62854508896f020e21a440289cf075627d40fe8ad285c302d417041c5867202d401d8103140a13ec06b80e301be0dbc4b783e10b3a0c9411881c4882702d44f88103140a034c12b89f5032220e434c8aed02ce0b861168231018607161ff8a1680ff02d44f882df141602dc0818a05061213ec01d840305c20ce4214832d0daa1b641918b05107227d4001837f0826040412b84f70b1a0714066807f02950dfe214840309f612a4256840f06de286406f875b048e0dfc50b83ff064a03041cec051101d0b8620180b505be282c0818a0500760c840dc8b35142e0fb42b9823105c2158c2078497143202cc3998acf08c20cb41bf8343048e25bc1bcc0df01990b861c9839d142226ac50a85290e210b7e05a803b020628141bc8821143215dc2828407081a0b7c0dc887b142e27d4118819105c2285216fc33906a20d2c4b783d1060e0c9423d82df018114165a68379816a040c502803b0782094c19c834b07a20c941a6830708f60d44060896f05bf035c071859d060e08b423d80c484a70c8459a83d907a102ee578810913ea19541008339002502de05a803b020628140f18379141602dc190832504c60ce41a583ed07fe25bc1e88a17081a02ec4f882310a0a167450c80d71042126c06740bb816a00ec0818a0506f2282c05b832506420d2c1e8840d04a602ec11c80cf01a6126c0a4882104ca0962129c0b50076040c5028379141602dc192832106960f44206826303c613ec0ba8177042e094c50c88210202126c0dd80e1019d094e05a8103140a00ec0ba8177042e0de450580b704c625bc19283ff142e0c8419c81e30c8a27d445082530a7502de05a803b020628141bc8a0b03c60c2427d80b707da0c6c1ff82c9142e286416f85cf0a0a27c4001831f0a6e25bc00385870b1e08b40ba8177017e085c07081bb10f608041ec803e8b0f0ffc50b81e30e66199c3fe855909e21c2445f83c107a114de18d80df0cea008c1f2804d015e0f4420680a48a0b02d411880b30e6e2bd40b3818b0a0a27d4272c4f9030902de05a803b020628141bc8a0b166a21043858339069625bc05b8a170ae6139423d8307081a0c7c4f882310b3a035c06980c304d6166a18fc58708f6))))) (q (q (q (ReplayFast.packedGroup 6 0x19041f6896f15d610e458382b90a851c7e5088a1513fa15cc3d4468d865215fc50885d909b228144f88a15164a000432581d10396078c3468ac702fe091c29a468d8a521b1438f853c8c970e2c294864b07da1a345b28607045a068a385c6690c8e14f2194c9f506522862317c3ff0c5d125e10e84968c6b0d441b845ed8712014a2dac52b00fd125e1bc8207092e1bc2194c3290b6a27c42f68a110e9a286c50989fd0a56064431a45ed94221d3450d89fd0a56092c2c7823712de062c1b286fa885f064c11b400d922e0034217872c8b6b1cbc50c832913e20c2450885b512de098c0298a0b07122854294813b142e20cc3738787093d16d650a85290276285c2b787df0b1d0ca61948a0488c318544254329943227d43858a110f86091c4f8874f143614ac2c7896f09921b9c2508adb021211843848b050e76282c0be818b142a0e2c3c38315139e0ce43f089ab10c62b940e983290e5617b42da47cd87161e1a3e1c70b142227c43a78a1b0a561324373873b141628541c58787139e00bc3e680028e7714ac39d47bd8a5614a450e47b3845a207a3cec38d00d51cee39d8a148e17286438587bc8e5f284c00389fc8e17286450289f50f661e741238a1113e21cbc50a8a170a520e2c2b78833046e191c0c5818f062a1c2c4b7472f848e13645058a150a520e2c3df800113fa15dc35c82370212132456d818b031e2b1c373831512de05fc3c3833903c6273c28f87e10396227439781e08f3b28441858a150e4e1e723d9ca190f861ecc4fa47cb82ce062c37d47b394221f2c3d98a0713de064450485290ffa27e23d9ca110f9627c43d98a13142a1fb44fe47b3941a283c3d989fa8ffb092c2bb82368fdb15dc3c247df849627f23e5ca05142227c43e6886f00e227f43e58a168f9b28445058a1513fa14a41c5824b0aee1ae43be823709922b6c1d1818b031e1b9c18a896f0f0e0ce43f089ce8f9708c442f896f0aee092c35c810915da2b1c0b4817f03a2078c08747c394321eb43dec9f113ea28443de857713f91ef650989fd142a06441258529046d1ece12585770a52123a3d6ca190c7a28145088a150f3b1e743d4c5290e751e762bb856f140118f6185886e8c6b092c11b458f831e08da0dec58f0379163601480df009e02fc061880d0391119606688bb01a510de0d984a1104a2bd432683ed0c6a059a00cc2430372006423842b189c615ec12183ff0b1a0752028c4df0612037c00183ff064a2c1c06182b100a10d3e1a782c8850f0c142ae40818102172203dc1af04121194143863d00f6088210ec77f043a1bea1b8c77f0df60dc410ec21d04da06d21b8c5c9040e0de420686f080fb0de403e877e84a713d420888a706e210dc2e34077847e15a418040498da6037c0018207059e006c129825900ee02fc17d80490d911e3e3d2892902cd19965678ac7065a24240be431f89b20c7a040c4111042199404086d28e2708e445b4355860e0ed41aa87b8887f0cfc1eb4065875601921b1c3630f1d04b60be833f087d014623d80510259110622089fc8b83170438985ca8eab1d540a6479b92ee26540c889728d87104406a42b385f6078208fc3a706fa047a058c3e5016105460a885a905661b0a1b5c3e106d5139623f81cb113a0bb40f0421f9676232c10f84e48f1f0d7c183472789d61c9a25bc397096d19ce1d383b1023d0476339811c8ebb063c35047339302149c4be456b946e02d44fa45178a2e15aa352c3b914c517d62fa831480cb019435287328ea30b8c45a46fd8dfa0c5239ec03b146d1cde01d8a608e67064c2834097812e14fa388c2cd058a0bb417481e1038d06660cc819b0601175613285d505a9192e2c6864b0e7115061c585408e1f109c42446178afa185c2d146ab8062056c07a83bf08da080c045814708a511ae235842d060d079e0f381f500161ef43554499899615442a984990ba11c2e19c86fa8e1315d429581b28de3037c3bf8021043a01dc0da82eb04e620b405f46d583c6080a109c2d10b81024619c82c880f3008400d807904260242346c52915aa0e2c34646cb8fa223445a1414982920e9a35cc57709411abe01d89b28d5b1a5434f85128d53077c01481cc856f0adc49646a793da2a6c1d78aac8d430e440e982ef1229056601481dd02b119de01387de8ceb0d14458447187fe030a04dc471013511f6534844114b50ae615c847c8cdf2bd43e141218242073229ec38b15aa0c541f683390a79065611881948ccb104441086d301be126c3a8463f8686064c33381348bfb159c5b145db87460e9459d84730e41124e24988868b6700940e783cf097d06560ca816685ab15bc2d94261883e09820a4c4ef029107ee27981fa854b076c16a4141895a0502004c2a50011104e1a884128767111c1d94277847209da163c57b058d0c8e26c83228b3b15dc42e459389e21c222c7c1e51005163626c879c87870f0c3dc438188da0e022c3c4ed113115a6279882685830b0c160453b8d7a14ea2b1c5d90af613642d082b30f3912562e384950b850cce27583328abb074c38341bd837a06dc13688a0894b0b4c16680cc87bb0f742ab446984da034a16dc4a502c9002616d84690011123e579850a8887180c24785fe8763123422183b1060d14f639c853d01b9026601880988a5b0c9419083db07a1146e256852c885f) (q (ReplayFast.packedGroup 6 0x109c103407387e601f423f825f00e601d414a80af079e178c557867d0cee10e409f874706020fb407085d280eb02bc550407384be03fc1f9807d08fe0bbc14a882302aa0f3c2f181e303a201cc0b481650e0e08b41148223031601d41d782e505fe0ce437d899680eb009c2e4847501be261a039c1e300721a3c34a8acf0cc62b1c1b683af105605ec0bf82e1065e01cc03a818d04920cec242809c86db191c33b82d3060219e40708a930e86174a18fc13f0ced0bbe1f9807d08fe097c14a882302aa0f3c2f1867d0cee078c0e8844508960b4c180882b01c2262423a81b104d61304069425f87e601f423f825f015e27040aa81d11046078c415800b12d1097e07f83f300fa11fc01d831f1046055405782ef14fa07440f1838d04be265406f8815094a062c1b6854f0d3205ea177c3f300fa11fc0aa81d11046078c07f82ef001626140c7808f0a16167c34e450b8616236440e8a8285df0fcc03e847f104605540e8803301fe097c2e482ef075e002c28589990ae60bfc4cb450b932e0bfc325857713350bbe005898684bf063c177400b81be205425281b104be002c05f431f9046078c0aa81d11056262440a818b105d0bf637d82fd040d0bbe1c682ef02c903fe1f9807d08fe02bc53083f300fa11fc2cb8295104605540f1831f13aa07441d780ff14ce298c294882b12f6142c2b680fb14a60e2c3c386db0dc616c4565450b8a520bfc37585ed14a503fe2bf8621038603fa18fc82303c6055414a84e714c6295c294831f0616299c4378a650ade1bcc4bd850b0f52294a18fc1d10afe246c07f831f0c96294207fc57f0c421cc407f45ff85a619da0e1c4e90385165e1f98a5a8abb13d426b43dd805219ba16dc62109de0f741784069875e0cfc03482db05c114ce0da86c885eb0bd442b88128387176416381c30b85142e1318a5688df07a4382830081ff18842bf80ff01d317fc23785e680fb1e241f9807d02f2082429980b501d229842ae819105c21b3c36c864d160a19bc284850b0002173412385970bd503a62bf83af09d2246c5298a630a520f5c1c5860f06721e1c4bd86e30df6062c074453380fa0fcc10483af064e03b40bc80b514ce14cc53081910aba0b843678aed0c9a05943d2806914ca038c529455d8672298419f834314a625ec1848497892e000a299c0b500fa0fcc1048a6714c614a42998a5309b603ec2b687988a6714a41d783d706820e2c17f833912f61e1c36d86fb0dc616c43dd45178a5206ca22cc5290f990dc627488fc80fb01f414f850e80fb01f43c4435b8756055a03ec07d07e603b4287835b0a660dc44d8800713810dc6076817904120e3c2ae8635132a001c4bd435b84c614cc3c88209071e1574320434982f2063c3cd4209816a296a0b5c4f5082501f63f1850f016a26c405a89d5016a0c2c07683f314b60e34531851703a60dc4393835b041211641a4816b00f90dc60bc8a6106e2064419c86de86930d6c104877f02620d221ecc0bf07b2030a35cc7d90cb222d233dc83513e1169610a8a268abb074c177855c81e7253c079405b8cf6169402d8154856f23b436740fd9046055415b80fc876f0edc35c46dd832619d2365c341095d1ae625b86728d1b15cc4f3448989121422340c18b0f81190605a897a8c5f13bc0744533816a298a1a4c01f04420d221dbc3b7088e158228bc9b114c6294c3ae897a8a1f02d452b449f805e07e40e5447f80e21cba182c01500e2150c18243fb8cde06ca182c4f113f5099e27984f113e501c6273801584ce1acc39789fd002a0c141338a1107f601c44f88a1903d61d3c26d81f30ad214cc3de818b08fe00a45058a150d7204245668aed159e1b9448a86811349126e1d7836e87f70ccc18240718586099a00ac30504ce095c1ce830504ce28444fe85430276005403884db142e286450589cf10661b5c3738680873b099c0808305093e099c182813b0ec627c45088a030a2e0e7429489fe873b25b44e68a0106122844386865d0c2a26a414189fe86df137c1ff81b9064a0ce441d4257861204ec28741018202095c41086c30936202a071c4df03720ffc3438051064a0f841b784b301c60e741fd451786a221ec490833301be0074430840d07be0f4224fc0070666284a182c3050d66099a182c3050e5d0ca636e853310f207cc10085170d961542182c26714220c1424f8a19140a282c50d852b10e61b9c50a838b0f0e0ca2286c3af0c15127e4f88267140a285417381f30a660b0c01485870316273c4d586a112dd0d3e18581f30a66154428684d6860b1eb41338a11143228145058a15060a0ebc194c2c3139d0c164fe857705fd099e13389f481d32b1c567862102fa05ec12381e3057e03a42ab4195860a0652133c2670e5d0ae631783ff0ac6239c39c426784ce136c1948a110c82286c15c852b0212132456786e7069e282c1848681093d190626d83090bd514f62bd831e84cf28141338a110f7a14f45098a15057213243c2873f141514f650882670f7a0ca44f88a150716190450589fd05721324250864715da1c7445283150a7a25bc19c8a1704621f2a320ca150f7a27f415c868d0c82285a346cacd0e161322320c23109422bb4086854912dd150e0038a128573286c2bc89fc84cf1cbc1948a110d1a28144f88a170e3e282c50b8a15071627f42b9823104ce) (ReplayFast.packedGroup 6 0x298c35d89b0877b0cfc1a0898a8063114c01884ad077a1fe21a6c07b145108061a6840704010b5616a8202866b0d0419a44ed83b2072a040c1eb09da0202291c55b0afa181227ec31d1451016e02d80fc874f0e9c2b08449096d13ae1c68696881b2b5c4d642338466182a1c0c3e50702148a182c1d10609038e5a580e2841302d410489f087a715e45194065868601921aac34303260a84195406580ca0caa19ac4af09910c161c4803c84531b5c11442d58fee148a104c0350d0d01ee1b9830b020e02d401d83050066185434389ad144a0e3403d84f5164a208451987af075615e4375407b820e0dcc03d8973146215dc10480b5060a00cc3438a25061618544d6838d049616745158599145908260838373016a08241824107866a0ccc16a837300f60cd4275810706aa063c0058057078714ac1acc52915750d560bc830b06b226142958615031225a2083c2d502f20cd4083853d01d90b5616a833306690b561e9833506e605ec1e18a3b13a60d5416a8a4d0a560d4451d84eb007619e44d786830e46291c04786a103a6062c29f87150ab21fea1a8c38b148d0b560bd89d302aa0d440e886950cbe19e416a89ae86a3055431e81d10dfe2922083c56d09d60c2c3928106866b13f40058335156a14ac2a4433589fa0dcc03d834902f60d4405284130016103419a89ea881b002c185807f0a562a14206861513910d461b9807b02f20d641a889948a930dcc03d834900ad13f61e18a4502f6274c209837300f625dc51d840d06aa19e44d744b58af22672209c09d029d10361c686b887870dcc1e143d386e601ec4bb83c3890e0d521acc977001626720e3c289038d0d5619380b504cd00fe03d803f0616000c01989fc860b0c9c182426784ce00521a8c191066b14ac02b407b807e21ac03d814e84c715e4542407b80f601c2104c4871441032e18585ea807f00fc1044081904e0c0201fc08104c60d4418584f10b261ee419a8413007e137c05a8a2314ca298c30a80cb136228dc1c781d3063a00f453440cb89e20d442c983350786098c065431d8092002c515408182f60202098c4ff0cfe0632076c5730d2229240058a2e810302d40768a530102298c53384f1026219fc0c687a8826313f423e831c81db04c43f180b506aa0206076808086ab29a418584ff03fa0e3400180291361087e18e8a62826304c42a4813101da087c51580490202288210fc1310016087c05a8a36843f03b40804131861617540c6886f0baa167c2f784f10bb6002c3b085ed09e20d642068355096a032e10f830b10f21f7430a890f019604c41e9801c8bdf28c42bb8a228bdb1eac51b45db94c615dc55c45338a6609e436445d58fc602d4511800b146e13e42d9c7a914c5167e541857714a50a660178703053209bc38882588b3b1d4419b459985fe213c1d583390e89159e1c681fc8a8726fc29389bc8a1f149c53c450b800602d40198a1089ef02d450841958ae60652272c0b51469069e11886090b3105de0ba81a702ed1306294852b1511124e11c8b38890b0c2c27884d688f314a42958a6c888b16742224189871a1cd20c2c4f903120614123818b0ba9112e2958a4e888b11142b8856f14e51116537857514e10db61c6836c80f70c2c03d800287b713e4194436b87c6176a1a7c57b06d50d260af8348864313b41a7411f823e0c8213cc2790bdd095e27b8256801b13ac00642b180320ac20a8c47902a1006600c87a287a70f6c249436d8a561e32005c15f00150dae26e878a83ab13840ea42d5871a1ada024c00b009202362948a2c8093002c511836b146215dc125808d09e20c2c0bc803b0f7e28bc16a82370806062c0c9804912e50dae0058a23011a0a561858222811b002c5118295144a289c04680f913a210fc51642958016288c1848b55000d023614a80068017023400583f305df02d4177433b805e073a197c0b508fd053e05a8542811b0cbc1f98a5b011a2984005802f067626c40a78a530cde1b34035838b14c50cee005802f07e6296c0468a610cde1b343ce868714a5039e073836a865f002c0bd8a5685fb1c0c37641e185520782177c7db08fd0b9621c829508a90b4e01686868567139c26b425f8bd62952046c08d0fb6002a124c577152d015e05280568453091c1e44223807617aa097c30b169502be5638aed0a250236005808d014700bc343408d87e611fc3f1800b005e04bc1f9847f014602d44bd818f0682022635686d70cae182c00883ab011a0222051c3f308fe002c104802f016a000c05780df13620e3453183a303a61dc40fc80f9113a0acc01784e501461ac20d8c56703c106360838748825f002c097817b86162d4a097c3f30a1e11fa051c0a3003503fe201833905f902be01780df013e006c1bf81b100fb0f3c30d85b28017002c1f9807d08fe0276019868680e72c1428b8a92801701cc00583f300fa11fc411815503c6074441889e280eb09ec2e1400b80ea01cc4ec83f300fa11fc005882302aa078c0e889e510560e2c4b58123160e037c1f68475045a2d92005c82302aa078c0e8882b001625aa03ac07307e62772039c3f300fa11fc12f80ff00e601d414a882314fe078c33e8677087204bc33c8a750b3e2be411583d280eb0a544118155079e178c0e881e30cfa19dc22282d30602038423a85d3105609ac11e89830802))) (q (ReplayFast.packedGroup 6 0xf60bc83090122054405b83050a0205e405b8305096207441f5838913d600f44f34133862223a205bc019026602da182c0a306090c4613c8176860b27744f589e70ae2027410089a702d6273a158c1ad03431afc059416b871e07f20a8c0a301d9038e18480e28123019c07684e302a202440d086bf0562162c389830102d60fac46b83870f3e0eec0f4855482d7138c158871300321afc0b583050166053a182c4ff14b6149c271879914ad0ac60bc80b705620dcc1f584b107120744182852714d22ad455f8ac11532010c4ce430589fe0c1401e8109159e1954563831115620d540dd899886ab26841aa8a9c862329645358a6f0c7e25fa182c4ff06f6042455a8acf0caa2b1c18281bb13390c164d18355153d0ac60bc80b709fe05ac2938179016e04245678655158e0e045458aa1056218fc4c442b186aa26420b5c16b1551082616f8814834302440a8806701da0c842718179016e160424240b78c861e8c1888217016d02460a8806701da0244104836b02f20ac422984e30d7e019c27781a1060a149c0848667158e2b3c5508a8b00ca2622192c387029a0c941fe8362870f0e5c1c983630ead08261b580671552068627784e30d7e0fac01b84b103420e4c10484b708d61b0421a80c3047207a4152855086d705e4158845306d605aa182c71306090dae2718179056214a41c3430589c6162c18084ef0b6e07a4315855106d61d520b5c52908a6138c3cc8a988123019c0768151072a0ec40bc82b1012208545524091860a057432b829f09c605ac55089891376064c047809100210ec61f98aa8872b14a403380ed02f20ac422984e31042102c1d585f10a590e06271838682a3019c0768151072a138c35f81ad070202cc27b43a7806e11241478112860b0fac18284b0872b0e0452d415182a204cc2298394816707a401980b3039e0e760eb828f06010e5629384e306660e1e3cc84e314ae2a5435f84e3016a282c01985b7016626e40e8885282a305445548381835a138c35f81e907d612c401b804d0726075c15283bb0bc10dee2718a5f13020fac25885b7159a0e240e889b50cba1ada0a8c5290266114c271879906f504ce1ff81b90f460fdc121851902a204ca1bdc3331531098e1318a5286c312ec1c043578a521502083c15f020d0c461218470858f07ac51041ad835a124a0f5c2c30069070e2bd81c281db27440f58a2901da16920f5c0ed144e0dcc1a6400d8e521e9c006804b07c60f42080c125020103b601a80ed144207ac2be83f314520ebc18e80fb144a0b1c51685ef05fd0b1e2be83f314520c7407d8a25075e18841638a2d08060bfc1c587c683d7288c1e98311144a0fcc0f54311860e28a43d7849a860f00dc343412585121aa2076c035024a0fcc51483af144a28b417f80ed14450496092803514420fcc514831d09b603ec2b68a2d0a521e6217ac309006a000c06f846100660bd41b2853284eb12ac1dd83a68413047c1e08b34834313bc314851a824b0fcc511812514520f4c1d785bf1449049651183d3013a28a43d78801075e0dea026c393072e0f441b0830680870d0c3224035806a01345114035806a01344e84035809a00d40d0812507a6010c0f5ca29075e16fa0d0c04d016a19ea092c04d0412289201ac893009a0c4413a80b513e215a40f58035089a068409243119126053a104c20906e60c42104c04d1452013410443298af2272212bc573138904ee01583b3070a0e1c1dd8394809b04ec026825713a90b7640b831684af095c13a41bd8ae62a020d2c3af02ad013602682dd037a010c5298a6307e6296c21f8a61034a1f7216ec2dd062304ec13a42dd906a095e0de830d029e000c16f81a50b0e037c03c404d809a2754188804d00860b7426382570936296a16ec3110ada0b7426f825788a6095c0c643118086013418483f30c2a296c53189b1071e1d02133c5791551013609d81bd009a053a0dec13b037904061f68100837b06f413389d4837b0fcc1338043037a25ec5298a5b06820ebc25c80291362182c5bc88c2837b099c021830912f6296c1d78615136206f453142dd861a13cc26b4285816a25ba13ac0b50ab5099e05a83f30ab509064c9834114f5054e4cf8341150d04062e9827502a5010e021810114ad08061848614837b055c3748282820304040bc80b504ce04ee01984b88203010c09d404583a60e440224043837a275410a81010402010c01482e6808700fc0de897b14b6010c4d8808f06660b4c1c68487050a045c22080ad07461e82080c4f90086121c08083288403010c53481bd842a13e424385d482070ed408141858ae62a5209dc30d016a2e24505408188e61002021c04314ae010c04089d5042a00fc529834d12f60b9c3ee80290316298c35089b08103010c27c813b0666020401f8a6514c2296c0f981bd14ce06140f2c52914c5020610083b680b7090431c4043816a010c18884f905ba0f3401b805b03ca15340a78357010219cc1d8828b0a450c4627c84870739010e4498a0a801f0fb406280c3022a035c0218311001d0c8610a803e837b15fc31081f30fba0c840de45d5816a0052169ca7700f6294a146c2d3065d0496180828d024a04422b0caa900f629a223ec0b508f9156e2798014869b0d345114141891a05022a4c09f0035114e3488a690ae22992203ca6114a6) (q (ReplayFast.packedGroup 6 0x29fc29481850316064c4c280df01fe1bec438801b13b210b42598429013e0bf20c2c00714fe14a40848ac70fa618bc5414173800e0fcc53b416784861e5c0ea40ff82122b1c26486d7054603fc170415f8d7e162c389830082a315fc14886230181053635f858b0e260c1209cc7d310521e9200bc57f002d04ce09e80cc802f0cfc2778621002e091c15f85c30806173443e86ee802f05f400b86990806193424440ef85e20b6c36040e9861a088a060c0e90c0902560d684dd0d7e036404a803708dd02560d684dd0d7e0364180811f028502460038a82809b1e8c0d482430afa06b426e84e90bb2185c31087e90601012e0f181ff03da2bc4180818b1151003607781af0411001e003800b009600341f98a27066613f2006c133001900660c28a56801b013400c800d000e0c742cb404d801a001c1f9800b051a03b200cc007001600340258333144d0036006821501810036026809503ca0c2400384e3001a030401f85eb009a05e400c8a6514c225ec533819304ca0ce4048410387561a8a060c04d0096295a04ac04d14b50036003804d02f20064025830911b6003452b409182060ff404a404d8122001c0bc8019009a104c006c4e30b6e0854006409186122d4c0488139018102460258179000e006409c804d09c616dc35f814d0e26162c1808291013a02420a6c14d151614a4549414d82122b1c54b8a910376261a09cc4e3009606b435f84e30271050e14884e70c4a07dc2a880b70aca0f1c254848d11a504e605a80b3141504ce003830902f2138c00c80e28097028c025411f8d7e06b406c84bf06020a4419d404d8612013400340fb8d1a275200cc57d01f60062025c09d0095046640a8172820304fc12c401987fe00640ea40fb89c603ea025c007001603b427185b7009503ee1ff81b90f46090c3ea40e38bd60632025c007001603b427180e307d612c401b81d700961c4c07d86b1054a111c291404b81c6001c00580ed009605e425881d7006e138c35f846f047204ca07dc4e30649038e003800b01da03ec0718a5b009629844ea897b1362064c1a1816681f7138c38980190d7e162c18082910121038e025814e81230c2406f8003094a163436486130391013627185ea8097001c00580ed035a138c35f804d01c6012c1ae80910d0a0ff41e8800b01da138c06c83010c4e0a442f388d308860df426880b68123001c071835d09c60242025c007001603b427186bf035a038c06c830105220c2446d804d012a05341fc83fd0bae012c1d2861908a20f8c3f5860281c70c242be81b902721e8a05bc1e90aad024635f81ad01b20c04148892b0c321894300404d89c61afc0d683eb072e12c401b804d03ae0a9422386b111a500f619885290a562a6a003c179000e02dc184845316a6001c0af803d09c602440718aaf15462aec4f2852b02121e645638a93007e298c4cb81bb066e2ae412386870592104436181970df21712071c00702be00f453181ad09c61afc05983b881b3075c1cf4091800e057c01e809114c603060a783eb0726138c35f8275016612dc1e882768123001c25881d709c61afc0af803d035a054418086a502860e9a039c06d1525001e1838006809b136c026811e80db149c1fd405384ce296a028c1e70395001e0488309000e014c26f87c509fe2aa41418309000600cc0284053800e014c048817915520c440608282800f014c048830901f60c9c00384df07fe06e43e2833909fe01b4295838300e6064408486670a1216bc07189e880e70c9c07189e280db0c2455a8a69158206443e9869f16a61b5c17089ea800f014c0bc800700e6024406c852b00a6114c0d9830907ba0ddc530400781b214ac029809101f60d2422981b302122bc4080866f005e00cc003897b00da2752080c34900ae298206cc0fb00a602441848179156a2afc53480d90232267206cc231032a14a406c40fb80a60244184810109be1f1427f80fb15222a642da8a5681f7040426f83090f8a13fc0298091007e03ea080c053061205e40808119800600a4039410180a6024422980fb15222a5454c898714ae14ac0ca40fb869205e40db817b0ac2041c2958a6112f627540d9866f005200cc2c989b1022e1104056808f0f290306100807386122d4c17a8003095a0d7c038c6f1043a0de2029c0910612014c1ff81b905721c8419c8073154e296c4c4824b031e04640be869f0cae2d4c00989dd01ae02d404780c100e2048c4dd407380a60fdc1c483ff0e421e9c07d82b90ada0244039872109b60c240808997133a149c1c18b5312d5040604884db020214ac0fe8109036601c45638af50066144a080c30916a60ada039c0fb0ada261c54b8a57031e01cc3e9405380a602440808aa901f615b4141c9891546149c14384a1036626ec5768b050052144a080c10101f615b426d809106122d4c02983550a560a0a1aac0fb0ada136c15bc9eb06b21e62141c799094206cc4f2896b15da2c1414385130052269a0b3c08f056e0b82080c0fb0ada0244184833316a6014c54c8987031e295c20b8167016a1a5434980710cbe19ac5498a57082e2a544ed86090506164408089b886632a342938a8e80a70c245a9836500a611841f2877e86232aa42b88aa4860b0c040a2837882a301340a6868506ba0f42099c4e30265040e278859302060cc44204091945a) (ReplayFast.packedGroup 6 0x53a00cc019005e1f5c35f80190012005c045401982f2002400c80170012012c028803701020252050c5290a4e2aa204aca6914c626c452d816b13f902061858139020101462e4804b802e002402580370102014405a80948097005c004804b0137025405a8a690a4e298a04aca1b0a4e2852025c01700960204028c4c9016a1b9c02889ce8103295c531897b0abe296a028c9ab142a282c0d28a10809713240258a57066a25ea025c285016a1b2c5054017802e012c42a86bf0e2602b2025c0170012001c02780e9002e1c4c0af803301be129406540178066001c00b81dd0f2602c4091885b0142014406280bf0862020200bc0330b9205e40048019002e133c5a5804a80a305bc11c8050809705e40048019002e137427084cd0996001c074804b01c60bac11c80e1016e0f6425d84ab026e1744308404b82f200cc0048019002e03a426e84e1099a132c00380e305d60bec11c80e1016e030c05f83d907da11dc25d8b3b075212641c281e3020a1c3c123817f0d3e191c18b80f10e6d006627f801908a5005e004804b03e2005a025c6bf0012001c1f9804b084600f405981ad0472038404d81750186062c1f6831708ce1b141d78655158e0a844c4404b87e6012c0ba818b001202540e281ad01c2030c1f6882501e22a844ca8a910abe2aba058c02903ba216c2ca80b10395038e01980e281d71afc045c0eb005e04840eb808a81d708e413c8174811712fc1808145011502860ee812301421afc4598530802f1afc00b813d011602b40df88b881d300cc0ed82890399038e0f480ca81b311e452e852714bd034638981a080f3073c162814c809f133c06f8003006601e4061804f0b1a109c25588070da501e626780030066037c436816d02de01e40878843039102b601784bf0195022e017808b010a0f7c05640cb839e0e740e540c181c2204a05bc25101c2030c18d83d881370ef419f852b02a50256147803315e208dc0f18247027e044c085809b05b101ae0f482970602075c0e4406583d213bc31580b704361542025c23f047202ca01fca570af22a6200cc2430f46190c270857b069e05dc0ea827b0235005e22a802d027a0834093844f09161b4c0a040098012005c00c85f309ba034200cc009002e001c02584e101d213742708019007606345308a6313620e4422d83ab0291006610a8018802f01ac032800909ba1384025800701d200645308017007e05ec4bd80fb0326025414f89b0812b0d1433a8659118501d62ce824704a501ae032800909c2012c035807510da0cfc26584c7031a005c04a845b10320eac38089d480eb1374530406b80121384025800701d1019601d8009809615b4004830d0b6e1afc01b80e30c861e8c0eb845704f211ba026c40714ad00260268065001219fc52b404d80d6019412186430012012c2b6800700ea032c2db804d01820e8c549838b0bd603bc3bb81bf044e1e02065c13104910306185855c80eb019400480070cfe29d2035c065001219fc54540658012012c0c680cb0031005e52d8573154900262db804b0bd2001c06c86bf002e01942c186430f4607440eb807514b629844d8833f098e0e340358ae90dfa1b1c07b866914c600241ab40758ada167c2d5825f09de1884000846f04da01d2032c01701b2012c2b68007031a03a452d8a61067e26c446186c5159e2b1c33384ef018201944bd40178d7e036402580070aee03ac32187a3048607440eb818b022a047c09689c1002e271a096c38d0a9e1a64115817c823f2a8400b8aa6822b0e8c2cf89b714ee29fc1c785eb00021ddc237822504da1df2075c573098e03a412b8aa515620e3419f881915d2053c17280fa81b30c9c02581ad0d7e047c06c82430286071206cc18d01b2054418040e9837a294a060c6bf02be0a4431280c080970fcc003804b14a6296c07484cf09ba298c530838b0a522b3426486e50c8e22d44bd803f14ae11642038ad713a903a60258a5b000e294c07484f10b6503a652d8a5701d2047c530878514c503a652d8a5713aa0ebc17f8a6281a307743ff8589079e04ec0f484ab01d609dc31682390606109c0b8818101a1012e08a804b000e03a40968139816a0c2c0018033029e166450a412d9506092c53f852903662c140bf81e310461d7a08ac04b061604061f9850a81d30a54025409587160e34357404f81be013c06180bf08ee2202025c04b07e62a2c04a80e9035226e2074ca91000e29d4549838d0a52145c25085b90cc22b6c1f688c304d22c1c19c80df022a1fcc00e404b820203a43c9809500960612080c0e90f46062c2be8095000e05e40b383f307da29dc5508017025a092c55340e9835205cc074804b80961e1404a80070202062c0c9899701be1bec438814f007610a4381811882030cfc00b878513862ae446182e30fa5012e04a8aaf012a14a42af82ff132a0ebc0a7803b0e26278c025882281d306a40cb8173032a025400381790272064c0748101029e06dc0aa410193762a8c4c485fb01be1bec4388403085a12cc28886d304ee040437640e981d2262437d88710866187a09cc33f002e04e401b81b7112205c40e5823903d106de01b81d703b611bc11c80e102ea17cc409419782e6065c0ca41a9807616da0cbc18b067e0fcc00b8139954e04e45524195812a0fcc5504173812a05cc0c2c00714fa)))) (q (q (ReplayFast.packedGroup 6 0x4200bc32700962ab43538017139502362638089109e112a044ca430a4e2902026c04b0012001c3d78019031e0d040448425009a11fc01986ad0dae195c323850d0022004c297808f01ae0fb42e985428113012c1a080090f5e063c0178088809b02d406c404b8096013404680a10a52010c52740a1809a0fcc04680a1155902361f9852b0a4e2a8a025c1eb07e6013427981f30cda12e4019804b016a1cca039c32b0206141a026c3f30099014607e856a809b01340468073001201440588529014a28e2058c009146a0296175803b02bd0146046807300120142026c08d00e6002405880bb014a013400484e4809b0024294804d014902c600480e9014a1394294804c814b27dc2948a10812b022c290408d897201cc046819b0fb9023603981c10d7a022c0f981c903b607ec180408b8516186a039c06900e3002c0218a2880db0944232406983d601a42948a3e80d307ac523405192ea14a44bc404d816a28e2024c009001603b41b982ee808700241e1800b011900c60c880a5020e01fc005852b0062010c295819106e6002c4f580690079010e0038a848063064427d83730016127c0e887cf1062059412381e30d1e2b3c0a783c9007900ae279802b041600cc2b5402b800e13bc01880090056010c5128a8300162a14045804914ee14ac3db848e809300ac018804309de0024512800b01162a1401b806d14fd010e01584e714f900ae273802b14c2134c5aa814e805700c4024800b09de13fc024803109ce13bc278802b00e2013400584d1099601cc01e80430cde00bc019805080871c6c3668191067e1e7418b8509154e0fb42d7868f00850146005814f14ae014452d40738322002c21b81b309920cfc33786e7151600cc41b87f480e3139c27784f1005600c42698049009a002c27980b1006e140c0f88a971532195c4ed86dd130e01cc19c800900e101ce01b866f0ea61c6c366819109a2132c18a83170a120e241f685cd0a960e142d385a1050210e41168607092216b42fc404d8016013454c89b9005201ca026c19100161344265833f086e01344e4852b016226ea026c0b1067e064401487c90cde0fb436c86cd0e360dd42848043154e16bc34740498062002427784e709a603b451580490e960134206404980120fcc0248a28809b00c400484e7145603b42788a2703e228a43d784ea80872bbc0c8822d0a1217341a5403189e213bc27384f3147628f45258a45067e00c451f8037095e010c52688730a4e291a021c4f309a2115c2b5403189ce13cc52284ef09e228f451b87ab008500ae279802b147629240188a3f09e6139c52284f1147a13bc525856f00871e145234031805613cc41a856a805713c427784e709e6134c015800914ea29f45418a8100620ce41a18497130900c60048a2500162a1453e81910f4a099438d852b14ee00dc337402b89ce002427884ef00562a5455e8ab1145e0cfc005819107322afc0588aa50a561284084864d026900ae2738009005613c427784d300620254059804d146225cc0218a22809b02c4553804d0496296a059c33f001202cc5538a290b9e0644284878f0e32037c116864705b902ce00481f101da02c619f80370c6d025600484f109de139c27984d3144e2a5c5458191016202543c740b180120ce4078807183e20b7c00180710efe037c25688108063002418e84450062289c54b8a990e122bd457780958462295a018c009063a0cfc01883f107de025436b8647118602c420680ec81630cfc19583ad0dde120c0c887ef04ca252c079409586e6002438c84c90a561ebc2928ac080630cfc1b9800908ba1b143238acf09920b8429587af13d600bc3e4402b801213c427784e714562acc548800b0ade2ad4058899500562a84384852b15ea0254264402b89ce13c45488009145626541a0800b156a00c401586cb02ba2aba018c00909ce28ac4ca818f0016270401889e3011e004432b80370d5902c627380091456002c55a84ef156615bc2788a910166270405b80b1154102de1c6852b0ace1bac50983af126a278a059c4e7001228ac0058ab509de2acc2b784f11522134c16f8aa10a562b5c07f89e28163134c3d840ad8af2293204bc1b10aa501161c880970089026e08e83f4812b063c1a087b30219022e54185751509020e155802481031364159407988061992032c34107ad01461c6845b0d2e0ebc29589d6809f06ac11d4025804a18c2026caa7154a2a8442889888063013407a815b0d5611b40418030809b0efc0ad80f506c20b52025ca110a5625c200bc38d0c1d0036208876080130024003804b002e16dc003800d0012098c0268007001a29fc4db8009150a28141f9816b14ed0136068804b801a001c025803b14a5012e2db804b009e04bc026404f801203aa026c007001a29d40048a85009629fc293898504c60ac453e86f5085e13240f182288097001c006804b0fc9006626080188097001c006800904c600cc4ec89b70096172453a404b8012001c0068a8514fe149c26486e7034a20d453b40198a1e29ea006c00d00521f5c2db800d8012001c00c800d002f133c5a9804e801b002400c83210096003400b809a80970064389815f0d7e002427f84530486190c1a78064801b0064006815f03ea00bc03c400d8032132432380170012001c0258095001a0132025c119035e) (q (ReplayFast.packedGroup 6 0xb7c09180270ba611d404681d903be0c04135823d0266017c1cd8400811b174c16f885b014a0232054c0a701c202a41448353060102a607080a70d52178c18040a7851e0c7a052c59507ca216a007c00f034d02860078188813f003c07f4093801e1e62047c00f06dd0226007882480af003c02b4087801e163a042c00f050d020e00785f480ff003c3c3407d801e1fd2039c00f10c501c600788728047003c011406d801e01fa035c00f0d2d01a600782ba80c7003c0d94061801e128202ec00f1599016e007853e80ab000430a404b801e08ca008c49f03f20042022c0011661009600783128043000456b401f86a228fa00ac4d509a6084c2e34001899e16dc00a8045003e274c000830906160c340728a3b004a008419c800f147a28fc1d783510d35009600080e50106009200fc01f00b9009600a80450ad5000602280150ad604940008301014e07642ca400180020a3c2ff81ce803f000400f83cf06a611ba00fc02501ca007c0768309009609b4138826b0042006c23a805b017202fc27d836908ee0154200858300c2018c0b0877b040a1da2031c765040a1dba030c767040a1dd2025c0e505d60c2c06980cd0ed61d6c21385d30295009626a84d304a201c429a401f804a039400f4025800201a4276807c803f005402280010a92007c1bf807d04a204cc2b54015802a017407c835301160094072806b003e187c025405d83f2027c0008ad90f6a0212025c54905f20c2426a830b09a618841f389130b85007e04f80450a920be400f88f101a601740258258803f00040a387f1010d0056184830d09a603b4016801f09fe037c03080b5002a174c1f6806d00c610f44ec4063801e13fc06f806d06120c2c03180ff14e9018e00780df00c501b60078309061a29dc031c8250d02015a030c02d09fe0c344ea8a5b001e0c2c07f8a5680bb0394234405b808a037c02d805d00c21d6c3ac826d003a029c0da4061808a0c2c478841d003a030c053860c80bb081c29c86d280b7037c184830b10e200842558429085a174c282401f808a0c2426a830b09a6007c17482eb05da095402d8245040e0de420482d70b8617640da887080b7007c12a805b008a007c17582ed00ba06d418484d50616133c030806d0b4d0186022801f05d60bb40da82550612135418584d3063621c202ec01f05d200b402e81a3064616a202ec01f04aa016e18484d509a6037c06180bf063604aa00fc06100e60224030801f06020abc02d401f803e000412880e501a6100c0e5827300420ce40e8822d005a03b40b4800f06161a3c5768acf09420cb401f405b81be0c24000830d05e6016c094859b00ba023c031408981be18e4180825100e209fa039c07301120c2418680df0ba6165442d808f8152023623983a081130184022830906160224046825101be06d428284ab07d1023626a84d301aa237c2e5408980c2023a039c06100e60224046808f881e10240a580df008a0c2418583e9019a09440da408d89aa134c06f8505019e12ac24e85c0811301cc0e88061005a011418484d50616000418684d301120c040da82b50552042c29b8111089e12cc2f283e9018e03242e34089861200b422984d50616134c12880e500e2171c20483e90316003c25180ec80e7018418484d50616134c039830104a2039403885c7092a0334204814b01060fa2039c061005a011418484d50616133c17982af036a1e0c036c42b10e101860538061042e024a030c01f0002072a026c00f046d007e1848001061a0134053820f0422007c030805d08f60f841d0404d811201b40f1802d01da0c342698301024a077c3548015022e0a9c046807300990236016830d08f90226036802d008a135426784530112084404685d90369022601685f7061a014c185803f075e0c24229806d008a022421585d910e1022618484d50616133c0008089011a029c107801b003e039c030408d86021aa415682a70b4502260f184cf09a614742a381c280db0c2426a830b09a6094407280710b86171c03685470812020c30e83e8810709cc23a40738316003c578407186120c2c13d827d0bbe17741f4406b84f609f42a44069800212fc0ef8083039901363bc876d02c21dca012c02504de09b42a44025858a131418082a90049012e00082cd059e0212022c4cf09a606740f54043801e1322020c00f021100f600781d3008900b6004800b01d9006617980c0802f1af42b48301049e13cc2b48199030d0046016801104320a4a008c20311ba0a4a007c3f3001e005c01e8011147e005c0078019007b12e40f984f30d7a070431981fb01160c040ed81c8803314a40088a46802f01a4008c00f001201c2007c00f007a005c00881eb05ce070435983da802f003c01e817b084a012c00480070f5e00640c78043053e150c3508aa2801f01340078011811214ac2948a4e801f003c00c81eb09c615a429d400f809a012c1a0808d001e0b0c212400f861e01340258341011a07ac0ac83a303e60b0435e800500ce02ac00785290a860e4404780a107560102007c067009a012c1a0808d03d605640f984f3002e14ac2a1808f01420eac14e800f0d9e1f740c5819f00222aac32b871900e5003e0f581f309e6012c329865b15b6004418b818b001e060c11c823f05a2038c03540a18096023c0f984f30682182c36786530e2e) (ReplayFast.packedGroup 6 0x191c32f838d1186011c028806880330004005800909fe114c194857900f600c455a80170bb2136400880570bee062c24f80f90bfa078200ac00f001a000400483730059003e0068013001e006402a801507e6000401c801d1542015c0c586fb01be0d9c05e801a8033000400680130016030400c89890002004c030871d008600ac10a8037002e00e42578339132a25a402b803b0316147c2ac899703a60e4402d4019801a009c142400f801a004c000800b03e2014c4c4849f03a2018457681650316010c36b803903e22a84010800102f6005c24f80f9055207e40f8800b0056002404b804507560f1416585450ba20cac06d800e8027000400480ed03e228a4000800901da127c07c82a902f6005c0fc802b00920f4c4b98021135a0e340358a2b012e0eac2df400d8002002451180010016003400b801300be127c0f881d10032030422980530042030c1c6805914c2192c53140198026127c07c82a903f200bc000802b0012010c03186e70cde00644bd8a61004226c404b835b14c5006600981f114b50056000800b07e6014a009c597001a005c4bd89d5002201544d84011875e0004005802b00e60e3417b802308b615b427f84530f8e0fb419c863b01021764201856301ba0dc400a884d0b8d0036190897a800b0014009803e800b012c0098017000a13442b680190022296c01480a113610016000804b031e002c0098017000a0c3c006805314b6021c05982310496091c5528aa70a7a094a006c04b001a00cc0088013002e012c08380010016001418784ff08a6298c29e838b00ea18ea006c013002e0004025800b009e041c5348441043e13fc53184f50019013e000804b031e015c52d404b8026005c0008009069a004c00b8001001202640764013800200241a08013015203b451481f90056127c02583ab0aa6013c1c58a2c809f15640e88009010628b2025c0010012004c0548a290682182c3678adb097a28b2009c05d068200040c780650c16012c30786cf0db2117c3298aed160a004c086816502fa107c12e858505360894027406580020174036834100ce0c5422f80410d1e04342c2818f04c2004c32b86530d3e1b3c261817d065a0af412d85b1044a1054241806480db0d04000818f159e1954563832d002605f420180d7048e034a033c18f06821b143668647159e19545638af500860cb4009817d021a05942c28415090609742d8822505361014338823480bb0d04000805d0a2a10840c780890a5e119c36284830caa2b1c00984c302fa106412e82bd0b620894032c405049a194437b405d8682000400480a901da28a40fc802b093e0744516838b0106040c307403f842a005e0008007002e0fcc54540179526000401f8a7507160dcc0008179016e002c54c805d001207f400b405d94ea295c0008179016e249c49189b9007e002c54c805d0086018c372864715ea0fcc545838d118601cc03e8069083612041e5843b0c92129c594816307ea08c4577810d068d017e00481f100ce00bc4bd8a571446296c0108687001626c452984ff014a01cc02f83ab08fe00ac24f80f903f20a2404b405f8086191c02e86690dca19743ce836d007a2aea028c33d08c6026a027c64f0469007600080090039011627381b10aa100b605a8016801f0d0419c830f0df600b44c78241001e259a01cc06d000100b637d898c803f001c000401d80660cba008c011000100660468000802f009c23f401180c202bc0204001803a004435e8017005200040ee8027058616f40948019047202540904019803a077400881710b12066200bc011003a005c01980190a762c740f780aa8033219c00bc011003a007c4238019002e0ba40ed86bf0d66004400e86bd03e61ad40e4808b119e12642568b3a802f005c008401f8022007435e823900ed00760f58011803e01441f98a3f00220c245a989d3075e023a008c05107e628fc51d801d148e00b44bb80650ad6017c008402d8ad6007c02780e901c5007651b801f00a20fcc51f82c7007215ac062802701be00741f98a3f071a07e424f80450da2074432f87e6803b0e344e9802d075e116c03f8a4d0046291437380710672292c06e82210039011600f805107e628fc24f87db03a22934056807100d6292c522864b148d00e62b5805112ee0d041f98a3f018a009c01183af002300444e9401f9492007c51d868b00a20fcc51f803913a61cf40494039803e028c51d401f807229243458a37003e0b1c02883f3147e01cc01a83af0161007e524801f0d16017200fc09d14760fcc00f8051147e1b94334807f13a607e424f81d103ba291c02d89af02ae15641d58044813b02742b54051817228f201cc05f135d00d61188024805b00d40168039014e28fa01cc035005a00e402840a7806a00b44e980ed014e28f41d7802306720e3403f86e115b60c64033802d15da116c0398a450bda031c0b28169031616141b88a48818f074c52340c5804e26ba055c0ab0195030e19489b0818312d44bd40ab806602aa05fc00908fd005e00b81ea817707ac14c40b990d615aa05bca27001228f2059c86500c102c60e8849f13a500fe004803f0016289a04ac6bd012902ae0ed81c6815307c407640a780f628da052ca5314b629841c6806a811b063c02b405f804e15aa022c02b0aa500060008002804f1a2405480a7008a))) (q (ReplayFast.packedGroup 3 0x5c1258009031602ec06f86fb080623c419c87f10daa01ba009c001000e0014009818f1309004e0008007049600142cf804c801f003c0008007000a28140198001000a001c1ea8a76801f000400280070b3e0dcc083800f002e009c4ec89b7013e00040028985010a29fa008c00501220002007c0bf0001003606f81330e06091c2dd8078800b0014000800d0026003c00a801900c21c74021865f001201ec00b803900360074008803d13c900764b4809f134d006e00980010072002c24f80f903f207441548025006a08bc0e8800900f6005c02186d706e602d423f801b12d2270409e83c9008a1f44369401b8086) (q (ReplayFast.packedGroup 2 0x2400882d3002e29dc502800300ae06440c7803b14fa2614274809f001a2762008c30d003e00145aa8a04801f0004003800e800700140008009000e000c512400f800a00040048a24800700040038003000a294a001c0110002001c002800f140a00041258005000e167c026802f0026000c000802702f6) (ReplayFast.packedGroup 0 0x400380050fc6001400f8001001e002c1318a530082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22658 : (runProg 6 (evenMask 217) (s22658,get4 s22658 0) p22658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h85 h89 h105 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s22658 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5303,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1209 32),(R Z7441 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2183 u105 105),(R Z3155 u117 117)⟩,⟨⟨Z341,Z5859,Z341,Z341⟩,⟨Z1466,(R (R Z7751 u41 41) u105 105),Z1466,Z1466⟩,(R u48 Z2403 48),Z3455⟩,⟨⟨(R u9 Z637 9),(R (R Z6424 u41 41) u105 105),(R u9 Z637 9),(R u9 Z637 9)⟩,(R u96 Z1655 96),Z2647,Z3761⟩,⟨⟨Z967,(R Z6838 u89 89),Z967,Z967⟩,(R Z1918 u117 117),(R (R Z2942 u89 89) u105 105),Z4520⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5473,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),(R (R Z7494 u41 41) u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2259 48),(R u119 Z3248 119)⟩,⟨⟨Z382,(R (R Z6004 u41 41) u105 105),Z382,Z382⟩,⟨(R u32 Z1533 32),(R (R Z7797 u41 41) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2461 48),Z3506⟩,⟨⟨(R Z697 u10 10),Z6564,(R Z697 u10 10),(R Z697 u10 10)⟩,(R Z1761 u66 66),Z2678,Z3813⟩,⟨⟨Z1022,Z6881,Z1022,Z1022⟩,(R Z1971 u118 118),Z2993,Z4871⟩⟩,⟨⟨⟨Z267,Z5671,Z267,Z267⟩,⟨(R u74 Z1352 74),(R Z7607 u118 118),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2315,Z3318⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6084 u118 118),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1580 32),(R (R Z7832 u41 41) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2484 112),Z3620⟩,⟨⟨Z765,(R (R Z6632 u41 41) u105 105),Z765,Z765⟩,Z1822,(R Z2759 u50 50),Z3859⟩,⟨⟨(R u85 Z1071 85),(R (R Z7016 u41 41) u105 105),(R u85 Z1071 85),(R u85 Z1071 85)⟩,(R u119 Z2020 119),Z3046,Z5072⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5760,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1425 32),(R (R (R Z7712 u41 41) u89 89) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2360 48),Z3380⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R (R Z6321 u41 41) u105 105),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,(R u32 Z1631 32),(R u113 Z2557 113),Z3661⟩,⟨⟨Z894,(R Z6688 u118 118),Z894,Z894⟩,Z1858,(R Z2865 u55 55),Z3885⟩,⟨⟨(R Z1147 u118 118),Z7151,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2067 112),Z3094,Z5185⟩⟩⟩,⟨⟨⟨⟨Z159,Z5309,Z159,Z159⟩,⟨(R u32 Z1218 32),(R Z7448 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u75 Z2225 75),Z3163⟩,⟨⟨(R Z349 u67 67),Z5870,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u85 Z1500 85),(R Z7762 u118 118),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2411 48),Z3462⟩,⟨⟨Z659,(R Z6504 u89 89),Z659,Z659⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2652 u50 50) u51 51),Z3765⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6856 u41 41) u105 105),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,Z1924,Z2959,Z4732⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5505,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u9 Z1264 9),(R (R Z7539 u41 41) u105 105),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u112 Z2273 112),(R u119 Z3254 119)⟩,⟨⟨Z392,Z6024,Z392,Z392⟩,⟨(R u96 Z1547 96),(R (R Z7802 u41 41) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2472 112),Z3528⟩,⟨⟨(R u74 Z714 74),Z6580,(R u74 Z714 74),(R u74 Z714 74)⟩,Z1770,(R u49 Z2687 49),Z3828⟩,⟨⟨Z1028,(R Z6935 u89 89),Z1028,Z1028⟩,(R Z1976 u118 118),Z2998,Z4910⟩⟩,⟨⟨⟨Z275,Z5706,Z275,Z275⟩,⟨Z1371,(R (R Z7615 u41 41) u105 105),Z1371,Z1371⟩,Z2336,Z3331⟩,⟨⟨(R u75 Z545 75),Z6112,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u96 Z1601 96),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3637⟩,⟨⟨(R u75 Z769 75),(R (R Z6644 u41 41) u105 105),(R u75 Z769 75),(R u75 Z769 75)⟩,Z1844,(R u119 Z2823 119),Z3863⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7021 u41 41) u105 105),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R u48 Z2032 48),Z3050,Z5140⟩⟩,⟨⟨⟨Z308,Z5791,Z308,Z308⟩,⟨(R u32 Z1432 32),(R (R (R Z7717 u41 41) u89 89) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2364 48),Z3392⟩,⟨⟨(R u74 Z605 74),Z6328,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u96 Z1643 96),(R u113 Z2603 113),Z3670⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6724 u41 41) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1864,(R u119 Z2876 119),Z4072⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R (R Z7156 u41 41) u105 105),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,(R u112 Z2074 112),Z3105,Z5230⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5362,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),(R (R Z7461 u41 41) u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u75 Z2235 75),Z3181⟩,⟨⟨Z356,Z5930,Z356,Z356⟩,⟨(R u85 Z1507 85),(R (R Z7776 u41 41) u105 105),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2431 112),Z3491⟩,⟨⟨(R Z669 u73 73),(R (R Z6516 u89 89) u118 118),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1723,Z2670,Z3773⟩,⟨⟨Z993,Z6861,Z993,Z993⟩,Z1943,(R Z2971 u50 50),Z4775⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5586,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,(R (R Z7550 u41 41) u105 105),Z1316,Z1316⟩,(R u112 Z2281 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z404,Z6048,Z404,Z404⟩,⟨(R u96 Z1557 96),(R (R Z7820 u41 41) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2476 112),Z3569⟩,⟨⟨Z738,Z6600,Z738,Z738⟩,Z1796,Z2743,Z3832⟩,⟨⟨Z1035,(R (R (R Z6985 u41 41) u89 89) u105 105),Z1035,Z1035⟩,Z2004,Z3015,Z5001⟩⟩,⟨⟨⟨Z282,Z5727,Z282,Z282⟩,⟨(R u75 Z1396 75),(R Z7688 u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R Z2343 u105 105),Z3339⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z6148,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,(R u96 Z1605 96),(R u113 Z2512 113),Z3644⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6650 u41 41) u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1848,(R u119 (R Z2835 u117 117) 119),Z3869⟩,⟨⟨Z1095,(R (R Z7088 u41 41) u105 105),Z1095,Z1095⟩,(R u48 Z2044 48),Z3074,Z5146⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5813,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),(R Z7731 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2378 112),Z3397⟩,⟨⟨Z621,Z6372,Z621,Z621⟩,(R u96 Z1647 96),(R u119 (R u113 Z2613 113) 119),Z3715⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6792,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1870,(R u49 Z2898 49),Z4336⟩,⟨⟨(R u85 Z1186 85),(R (R Z7404 u41 41) u105 105),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2153,Z3111,Z5264⟩⟩⟩,⟨⟨⟨⟨Z187,Z5414,Z187,Z187⟩,⟨(R u96 Z1241 96),(R (R Z7472 u41 41) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2249 48),(R Z3208 u118 118)⟩,⟨⟨Z377,Z5956,Z377,Z377⟩,⟨(R u32 Z1522 32),(R (R Z7781 u41 41) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2435 112),Z3498⟩,⟨⟨(R Z692 u10 10),(R (R Z6542 u41 41) u105 105),(R Z692 u10 10),(R Z692 u10 10)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2674,Z3799⟩,⟨⟨Z1016,(R (R Z6866 u41 41) u105 105),Z1016,Z1016⟩,Z1957,Z2985,Z4817⟩⟩,⟨⟨⟨Z247,Z5649,Z247,Z247⟩,⟨(R u74 Z1347 74),(R (R Z7583 u89 89) u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2295,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u74 Z498 74),Z6072,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1561 96),(R (R (R Z7825 u41 41) u105 105) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2480 112),Z3615⟩,⟨⟨Z748,(R Z6612 u118 118),Z748,Z748⟩,Z1818,Z2750,Z3852⟩,⟨⟨Z1039,(R (R Z7002 u41 41) u105 105),Z1039,Z1039⟩,(R u119 Z2015 119),Z3032,Z5056⟩⟩,⟨⟨⟨Z289,Z5745,Z289,Z289⟩,⟨(R Z1408 u89 89),(R Z7702 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R Z2347 u105 105),Z3359⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z6168,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,Z1624,(R u113 Z2550 113),Z3651⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6668,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1853,Z2840,Z3876⟩,⟨⟨(R u85 Z1124 85),(R (R Z7130 u41 41) u105 105),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2058 112),Z3080,Z5167⟩⟩,⟨⟨⟨Z329,Z5830,Z329,Z329⟩,⟨(R u96 Z1456 96),(R Z7743 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2388 112),Z3437⟩,⟨⟨Z628,Z6400,Z628,Z628⟩,(R u96 Z1651 96),(R u113 Z2617 113),Z3756⟩,⟨⟨Z936,(R Z6813 u118 118),Z936,Z936⟩,(R (R Z1896 u5 5) u33 33),(R u49 Z2911 49),Z4452⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z7434 u89 89),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u74 Z2177 74),Z3128,Z5277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5304,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1210 32),(R Z7442 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2189,(R Z3156 u117 117)⟩,⟨⟨Z346,Z5862,Z346,Z346⟩,⟨Z1476,(R (R Z7752 u41 41) u105 105),Z1476,Z1476⟩,(R u48 Z2406 48),Z3456⟩,⟨⟨Z646,(R Z6432 u118 118),Z646,Z646⟩,(R u96 Z1656 96),Z2648,Z3762⟩,⟨⟨(R Z984 u81 81),Z6840,(R Z984 u81 81),(R Z984 u81 81)⟩,(R Z1920 u117 117),Z2946,Z4536⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5476,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u9 Z1257 9),(R (R (R Z7515 u41 41) u89 89) u105 105),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2260 48),Z3250⟩,⟨⟨Z385,Z6008,Z385,Z385⟩,⟨(R u32 Z1534 32),(R (R (R Z7798 u41 41) u105 105) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2462 48),Z3510⟩,⟨⟨(R u74 Z702 74),(R (R Z6573 u41 41) u105 105),(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z1762 u66 66),Z2679,Z3816⟩,⟨⟨Z1024,Z6883,Z1024,Z1024⟩,(R Z1973 u118 118),Z2994,Z4875⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5679,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u74 Z1353 74),Z7611,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2329,Z3320⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6092,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),Z7852,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2485 112),Z3632⟩,⟨⟨Z766,(R (R (R Z6634 u41 41) u105 105) u118 118),Z766,Z766⟩,Z1828,(R u119 Z2818 119),Z3860⟩,⟨⟨(R u85 Z1076 85),(R (R (R Z7017 u41 41) u105 105) u118 118),(R u85 Z1076 85),(R u85 Z1076 85)⟩,(R u119 Z2022 119),Z3047,Z5103⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5785,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1426 32),(R (R (R (R Z7713 u41 41) u89 89) u105 105) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2361 48),Z3384⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R (R Z6322 u41 41) u105 105),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,(R u32 Z1632 32),(R u113 Z2558 113),Z3663⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6704,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1859,Z2866,Z3886⟩,⟨⟨Z1148,(R (R Z7152 u41 41) u105 105),Z1148,Z1148⟩,(R u112 Z2070 112),Z3101,Z5186⟩⟩⟩,⟨⟨⟨⟨Z160,Z5312,Z160,Z160⟩,⟨(R u32 Z1219 32),(R (R Z7454 u41 41) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2232,Z3164⟩,⟨⟨(R Z352 u67 67),Z5871,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u85 Z1501 85),(R (R Z7769 u41 41) u105 105),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2428 112),Z3464⟩,⟨⟨(R Z665 u73 73),(R (R (R Z6506 u41 41) u89 89) u105 105),(R Z665 u73 73),(R Z665 u73 73)⟩,(R u113 (R u65 Z1701 65) 113),Z2664,Z3767⟩,⟨⟨Z989,Z6857,Z989,Z989⟩,Z1930,Z2962,Z4757⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5508,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u9 Z1270 9),(R (R Z7546 u41 41) u105 105),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u112 Z2274 112),(R u119 Z3255 119)⟩,⟨⟨Z400,Z6032,Z400,Z400⟩,⟨(R u96 Z1548 96),(R Z7803 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2473 112),Z3564⟩,⟨⟨(R u74 Z715 74),(R Z6584 u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u49 Z2698 49),Z3829⟩,⟨⟨Z1029,(R (R Z6939 u41 41) u105 105),Z1029,Z1029⟩,Z1977,Z2999,Z4916⟩⟩,⟨⟨⟨Z276,Z5707,Z276,Z276⟩,⟨Z1375,(R (R Z7616 u41 41) u105 105),Z1375,Z1375⟩,Z2337,Z3333⟩,⟨⟨(R u75 Z548 75),Z6140,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u96 Z1602 96),(R u113 Z2506 113),Z3639⟩,⟨⟨Z774,(R (R Z6645 u41 41) u105 105),Z774,Z774⟩,Z1845,(R u119 Z2832 119),Z3864⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R Z7030 u118 118),(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,(R u48 Z2035 48),Z3051,Z5143⟩⟩,⟨⟨⟨Z309,Z5801,Z309,Z309⟩,⟨(R u96 Z1440 96),(R Z7720 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2375 112),Z3393⟩,⟨⟨(R u74 Z607 74),(R Z6332 u118 118),(R u74 Z607 74),(R u74 Z607 74)⟩,(R u96 Z1644 96),(R u113 Z2604 113),Z3708⟩,⟨⟨Z920,(R (R Z6741 u41 41) u105 105),Z920,Z920⟩,Z1865,(R Z2892 u118 118),Z4172⟩,⟨⟨(R u119 Z1181 119),(R (R Z7157 u41 41) u105 105),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u112 Z2076 112),Z3106,Z5257⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5368,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),(R (R Z7468 u41 41) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2236 u105 105),Z3182⟩,⟨⟨Z357,(R Z5934 u118 118),Z357,Z357⟩,⟨Z1508,(R (R (R Z7777 u41 41) u105 105) u118 118),Z1508,Z1508⟩,(R u112 Z2432 112),Z3493⟩,⟨⟨(R Z670 u73 73),(R Z6524 u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R Z1733 u33 33) u50 50),Z2671,Z3774⟩,⟨⟨Z999,Z6862,Z999,Z999⟩,Z1951,Z2982,Z4779⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5597,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1329,(R (R Z7551 u41 41) u105 105),Z1329,Z1329⟩,(R u112 Z2285 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z405,(R Z6060 u89 89),Z405,Z405⟩,⟨(R u96 Z1558 96),(R (R Z7821 u41 41) u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2477 112),Z3572⟩,⟨⟨Z739,(R (R Z6602 u41 41) u105 105),Z739,Z739⟩,(R Z1814 u67 67),Z2744,Z3843⟩,⟨⟨Z1036,(R (R Z6987 u89 89) u118 118),Z1036,Z1036⟩,(R u119 Z2006 119),(R Z3023 u51 51),Z5007⟩⟩,⟨⟨⟨Z283,Z5733,Z283,Z283⟩,⟨(R u75 Z1403 75),(R (R (R Z7690 u41 41) u89 89) u105 105),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R Z2344 u105 105),Z3351⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6152 u118 118),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R u96 Z1606 96),(R u113 Z2513 113),Z3645⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6652 u41 41) u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1850,(R u119 (R Z2836 u117 117) 119),Z3872⟩,⟨⟨Z1114,(R (R Z7100 u41 41) u105 105),Z1114,Z1114⟩,(R u48 Z2047 48),Z3075,Z5147⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5815,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),(R Z7732 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2385 112),Z3433⟩,⟨⟨Z622,(R (R Z6374 u41 41) u105 105),Z622,Z622⟩,(R u96 Z1648 96),(R u119 (R u113 Z2614 113) 119),Z3719⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6799 u41 41) u105 105),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z1871,(R u49 Z2902 49),Z4352⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z7414,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R (R Z2158 u10 10) u41 41),Z3115,Z5265⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5417,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),(R (R Z7473 u41 41) u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2253 48),(R Z3210 u118 118)⟩,⟨⟨Z378,Z5992,Z378,Z378⟩,⟨(R u32 Z1530 32),(R Z7790 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2436 112),Z3500⟩,⟨⟨(R Z693 u10 10),Z6548,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1749,Z2675,Z3800⟩,⟨⟨Z1017,(R (R Z6867 u41 41) u105 105),Z1017,Z1017⟩,Z1959,Z2988,Z4848⟩⟩,⟨⟨⟨Z261,Z5652,Z261,Z261⟩,⟨Z1348,(R (R Z7590 u41 41) u105 105),Z1348,Z1348⟩,Z2303,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u74 Z501 74),(R (R Z6074 u41 41) u105 105),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1575 32),(R (R (R Z7826 u41 41) u105 105) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2481 112),Z3616⟩,⟨⟨(R Z749 u11 11),Z6624,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1819,Z2754,Z3854⟩,⟨⟨Z1040,(R (R Z7009 u41 41) u105 105),Z1040,Z1040⟩,(R u119 Z2017 119),Z3035,Z5062⟩⟩,⟨⟨⟨Z293,Z5746,Z293,Z293⟩,⟨(R u32 Z1414 32),(R (R (R Z7705 u41 41) u89 89) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2349 48),Z3372⟩,⟨⟨(R Z590 u11 11),Z6296,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u32 Z1627 32),(R u113 Z2551 113),Z3656⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6678 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1854,Z2852,Z3878⟩,⟨⟨(R u85 Z1126 85),(R (R Z7138 u41 41) u105 105),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2061 112),Z3081,Z5178⟩⟩,⟨⟨⟨Z330,Z5837,Z330,Z330⟩,⟨(R u96 Z1457 96),Z7747,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2389 112),Z3439⟩,⟨⟨(R u9 Z630 9),Z6412,(R u9 Z630 9),(R u9 Z630 9)⟩,(R u96 Z1652 96),Z2628,Z3758⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z6832 u41 41) u89 89) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R Z1897 u5 5) u33 33),(R u113 Z2921 113),Z4460⟩,⟨⟨(R u119 Z1192 119),(R Z7435 u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u74 Z2178 74),Z3130,Z5280⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5305,Z141,Z141⟩,⟨(R u32 Z1215 32),(R (R Z7446 u41 41) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2212 u11 11) u41 41),(R Z3157 u117 117)⟩,⟨⟨(R Z347 u67 67),Z5865,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1482,(R (R Z7753 u41 41) u105 105),Z1482,Z1482⟩,(R u48 Z2408 48),Z3458⟩,⟨⟨Z648,Z6440,Z648,Z648⟩,(R u96 Z1657 96),(R (R Z2650 u50 50) u51 51),Z3763⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6841 u41 41) u105 105),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R Z1922 u117 117),Z2956,Z4620⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5480,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1258,(R (R Z7524 u41 41) u105 105),Z1258,Z1258⟩,(R u48 Z2261 48),(R u119 Z3252 119)⟩,⟨⟨Z386,(R Z6012 u118 118),Z386,Z386⟩,⟨(R u32 Z1535 32),(R (R Z7800 u41 41) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2465 48),Z3512⟩,⟨⟨(R u74 Z703 74),(R (R Z6574 u41 41) u105 105),(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1763 u66 66),Z2680,Z3823⟩,⟨⟨Z1025,Z6886,Z1025,Z1025⟩,(R Z1974 u118 118),Z2995,Z4900⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5692,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1355 u89 89),(R (R Z7612 u41 41) u105 105),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2331,Z3326⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6096,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u96 Z1599 96),(R u112 Z2487 112),Z3633⟩,⟨⟨(R u75 Z767 75),(R (R (R Z6636 u41 41) u105 105) u118 118),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1834,(R u119 Z2821 119),Z3861⟩,⟨⟨(R u85 Z1082 85),(R (R Z7019 u41 41) u105 105),(R u85 Z1082 85),(R u85 Z1082 85)⟩,(R u119 Z2023 119),Z3048,Z5104⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5787,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1430 32),(R (R (R Z7715 u41 41) u89 89) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2362 48),Z3385⟩,⟨⟨(R u75 Z599 75),(R (R Z6323 u41 41) u105 105),(R u75 Z599 75),(R u75 Z599 75)⟩,(R u32 Z1636 32),(R Z2574 u118 118),Z3665⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6712,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1860,(R u119 Z2872 119),Z4060⟩,⟨⟨(R u85 Z1175 85),(R (R (R Z7153 u41 41) u105 105) u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2071 112),Z3103,Z5189⟩⟩⟩,⟨⟨⟨⟨Z161,Z5316,Z161,Z161⟩,⟨(R u32 Z1221 32),Z7455,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u75 Z2233 75),Z3165⟩,⟨⟨Z353,Z5872,Z353,Z353⟩,⟨Z1502,(R Z7771 u118 118),Z1502,Z1502⟩,(R u112 Z2429 112),Z3488⟩,⟨⟨(R Z666 u73 73),(R (R (R Z6508 u41 41) u89 89) u105 105),(R Z666 u73 73),(R Z666 u73 73)⟩,(R u113 (R u65 Z1704 65) 113),Z2667,Z3769⟩,⟨⟨Z990,(R Z6858 u118 118),Z990,Z990⟩,Z1931,(R Z2968 u50 50),Z4763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5537,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R (R (R Z7547 u41 41) u105 105) u118 118),Z1307,Z1307⟩,(R u112 Z2279 112),Z3260⟩,⟨⟨Z401,Z6044,Z401,Z401⟩,⟨(R u96 Z1549 96),(R Z7811 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2474 112),Z3566⟩,⟨⟨Z721,Z6592,Z721,Z721⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2736,Z3830⟩,⟨⟨Z1030,(R (R Z6952 u41 41) u105 105),Z1030,Z1030⟩,Z1978,Z3006,Z4926⟩⟩,⟨⟨⟨Z277,Z5712,Z277,Z277⟩,⟨(R Z1383 u11 11),(R (R Z7617 u41 41) u105 105),(R Z1383 u11 11),(R Z1383 u11 11)⟩,Z2341,Z3335⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z6142 u41 41) u105 105),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u96 Z1603 96),(R u113 Z2508 113),Z3641⟩,⟨⟨Z777,(R (R Z6646 u41 41) u105 105),Z777,Z777⟩,Z1846,(R u119 Z2833 119),Z3866⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R Z7071 u89 89),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,(R u48 Z2038 48),Z3052,Z5144⟩⟩,⟨⟨⟨Z310,Z5807,Z310,Z310⟩,⟨(R u96 Z1444 96),(R (R Z7726 u89 89) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2376 112),Z3394⟩,⟨⟨Z618,Z6340,Z618,Z618⟩,(R u96 Z1645 96),(R u113 Z2605 113),Z3710⟩,⟨⟨Z924,(R Z6782 u89 89),Z924,Z924⟩,Z1866,Z2893,Z4296⟩,⟨⟨(R u119 Z1184 119),(R Z7166 u118 118),(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2136,Z3108,Z5260⟩⟩⟩,⟨⟨⟨⟨Z185,Z5381,Z185,Z185⟩,⟨(R u96 Z1236 96),(R (R (R Z7469 u41 41) u105 105) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2243 48),Z3184⟩,⟨⟨Z359,Z5942,Z359,Z359⟩,⟨(R u85 Z1512 85),(R (R Z7779 u41 41) u105 105),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2433 112),Z3495⟩,⟨⟨Z671,(R Z6532 u89 89),Z671,Z671⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2672,Z3793⟩,⟨⟨Z1005,(R (R Z6863 u41 41) u105 105),Z1005,Z1005⟩,Z1954,Z2983,Z4794⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5603,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1330 u10 10),(R Z7580 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2286 112),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z6064,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1559 96),(R (R Z7822 u41 41) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2478 112),Z3579⟩,⟨⟨Z740,(R (R Z6604 u41 41) u105 105),Z740,Z740⟩,(R Z1815 u67 67),Z2748,Z3847⟩,⟨⟨Z1037,(R Z6991 u89 89),Z1037,Z1037⟩,(R u119 Z2009 119),(R Z3025 u51 51),Z5028⟩⟩,⟨⟨⟨Z287,Z5743,Z287,Z287⟩,⟨(R u75 Z1405 75),(R Z7695 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2345,Z3352⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6160,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R u96 Z1607 96),(R u113 Z2518 113),Z3647⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6656 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1851,(R u119 (R Z2837 u117 117) 119),Z3874⟩,⟨⟨Z1121,(R (R (R Z7121 u41 41) u89 89) u105 105),Z1121,Z1121⟩,(R u48 Z2048 48),Z3077,Z5157⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5816,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),(R (R Z7734 u41 41) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2386 112),Z3434⟩,⟨⟨(R u9 Z624 9),Z6380,(R u9 Z624 9),(R u9 Z624 9)⟩,(R u96 Z1649 96),(R u113 Z2615 113),Z3722⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6810,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z1874,(R u49 Z2904 49),Z4360⟩,⟨⟨(R u85 Z1188 85),(R (R Z7416 u41 41) u105 105),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R (R Z2159 u10 10) u41 41),Z3117,Z5266⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5453,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),(R Z7482 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2254 48),Z3234⟩,⟨⟨Z379,Z5996,Z379,Z379⟩,⟨(R u32 Z1531 32),Z7794,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2437 112),Z3501⟩,⟨⟨(R Z694 u10 10),(R Z6552 u118 118),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1750,Z2676,Z3810⟩,⟨⟨Z1018,(R (R Z6868 u41 41) u105 105),Z1018,Z1018⟩,Z1963,Z2990,Z4854⟩⟩,⟨⟨⟨Z262,Z5658,Z262,Z262⟩,⟨(R u74 Z1349 74),(R (R Z7598 u41 41) u105 105),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2305,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z504 74),(R (R Z6076 u41 41) u105 105),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1577 32),(R (R Z7830 u41 41) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2482 112),Z3618⟩,⟨⟨(R u75 Z761 75),Z6628,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1820,(R Z2755 u50 50),Z3855⟩,⟨⟨Z1041,(R Z7011 u118 118),Z1041,Z1041⟩,Z2018,Z3044,Z5068⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5749,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1419 32),(R (R Z7707 u89 89) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2352 48),Z3375⟩,⟨⟨(R Z591 u10 10),Z6316,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u32 Z1628 32),(R u113 Z2552 113),Z3658⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6680 u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1856,(R Z2862 u55 55),Z3880⟩,⟨⟨(R u85 Z1127 85),(R (R Z7145 u41 41) u105 105),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2064 112),Z3087,Z5183⟩⟩,⟨⟨⟨Z335,Z5849,Z335,Z335⟩,⟨(R u96 Z1458 96),(R (R Z7748 u41 41) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2390 112),Z3452⟩,⟨⟨(R u9 Z631 9),Z6420,(R u9 Z631 9),(R u9 Z631 9)⟩,(R u96 Z1653 96),Z2645,Z3759⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6834 u89 89) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1899,(R u113 Z2924 113),Z4480⟩,⟨⟨(R u119 Z1193 119),(R (R (R Z7437 u41 41) u89 89) u105 105),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u74 Z2180 74),(R Z3152 u117 117),Z5284⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5306,Z158,Z158⟩,⟨(R u32 Z1216 32),Z7447,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u75 Z2224 75),Z3158⟩,⟨⟨(R Z348 u67 67),Z5868,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1485,Z7758,Z1485,Z1485⟩,(R u48 Z2410 48),Z3460⟩,⟨⟨Z658,(R Z6496 u89 89),Z658,Z658⟩,(R u96 Z1658 96),(R (R Z2651 u50 50) u51 51),Z3764⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6849 u41 41) u105 105),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R Z1923 u117 117),Z2958,Z4720⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5483,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1261,(R (R Z7532 u41 41) u105 105),Z1261,Z1261⟩,(R u112 Z2269 112),Z3253⟩,⟨⟨Z391,Z6020,Z391,Z391⟩,⟨(R u96 Z1546 96),(R (R Z7801 u41 41) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2471 48),Z3515⟩,⟨⟨(R u74 Z704 74),(R (R Z6575 u41 41) u105 105),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1765,(R u49 Z2686 49),Z3827⟩,⟨⟨Z1027,(R (R Z6894 u41 41) u105 105),Z1027,Z1027⟩,(R Z1975 u118 118),Z2996,Z4903⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5704,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1360,(R (R (R Z7613 u41 41) u105 105) u118 118),Z1360,Z1360⟩,Z2335,Z3328⟩,⟨⟨(R u75 Z544 75),Z6100,(R u75 Z544 75),(R u75 Z544 75)⟩,(R u96 Z1600 96),(R u49 Z2499 49),Z3635⟩,⟨⟨(R u75 Z768 75),(R (R Z6642 u41 41) u105 105),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1843,(R u119 Z2822 119),Z3862⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R (R Z7020 u41 41) u105 105),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,Z2025,Z3049,Z5137⟩⟩,⟨⟨⟨Z300,Z5788,Z300,Z300⟩,⟨(R u32 Z1431 32),(R (R (R Z7716 u41 41) u89 89) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2363 48),Z3388⟩,⟨⟨(R u75 Z600 75),(R (R Z6324 u41 41) u105 105),(R u75 Z600 75),(R u75 Z600 75)⟩,(R u32 Z1642 32),(R u119 (R u113 Z2602 113) 119),Z3668⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6723,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1863,(R u119 Z2873 119),Z4064⟩,⟨⟨(R u85 Z1177 85),(R (R Z7155 u41 41) u105 105),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u112 Z2073 112),Z3104,Z5192⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5325,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),(R Z7456 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u75 Z2234 75),Z3166⟩,⟨⟨Z354,(R (R Z5926 u41 41) u105 105),Z354,Z354⟩,⟨(R u85 Z1506 85),Z7775,(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2430 112),Z3489⟩,⟨⟨(R Z667 u73 73),(R Z6512 u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1712,Z2669,Z3771⟩,⟨⟨Z992,Z6860,Z992,Z992⟩,Z1934,(R Z2970 u50 50),Z4773⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5583,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1312,(R (R Z7549 u41 41) u105 105),Z1312,Z1312⟩,(R u112 Z2280 112),Z3264⟩,⟨⟨Z403,Z6046,Z403,Z403⟩,⟨(R u96 Z1556 96),(R (R (R Z7818 u41 41) u105 105) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2475 112),Z3568⟩,⟨⟨Z724,Z6596,Z724,Z724⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2742,Z3831⟩,⟨⟨Z1031,(R (R Z6964 u41 41) u105 105),Z1031,Z1031⟩,Z1990,Z3009,Z4932⟩⟩,⟨⟨⟨Z281,Z5717,Z281,Z281⟩,⟨(R u75 Z1394 75),(R Z7626 u118 118),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R Z2342 u105 105),Z3337⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z6144 u41 41) u105 105),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R u96 Z1604 96),(R u113 Z2509 113),Z3642⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6647 u41 41) u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1847,(R u119 (R Z2834 u117 117) 119),Z3868⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R Z7075 u41 41) u105 105),(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,(R u48 Z2039 48),Z3054,Z5145⟩⟩,⟨⟨⟨Z320,Z5809,Z320,Z320⟩,⟨(R u96 Z1445 96),(R Z7730 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2377 112),Z3395⟩,⟨⟨(R u9 Z619 9),Z6348,(R u9 Z619 9),(R u9 Z619 9)⟩,(R u96 Z1646 96),(R u119 (R u113 Z2612 113) 119),Z3713⟩,⟨⟨Z927,(R (R Z6786 u41 41) u105 105),Z927,Z927⟩,Z1869,(R u49 Z2895 49),Z4304⟩,⟨⟨(R u85 Z1185 85),Z7401,(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2150,Z3109,Z5263⟩⟩⟩,⟨⟨⟨⟨Z186,Z5389,Z186,Z186⟩,⟨(R u96 Z1238 96),(R (R Z7471 u41 41) u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2248 48),Z3191⟩,⟨⟨Z360,Z5951,Z360,Z360⟩,⟨(R Z1515 u89 89),(R (R Z7780 u41 41) u105 105),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2434 112),Z3496⟩,⟨⟨Z679,Z6536,Z679,Z679⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2673,Z3794⟩,⟨⟨Z1015,(R (R (R Z6864 u41 41) u105 105) u118 118),Z1015,Z1015⟩,Z1955,Z2984,Z4808⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5624,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R Z1333 u10 10),(R (R (R Z7581 u41 41) u89 89) u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2287 112),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z497 74),Z6068,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1560 96),(R (R (R Z7824 u41 41) u105 105) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2479 112),Z3613⟩,⟨⟨(R Z747 u11 11),Z6608,(R Z747 u11 11),(R Z747 u11 11)⟩,(R Z1817 u67 67),Z2749,Z3849⟩,⟨⟨Z1038,(R (R Z6994 u41 41) u105 105),Z1038,Z1038⟩,Z2014,Z3031,Z5053⟩⟩,⟨⟨⟨Z288,Z5744,Z288,Z288⟩,⟨(R u75 Z1406 75),(R (R (R Z7698 u41 41) u89 89) u105 105),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R Z2346 u105 105),Z3357⟩,⟨⟨Z565,Z6164,Z565,Z565⟩,(R u96 Z1608 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3649⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6664,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1852,(R u119 (R Z2839 u117 117) 119),Z3875⟩,⟨⟨(R u85 Z1122 85),(R Z7127 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2050 48),Z3078,Z5164⟩⟩,⟨⟨⟨Z328,Z5828,Z328,Z328⟩,⟨(R u96 Z1452 96),(R (R Z7741 u41 41) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2387 112),Z3436⟩,⟨⟨(R u9 Z625 9),Z6398,(R u9 Z625 9),(R u9 Z625 9)⟩,(R u96 Z1650 96),(R u113 Z2616 113),Z3724⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z6811 u41 41) u105 105),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R (R Z1894 u5 5) u33 33),(R u49 Z2908 49),Z4436⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z7418 u118 118),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R Z2162 u10 10),Z3121,Z5267⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5459,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z7486,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2255 48),(R Z3235 u55 55)⟩,⟨⟨Z380,(R (R Z6002 u41 41) u105 105),Z380,Z380⟩,⟨(R u32 Z1532 32),Z7796,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2457 48),Z3505⟩,⟨⟨Z695,Z6560,Z695,Z695⟩,Z1752,Z2677,Z3811⟩,⟨⟨Z1019,Z6873,Z1019,Z1019⟩,Z1968,Z2992,Z4868⟩⟩,⟨⟨⟨Z263,Z5662,Z263,Z263⟩,⟨(R u74 Z1350 74),(R (R Z7605 u41 41) u105 105),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2311,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6080,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1578 32),(R (R Z7831 u41 41) u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2483 112),Z3619⟩,⟨⟨(R u75 Z762 75),(R (R Z6630 u41 41) u105 105),(R u75 Z762 75),(R u75 Z762 75)⟩,Z1821,(R Z2757 u50 50),Z3858⟩,⟨⟨(R u85 Z1070 85),Z7015,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u119 Z2019 119),Z3045,Z5071⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5752,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1420 32),(R Z7711 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2359 48),Z3378⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z6320,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,(R u32 Z1629 32),(R u113 Z2556 113),Z3660⟩,⟨⟨Z883,(R Z6684 u118 118),Z883,Z883⟩,Z1857,(R Z2864 u55 55),Z3881⟩,⟨⟨(R u85 Z1129 85),(R Z7147 u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2065 112),Z3088,Z5184⟩⟩,⟨⟨⟨Z340,Z5852,Z340,Z340⟩,⟨Z1463,(R (R (R Z7749 u41 41) u105 105) u118 118),Z1463,Z1463⟩,(R u48 Z2402 48),Z3454⟩,⟨⟨Z634,(R (R Z6422 u41 41) u105 105),Z634,Z634⟩,(R u96 Z1654 96),Z2646,Z3760⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6836 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1906,(R u113 Z2930 113),Z4512⟩,⟨⟨(R u119 Z1194 119),(R (R Z7439 u89 89) u118 118),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u74 Z2182 74),(R Z3153 u117 117),Z5287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22658 ok22658)
