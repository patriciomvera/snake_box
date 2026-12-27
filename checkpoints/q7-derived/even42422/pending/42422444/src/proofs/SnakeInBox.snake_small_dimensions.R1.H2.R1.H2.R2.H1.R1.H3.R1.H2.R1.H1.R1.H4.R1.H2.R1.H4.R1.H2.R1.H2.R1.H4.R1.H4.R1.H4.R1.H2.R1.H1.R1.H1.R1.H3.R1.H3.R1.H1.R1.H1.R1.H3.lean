import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39971 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 140204578824415) (lf 9224470992137856385036) (lf 1138821)) (node (lf 61026049810471) (lf 7822131135164449013776) (lf 1108000964973576234) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 7896026214343152943150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6376087639) (lf 891803996489564198) (lf 6376087639) (lf 6376087639))) (node (node (lf 25840603766799) (lf 3506473) (lf 9224281842053018107918) (lf 25840603766799)) (node (lf 134702322573461) (lf 7379409281792660979736) (lf 9224281872839343685702) (lf 134702322573461)) (node (lf 131406606491851) (lf 9371909859828724056118) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129453998121) (lf 17248993398) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117659959279768) (lf 3277139) (lf 115458653700116) (lf 117659959279768)) (node (lf 138001528610995) (lf 9371783744745506291740) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510330785989) (lf 9298276019115222040654) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011328954544) (lf 945847186716147720) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 105014032031887) (lf 3359103) (lf 7453286337776762372134) (lf 105014032031887)) (node (lf 2105535) (lf 9372080983420424912926) (lf 2105535) (lf 2105535)) (node (lf 9150562459341049888920) (lf 1157559254048997388) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113643749955258445145505848) (lf 1108019656671526920) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1677860873) (lf 2105585) (lf 8781343811501069385742) (lf 1677860873)) (node (lf 3288719405) (lf 8043555114444149587984) (lf 7748524321546269409330) (lf 3288719405)) (node (lf 120410416439435) (lf 9150548926545760272430) (lf 120410416439435) (lf 120410416439435)) (node (lf 14967038111) (lf 2105386) (lf 14967038111) (lf 14967038111))) (node (node (lf 927837191354310794) (lf 3326259) (lf 9224470993237368012814) (lf 927837191354310794)) (node (lf 135802102669491) (lf 9371864807339775852568) (lf 115462277578826) (lf 135802102669491)) (node (lf 7583965263) (lf 9298077849736501100602) (lf 7583965263) (lf 7583965263)) (node (lf 1117024664621449384) (lf 1098955282677071880) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1270064576834273307) (lf 3490145) (lf 891797393312661530) (lf 1270064576834273307)) (node (lf 4094009373) (lf 9372026939125384740892) (lf 4094009373) (lf 4094009373)) (node (lf 9002984002601856041108) (lf 9298276037806919712880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675407239156768852) (lf 882803388063301640) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 15369347241) (lf 878304192388087836) (lf 8560181054193896308774) (lf 15369347241)) (node (lf 1613893) (lf 7896161319033439420456) (lf 1613893) (lf 1613893)) (node (lf 67626072629275) (lf 1157555955648282638) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727731871803) (lf 6567734521552385032204) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 909811796654784651) (lf 3490065) (lf 1098956382188945422) (lf 909811796654784651)) (node (lf 16174686381) (lf 9150404794865009737744) (lf 9003056040948131495986) (lf 16174686381)) (node (lf 121509793849541) (lf 8855337974269622157364) (lf 121509793849541) (lf 121509793849541)) (node (lf 1827037) (lf 13154656324) (lf 1827037) (lf 1827037))) (node (node (lf 7674638256168252850316) (lf 3440961) (lf 909808493555695636) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 8043492070646436053020) (lf 137453047332946) (lf 3825639465)) (node (lf 14027399313) (lf 9371927876426256826426) (lf 14027399313) (lf 14027399313)) (node (lf 1957999) (lf 1125977980355592200) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 3441009) (lf 9224254827052323602458) (lf 15944730714125)) (node (lf 4228341791) (lf 9150395795362336374814) (lf 4228341791) (lf 4228341791)) (node (lf 122609976631495) (lf 84664610144264) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040563618513076) (lf 1098986069003108360) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100617059377319) (lf 954870335869190202) (lf 135251071254566) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 120410684874907) (lf 1157536164841340948) (lf 120410684874907) (lf 120410684874907)) (node (lf 138005018534075) (lf 1107962482066276364) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 95117487743109) (lf 3391773) (lf 107761669537806) (lf 95117487743109)) (node (lf 133053390684339) (lf 9371864802941729341456) (lf 9224281871739832057924) (lf 133053390684339)) (node (lf 61028197556239) (lf 9298276004821570879540) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925349) (lf 1126008767151816774) (lf 1925349) (lf 1925349))) (node (node (lf 117110136316053) (lf 3162443) (lf 107762072190996) (lf 117110136316053)) (node (lf 1531963) (lf 9371729701549977747484) (lf 1531963) (lf 1531963)) (node (lf 1089990970954113218) (lf 9371927884122838220872) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 131407411798191) (lf 84665214124040) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6936696433977169445004) (lf 3473785) (lf 134150754304026) (lf 6936696433977169445004)) (node (lf 17114325167) (lf 9150422816960100646942) (lf 17114325167) (lf 17114325167)) (node (lf 5973385289) (lf 2105352) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672215) (lf 1107996566926999560) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15637881001) (lf 5756068777307456864272) (lf 945864778902454314) (lf 15637881001)) (node (lf 44535120437257) (lf 7527172396562072010796) (lf 44535120437257) (lf 44535120437257)) (node (lf 6241820701) (lf 1157522971104264218) (lf 6241820701) (lf 6241820701)) (node (lf 139104664395965) (lf 9002902897670079692812) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 10000375941) (lf 9445881521099734106302) (lf 7231790287708884205582) (lf 10000375941)) (node (lf 131403519221927) (lf 9297870661063897497616) (lf 16375513130) (lf 131403519221927)) (node (lf 1663051) (lf 8855274920576303972398) (lf 1663051) (lf 1663051)) (node (lf 6376054863) (lf 11141390374) (lf 6376054863) (lf 6376054863))) (node (node (lf 87420906365067) (lf 3260715) (lf 9002956941965119864846) (lf 87420906365067)) (node (lf 12685058197) (lf 6641602569237720039448) (lf 9224317901636362715206) (lf 12685058197)) (node (lf 122609439662223) (lf 9298276005921082507318) (lf 122609439662223) (lf 122609439662223)) (node (lf 1621361843598065704) (lf 1126035157578367094) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10330573028833030774804) (lf 3424597) (lf 9003083046053221351444) (lf 10330573028833030774804)) (node (lf 1126004373065261234) (lf 7822338307344378200092) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 117112149942421) (lf 9298239993616737894484) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 1107976775717404680) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843104910) (lf 3473791) (lf 9224173768856100552742) (lf 8191210140627843104910)) (node (lf 2105533) (lf 9371765736944066543656) (lf 2105533) (lf 2105533)) (node (lf 51133398278171) (lf 1157509776159227918) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 78074720927756) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4899151881) (lf 3416479) (lf 7305658328797149446158) (lf 4899151881)) (node (lf 3288703017) (lf 9371720687753653223440) (lf 9076689894855773044786) (lf 3288703017)) (node (lf 8634058123378647646346) (lf 9298239972726016966702) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 778333) (lf 891810593559330866) (lf 778333) (lf 778333))) (node (node (lf 44531361898509) (lf 3473717) (lf 7231817312605183361044) (lf 44531361898509)) (node (lf 135802505322675) (lf 9372080980121890029592) (lf 9224317903835385970762) (lf 135802505322675)) (node (lf 5436448785) (lf 9371873833230728282170) (lf 5436448785) (lf 5436448785)) (node (lf 9150666052578913616040) (lf 747675606019325960) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 102814874558603) (lf 3195235) (lf 1107970178647670810) (lf 102814874558603)) (node (lf 12685107373) (lf 6420241643651337650206) (lf 12685107373) (lf 12685107373)) (node (lf 65426915254355) (lf 88520216551438) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641320661) (lf 1044932977064558600) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12148121733) (lf 878304192522305566) (lf 9076689888258703278118) (lf 12148121733)) (node (lf 178126521434181) (lf 9298140890235679752232) (lf 178126521434181) (lf 178126521434181)) (node (lf 104576584825608357357895706) (lf 1125977980355747854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140467) (lf 8781343810401557757964) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 42334217707533) (lf 3326229) (lf 7305712371992677990414) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 7822257235954015617040) (lf 137450899849266) (lf 8855234388183685070992)) (node (lf 121509793800333) (lf 9298077846437966217268) (lf 121509793800333) (lf 121509793800333)) (node (lf 1826977) (lf 909835981346619425) (lf 1826977) (lf 1826977))) (node (node (lf 29139004497941) (lf 3547567) (lf 1071938082556952596) (lf 29139004497941)) (node (lf 8120639529) (lf 9371657643955939688476) (lf 135256305746036) (lf 8120639529)) (node (lf 50033618231379) (lf 9298276008120105762874) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856700463) (lf 801722100888010760) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85835946946058649289785356) (lf 3539313) (lf 108861986488346) (lf 85835946946058649289785356)) (node (lf 8523341879) (lf 7822239229252087496734) (lf 8523341879) (lf 8523341879)) (node (lf 14430134471) (lf 10804871176) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040562678857908) (lf 945864778902454280) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12215238823) (lf 954873085252239432) (lf 891810587452260394) (lf 12215238823)) (node (lf 5839069255) (lf 8043591158634331406380) (lf 5839069255) (lf 5839069255)) (node (lf 8191345281055680184474) (lf 1157552657516003348) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501002938) (lf 8560090967907697573900) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 112711552868493) (lf 3522845) (lf 9224254820455253835790) (lf 112711552868493)) (node (lf 64325524299827) (lf 9298113855443775946768) (lf 127556503011396) (lf 64325524299827)) (node (lf 100948774286038799349235726) (lf 9371846809433940754486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925315) (lf 13557309514) (lf 1925315) (lf 1925315))) (node (node (lf 810733705035423876) (lf 3293515) (lf 7453376399873705295892) (lf 810733705035423876)) (node (lf 67624193450027) (lf 9297969746852769595420) (lf 67624193450027) (lf 67624193450027)) (node (lf 64327672045651) (lf 9298113888429124780108) (lf 64327672045651) (lf 64327672045651)) (node (lf 1080995317913600174) (lf 945840589646282760) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 8117414157133615890572) (lf 3219847) (lf 9224470999834437779482) (lf 8117414157133615890572)) (node (lf 516145) (lf 8043681222930297585694) (lf 516145) (lf 516145)) (node (lf 5973286937) (lf 141303753916424) (lf 5973286937) (lf 5973286937)) (node (lf 140204310421687) (lf 1071972167417741320) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1342130966160048171) (lf 6862891436130552741904) (lf 1098987168514752554) (lf 1342130966160048171)) (node (lf 99135164195684672269221896) (lf 9150485875051465343020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14832853205) (lf 909811795781828634) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609204125884) (lf 8560235083095773691916) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 13221666949) (lf 2105473) (lf 9002677718788222386190) (lf 13221666949)) (node (lf 131403384938639) (lf 7379454313390888255504) (lf 7453367409167124955186) (lf 131403384938639)) (node (lf 1486246157188972619) (lf 8855337970971087274030) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 6375989279) (lf 1098969579348983846) (lf 6375989279) (lf 6375989279))) (node (node (lf 96217938911371) (lf 3391789) (lf 8781695092272004923406) (lf 96217938911371)) (node (lf 1499191) (lf 9297969744653746339864) (lf 130855172161606) (lf 1499191)) (node (lf 8191291231262545068174) (lf 7896107285733515526202) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835899593) (lf 747674506507681800) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14563877013) (lf 3359067) (lf 6567788572444494970906) (lf 14563877013)) (node (lf 1126004372998078618) (lf 7896134290838605381660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134704738771093) (lf 9298239994716249522262) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315731) (lf 111055640805384) (lf 16846315731) (lf 16846315731))) (node (node (lf 270361) (lf 878304192119652376) (lf 8560172046994641551398) (lf 270361)) (node (lf 1450145) (lf 9371783751342576058408) (lf 1450145) (lf 1450145)) (node (lf 67626341195859) (lf 891801246435426318) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812360888) (lf 7305577262904345001996) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 9224119712466432475150) (lf 40134926016521)) (node (lf 7583703081) (lf 9371729694952907980816) (lf 111062620389426) (lf 7583703081)) (node (lf 42336231399437) (lf 9297978767246163886132) (lf 42336231399437) (lf 42336231399437)) (node (lf 778273) (lf 17248436274) (lf 778273) (lf 778273))) (node (node (lf 82209907356971112272592904) (lf 3506487) (lf 6567788569145960087572) (lf 82209907356971112272592904)) (node (lf 12819292327) (lf 6641539521041959993372) (lf 134153975529546) (lf 12819292327)) (node (lf 14027448525) (lf 9298113878533520130106) (lf 14027448525) (lf 14027448525)) (node (lf 7449960491) (lf 891790796242665480) (lf 7449960491) (lf 7449960491))) (node (node (lf 120409073901723) (lf 3342691) (lf 7748434236359582302234) (lf 120409073901723)) (node (lf 12685058205) (lf 8043555122140730982430) (lf 12685058205) (lf 12685058205)) (node (lf 103367511432038939215151174) (lf 88520081375240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028021) (lf 1107983372787269640) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98967590600836) (lf 927848737702264884) (lf 9076707902657212792870) (lf 98967590600836)) (node (lf 112713432342661) (lf 9372062974519473537064) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003542139083) (lf 1157516373631746068) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229403) (lf 7748380185467472363532) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 1207006484530167821) (lf 3473689) (lf 97866064740366) (lf 1207006484530167821)) (node (lf 168229171789875) (lf 9297996761853464100880) (lf 9002902928456405270596) (lf 168229171789875)) (node (lf 990906280989769868) (lf 8855364995867386429492) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1810593) (lf 1044943976006484038) (lf 1810593) (lf 1810593))) (node (node (lf 1243039678521868309) (lf 3260741) (lf 7305712375291212873748) (lf 1243039678521868309)) (node (lf 12416639129) (lf 6641602571436743295004) (lf 12416639129) (lf 12416639129)) (node (lf 185823505596499) (lf 9371864833728054919240) (lf 185823505596499) (lf 185823505596499)) (node (lf 140203907735787) (lf 945837291111350280) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86322065875085) (lf 3211639) (lf 9224263834251578359834) (lf 86322065875085)) (node (lf 12819325111) (lf 9371765731446508404766) (lf 12819325111) (lf 12819325111)) (node (lf 16577716439) (lf 107762944606216) (lf 16577716439) (lf 16577716439)) (node (lf 66528440148023) (lf 1098987168514752520) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 89464347826477860678582280) (lf 963886881576763476) (lf 891820483057057834) (lf 89464347826477860678582280)) (node (lf 963883583378350274) (lf 9371756731943835041836) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 9224371956382669815962) (lf 1098966829697499156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 9224173754562449391628) (lf 2072701) (lf 2072701)))) (node (node (node (lf 6346382602072256233604) (lf 3473695) (lf 108861181181966) (lf 6346382602072256233604)) (node (lf 11363716799950966136852) (lf 9372080975723843518480) (lf 137452107808836) (lf 11363716799950966136852)) (node (lf 131405666967755) (lf 8043708257722201391158) (lf 131405666967755) (lf 131405666967755)) (node (lf 15638241477) (lf 17248698450) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087519248516) (lf 3490125) (lf 9002902902068126203924) (lf 954862087519248516)) (node (lf 67623924949019) (lf 7527109337371195686940) (lf 67623924949019) (lf 67623924949019)) (node (lf 64327135043605) (lf 9298276018015710412876) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323012656) (lf 1098962979258581000) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 52231030431771) (lf 3342715) (lf 891803990382428198) (lf 52231030431771)) (node (lf 1056825) (lf 8043708244528061857822) (lf 1056825) (lf 1056825)) (node (lf 16711885015) (lf 1157506477490077708) (lf 16711885015) (lf 16711885015)) (node (lf 1117028513516011702) (lf 15570108424) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 11068316686594672508940) (lf 9371648630159615164432) (lf 13556596778) (lf 11068316686594672508940)) (node (lf 119310502125765) (lf 9298113870836938735660) (lf 119310502125765) (lf 119310502125765)) (node (lf 14832804045) (lf 10805788698) (lf 14832804045) (lf 14832804045)) (node (lf 69827243728959) (lf 127552744914956) (lf 69827243728959) (lf 69827243728959))))) (node (node (node (node (lf 581641) (lf 1056881) (lf 693632410759413774) (lf 581641)) (node (lf 1071961176731410574) (lf 6862963493724590800912) (lf 8781532982476628590642) (lf 1071961176731410574)) (node (lf 129207314784459) (lf 9150512897748741242926) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114587355) (lf 108862456250410) (lf 17114587355) (lf 17114587355))) (node (node (lf 783713206245908618) (lf 3162419) (lf 137448483930126) (lf 783713206245908618)) (node (lf 11437260579666835947558) (lf 8043618169236979400728) (lf 9224444002425929318470) (lf 11437260579666835947558)) (node (lf 8781650092016033906830) (lf 9371846811632964010042) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905372803241) (lf 891789696731021320) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 50029859676187) (lf 3375457) (lf 8781397861293667696666) (lf 50029859676187)) (node (lf 4094124061) (lf 8855419025868775440412) (lf 4094124061) (lf 4094124061)) (node (lf 134704470204565) (lf 9372026973210245202010) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 130849266024456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319065) (lf 1116999920173121560) (lf 9076680881059448520742) (lf 1319065)) (node (lf 1614019) (lf 9298077839840896450600) (lf 1614019) (lf 1614019)) (node (lf 67626341195803) (lf 945844441963970574) (lf 67626341195803) (lf 67626341195803)) (node (lf 2056315) (lf 81373255860236) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13624254603) (lf 3375377) (lf 945833992576647182) (lf 13624254603)) (node (lf 11879702673) (lf 8855247882485865283600) (lf 115460666966066) (lf 11879702673)) (node (lf 12249052440094493458444) (lf 9150422829054728552500) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 729169) (lf 945863679390810145) (lf 729169) (lf 729169))) (node (node (lf 97316511015053) (lf 3522875) (lf 91269397528596) (lf 97316511015053)) (node (lf 3825655861) (lf 7526983236581629083676) (lf 127557442535506) (lf 3825655861)) (node (lf 14027432137) (lf 9371909862027747311674) (lf 14027432137) (lf 14027432137)) (node (lf 16846282987) (lf 9529573384) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983952629915) (lf 3211631) (lf 7453367395972985421850) (lf 981886983952629915)) (node (lf 16980091037) (lf 6862999530218191224862) (lf 16980091037) (lf 16980091037)) (node (lf 14564384979) (lf 141296773742600) (lf 14564384979) (lf 14564384979)) (node (lf 139104664461525) (lf 945863679390810120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125356406571140) (lf 1135014320561684532) (lf 9224317884044176670758) (lf 125356406571140)) (node (lf 8412670172896167502018) (lf 9371729710346070769708) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610245066907) (lf 882786899482673172) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578857179) (lf 909804095509184524) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 95118293049483) (lf 3277083) (lf 7305793436785970806798) (lf 95118293049483)) (node (lf 133603213631667) (lf 7822320286348798918672) (lf 8560199085085080240196) (lf 133603213631667)) (node (lf 52232104534087) (lf 9298122882434240004148) (lf 52232104534087) (lf 52232104534087)) (node (lf 2105553) (lf 1157555959406379078) (lf 2105553) (lf 2105553))) (node (node (lf 99516339658901) (lf 3293511) (lf 97866467393556) (lf 99516339658901)) (node (lf 16711622837) (lf 9297933718055750565916) (lf 16711622837) (lf 16711622837)) (node (lf 133605361377491) (lf 8855392028460266979400) (lf 133605361377491) (lf 133605361377491)) (node (lf 140203907735727) (lf 1098959680723648520) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121506572230797) (lf 3375481) (lf 127553684439066) (lf 121506572230797)) (node (lf 12819292335) (lf 7822257243650597011486) (lf 12819292335) (lf 12819292335)) (node (lf 5973401685) (lf 111061479538696) (lf 5973401685) (lf 5973401685)) (node (lf 1684412239320891446) (lf 1044946171204288520) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 15637749927) (lf 1135039060579942512) (lf 13153894442) (lf 15637749927)) (node (lf 1646665) (lf 7379535393577343860780) (lf 1646665) (lf 1646665)) (node (lf 8389369947) (lf 1157562553120800788) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227422780) (lf 7453376395475658784780) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 7527046286980775231620) (lf 3227943) (lf 7748542316153569624078) (lf 7527046286980775231620)) (node (lf 103915996995733) (lf 7600761203478323494936) (lf 8560199086184591867974) (lf 103915996995733)) (node (lf 131405666967695) (lf 9371873831031705026614) (lf 131405666967695) (lf 131405666967695)) (node (lf 1876165) (lf 17248927854) (lf 1876165) (lf 1876165))) (node (node (lf 14429905055) (lf 3539279) (lf 8560199058696801173524) (lf 14429905055)) (node (lf 103916399648923) (lf 8043618171436002656284) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974726248130400518164) (lf 9298113889528636407886) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 801731996492808200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613844549646) (lf 3441021) (lf 1107976775717437478) (lf 10551960982613844549646)) (node (lf 1564861) (lf 9150566932148176764958) (lf 1564861) (lf 1564861)) (node (lf 14564368537) (lf 882782501436162060) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393833) (lf 16375513096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103365905588364) (lf 6715326490739862650896) (lf 1044950569250865194) (lf 103365905588364)) (node (lf 128107132035269) (lf 9372026947921477763116) (lf 128107132035269) (lf 128107132035269)) (node (lf 14832738461) (lf 1157562553523453978) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186097745982) (lf 134149814779916) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 1597573) (lf 140204578824383) (lf 5682263785514463297550) (lf 1597573)) (node (lf 61026049810447) (lf 8043492064049366286352) (lf 1126015363751493674) (lf 61026049810447)) (node (lf 1044953874296258756) (lf 9150404811357684154414) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 6376087631) (lf 909818394999078950) (lf 6376087631) (lf 6376087631))) (node (node (lf 43432789811215) (lf 3162411) (lf 8560235084195285319694) (lf 43432789811215)) (node (lf 12416622741) (lf 7822131139562495524888) (lf 8560235114981610897478) (lf 12416622741)) (node (lf 122609439694991) (lf 9150666024534118629430) (lf 122609439694991) (lf 122609439694991)) (node (lf 66527500509225) (lf 16778215457) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14362787998) (lf 3293523) (lf 8781695095570539806740) (lf 14362787998)) (node (lf 138001528610971) (lf 7527172387765978988572) (lf 138001528610971) (lf 138001528610971)) (node (lf 134705007206611) (lf 9372062995410194464846) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577896691) (lf 1044926379994693640) (lf 16577896691) (lf 16577896691))) (node (node (lf 122606218076303) (lf 3383707) (lf 97867675353126) (lf 122606218076303)) (node (lf 1548473) (lf 6641602578033813061672) (lf 1548473) (lf 1548473)) (node (lf 1794139) (lf 725160913396727822) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 1126034055449444360) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 9002704740385986658318) (lf 2751602697)) (node (lf 3288719401) (lf 8855211853688846254096) (lf 8560181060790966075442) (lf 3288719401)) (node (lf 8634058124478226456770) (lf 9371909855430677545006) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17114587343) (lf 135248588226602) (lf 17114587343) (lf 17114587343))) (node (node (lf 1187857) (lf 3375413) (lf 9224480000436622770190) (lf 1187857)) (node (lf 12416639143) (lf 7896134288639582126104) (lf 8781596046065551425610) (lf 12416639143)) (node (lf 5436465169) (lf 8043708259921224646714) (lf 5436465169) (lf 5436465169)) (node (lf 1080992018976014504) (lf 1125976880843948040) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1270064576834289691) (lf 3514795) (lf 1044919782924959770) (lf 1270064576834289691)) (node (lf 8389107757) (lf 9372080982320913285148) (lf 8389107757) (lf 8389107757)) (node (lf 9003002017000365523092) (lf 9372063014101892137072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675405039931916340) (lf 891810587452260360) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12148088965) (lf 900827138327379996) (lf 108862791794726) (lf 12148088965)) (node (lf 46734412161093) (lf 8855392010868080934952) (lf 46734412161093) (lf 46734412161093)) (node (lf 104576584825608357357961290) (lf 1098966829294845966) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243499579) (lf 7231817308207136849932) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1155085) (lf 3522833) (lf 1107963581577904142) (lf 1155085)) (node (lf 11879653521) (lf 9371765723749927010320) (lf 130853829984306) (lf 11879653521)) (node (lf 112713566560397) (lf 9298059832039456702516) (lf 112713566560397) (lf 112713566560397)) (node (lf 1827033) (lf 17248583748) (lf 1827033) (lf 1827033))) (node (node (lf 936845490254913678) (lf 3473729) (lf 945837291111530516) (lf 936845490254913678)) (node (lf 3825639449) (lf 8855148809891132719132) (lf 9224471030620763357266) (lf 3825639449)) (node (lf 16174948497) (lf 9150666026733141884986) (lf 16174948497) (lf 16174948497)) (node (lf 69826572574827) (lf 693635708220506120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 33537051025429) (lf 3457393) (lf 7453376403172240179226) (lf 33537051025429)) (node (lf 8523341883) (lf 9297969747952281223198) (lf 8523341883) (lf 8523341883)) (node (lf 135804653068499) (lf 84671052595208) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298276040563618382004) (lf 1107993268392067080) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 100067236446375) (lf 981891933633462330) (lf 137450094542886) (lf 100067236446375)) (node (lf 1630279) (lf 7600869300864496861228) (lf 1630279) (lf 1630279)) (node (lf 138003407855771) (lf 945837291111456788) (lf 138003407855771) (lf 138003407855771)) (node (lf 138004481663163) (lf 1125976880844193804) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 112709673787525) (lf 3440925) (lf 8781532962685419290638) (lf 112709673787525)) (node (lf 133053390700723) (lf 7896134284241535614992) (lf 8560235113882099269700) (lf 133053390700723)) (node (lf 52232104501263) (lf 9372080995515052818484) (lf 52232104501263) (lf 52232104501263)) (node (lf 1990885) (lf 945866983227408458) (lf 1990885) (lf 1990885))) (node (node (lf 99516339626117) (lf 3195211) (lf 9002893894868871446548) (lf 99516339626117)) (node (lf 33539064422427) (lf 6862999529118679597084) (lf 33539064422427) (lf 33539064422427)) (node (lf 1744981) (lf 9372026963314640552008) (lf 1744981) (lf 1744981)) (node (lf 140203773255855) (lf 801725399422943240) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8117288054694580748428) (lf 3506553) (lf 137449289236506) (lf 8117288054694580748428)) (node (lf 17114325151) (lf 9297996769550045495326) (lf 17114325151) (lf 17114325151)) (node (lf 8120901717) (lf 134151224066056) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672183) (lf 1126010965704917000) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1044936280432255142) (lf 7379382255796850196496) (lf 1044943972181000234) (lf 1044936280432255142)) (node (lf 57730333745221) (lf 7896107278036934131756) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389369933) (lf 891801247240732698) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606975708) (lf 9076689873965052117004) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1155205) (lf 9445881521099733975230) (lf 7748299121773691174926) (lf 1155205)) (node (lf 131403519221903) (lf 9371657637358869921808) (lf 16509747242) (lf 131403519221903)) (node (lf 50033081294923) (lf 9297996778346138517550) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523604055) (lf 17248337958) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938927759) (lf 3309867) (lf 9076743918260092289038) (lf 96217938927759)) (node (lf 16443220149) (lf 7822194189957278826520) (lf 127556637229126) (lf 16443220149)) (node (lf 131405532684431) (lf 9372062982216054931510) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905372803301) (lf 639588113840177160) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10330573028833030774792) (lf 3490133) (lf 9076870022348193775636) (lf 10330573028833030774792)) (node (lf 9224227824150620029082) (lf 8043699236229295472668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134704470319253) (lf 9372026969911710318676) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846348531) (lf 97859890659336) (lf 16846348531) (lf 16846348531))) (node (node (lf 1318945) (lf 3506559) (lf 7305793449980110340134) (lf 1318945)) (node (lf 1515697) (lf 8043618178033072422952) (lf 1515697) (lf 1515697)) (node (lf 51133398212635) (lf 1157516373229092878) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 8781289767206029213708) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4899282953) (lf 3449251) (lf 7453232281387094294542) (lf 4899282953)) (node (lf 3288702993) (lf 6715398548333900709904) (lf 9224263847445717893170) (lf 3288702993)) (node (lf 8634058124478159274122) (lf 9372026949020989390894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 778329) (lf 909824992068845618) (lf 778329) (lf 778329))) (node (node (lf 26939175854089) (lf 3506485) (lf 7305604288900155785236) (lf 26939175854089)) (node (lf 12282388647) (lf 6198817663272125448220) (lf 127556905664586) (lf 12282388647)) (node (lf 7583965257) (lf 8043735281518988918842) (lf 7583965257) (lf 7583965257)) (node (lf 1925227) (lf 78068144259080) (lf 1925227) (lf 1925227))) (node (node (lf 120407060603019) (lf 3228003) (lf 1125984577425588250) (lf 120407060603019)) (node (lf 12685107357) (lf 6641602572536254922782) (lf 12685107357) (lf 12685107357)) (node (lf 65427317907539) (lf 88520619204628) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104664576213) (lf 11945787400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15369412781) (lf 981891931754414110) (lf 9224263840848648126502) (lf 15369412781)) (node (lf 178126521466949) (lf 9371927866530652176424) (lf 178126521466949) (lf 178126521466949)) (node (lf 121510733439179) (lf 1125988427059118094) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140459) (lf 9002704739286475030540) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 42334217805837) (lf 3375385) (lf 7453286324582622838798) (lf 42334217805837)) (node (lf 1466419) (lf 8043618164838932889616) (lf 7453376426261984362564) (lf 1466419)) (node (lf 990906280989769924) (lf 9371864822732938641460) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1810649) (lf 909835987185123398) (lf 1810649) (lf 1810649))) (node (node (lf 46731190542357) (lf 3178821) (lf 1098959680723828756) (lf 46731190542357)) (node (lf 8120639513) (lf 6862945485923151052828) (lf 137455329034356) (lf 8120639513)) (node (lf 1522266157846528083) (lf 9372062984415078187066) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826438094895) (lf 882786895388639240) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 85837127663781805736280084) (lf 3178869) (lf 8781541976481743814682) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 8043600158137004769310) (lf 4228243487) (lf 4228243487)) (node (lf 16577650899) (lf 97859890585608) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 1044943972181000200) (lf 2023543) (lf 2023543))) (node (node (lf 1384489) (lf 1117002671837872200) (lf 909824986230177834) (lf 1384489)) (node (lf 5839118407) (lf 8855247897879028072492) (lf 5839118407) (lf 5839118407)) (node (lf 9224371956933029675162) (lf 10805739540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034554964132026) (lf 97865930522636) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 112710479093893) (lf 3359007) (lf 7453376396575170412558) (lf 112710479093893)) (node (lf 64324987412501) (lf 9150666003643397701648) (lf 130855037943876) (lf 64324987412501)) (node (lf 100949364644900102929465358) (lf 9150503894947532996662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990851) (lf 17248632906) (lf 1990851) (lf 1990851))) (node (node (lf 954848893111279748) (lf 3342667) (lf 7748524305053594992660) (lf 954848893111279748)) (node (lf 67624193450011) (lf 6863008536317934354460) (lf 67624193450011) (lf 67624193450011)) (node (lf 64327135158341) (lf 9371900864724097204300) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788145326) (lf 1044919782924828680) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1302559) (lf 3244411) (lf 9224480007033692536858) (lf 1302559)) (node (lf 1056831) (lf 9150485867354883948574) (lf 1056831) (lf 1056831)) (node (lf 8120901657) (lf 137449758998536) (lf 8120901657) (lf 8120901657)) (node (lf 140204310192311) (lf 1098993765584617480) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1342130966965354539) (lf 7379400270195359711248) (lf 1126008766681628714) (lf 1342130966965354539)) (node (lf 99135754527527676485877768) (lf 9371864818334892130348) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14832853197) (lf 1157536165243994138) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 115458116829196) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1613957) (lf 1056895) (lf 9076464695083194810382) (lf 1613957)) (node (lf 855780697969049742) (lf 7822176171160722800656) (lf 7748515314347014651954) (lf 855780697969049742)) (node (lf 120410416455883) (lf 9150485876150976970798) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523603999) (lf 1157559255793827878) (lf 8523603999) (lf 8523603999))) (node (node (lf 113810124955787) (lf 3457325) (lf 9224416950041839468558) (lf 113810124955787)) (node (lf 31339772796967) (lf 7379517368183718068248) (lf 134153707094086) (lf 31339772796967)) (node (lf 8781587041621250719886) (lf 8043681238323460374586) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136904835899561) (lf 76968632614920) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 972878685320454292) (lf 3391835) (lf 7231871359099246788634) (lf 972878685320454292)) (node (lf 1548349) (lf 8043708243428550230044) (lf 1548349) (lf 1548349)) (node (lf 134705007206597) (lf 9372026971011221946454) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315699) (lf 115454224187400) (lf 16846315699) (lf 16846315699))) (node (node (lf 270353) (lf 900827138058944536) (lf 107763280150566) (lf 270353)) (node (lf 2105521) (lf 7600959370658021179432) (lf 2105521) (lf 2105521)) (node (lf 52232909905947) (lf 1157533965415399438) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302812229816) (lf 7453151215494289850380) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 882783596853936142) (lf 40134926082057)) (node (lf 7583703057) (lf 6715425569931664982032) (lf 9002920932959310135346) (lf 7583703057)) (node (lf 44535388872717) (lf 9371765743541136310324) (lf 44535388872717) (lf 44535388872717)) (node (lf 761945) (lf 1157562555134066738) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072140) (lf 3522871) (lf 7231871355800711905300) (lf 82209907429036952849072140)) (node (lf 135802505322663) (lf 6715326497336932417564) (lf 135253487173706) (lf 135802505322663)) (node (lf 14027448521) (lf 9371900854828492554298) (lf 14027448521) (lf 14027448521)) (node (lf 8255266891) (lf 909805195020582920) (lf 8255266891) (lf 8255266891))) (node (node (lf 120409073868939) (lf 3178857) (lf 8560090975604278968346) (lf 120409073868939)) (node (lf 16980091061) (lf 6862972508620426952734) (lf 16980091061) (lf 16980091061)) (node (lf 12618104422856315822162) (lf 76974471086088) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641205973) (lf 1125997771565187080) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125356406571176) (lf 954870335466537012) (lf 9224281855247157641254) (lf 125356406571176)) (node (lf 117111478853765) (lf 9372080988917983051816) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003542139035) (lf 801729254290505748) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067163867) (lf 91268860657676) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 86321394720907) (lf 3490073) (lf 8781451897892126474254) (lf 86321394720907)) (node (lf 168229171806259) (lf 9371783738148436525072) (lf 9076689904751377694788) (lf 168229171806259)) (node (lf 990904631520952460) (lf 9150512901047276126260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1777873) (lf 1157552660871446598) (lf 1777873) (lf 1777873))) (node (node (lf 1243039680132481045) (lf 3293509) (lf 7453286327881157722132) (lf 1243039680132481045)) (node (lf 16711622839) (lf 6862963500321660567580) (lf 16711622839) (lf 16711622839)) (node (lf 120410953392339) (lf 8855365006862502707272) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192090831) (lf 1044916484389896200) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 103914386186389) (lf 3252619) (lf 111061009776666) (lf 103914386186389)) (node (lf 12819325103) (lf 7379535385880762466334) (lf 12819325103) (lf 12819325103)) (node (lf 16577650887) (lf 141300398063624) (lf 16577650887) (lf 16577650887)) (node (lf 69826975031351) (lf 1107994367903711240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10920940896786848227336) (lf 1080980471888609364) (lf 909834881834975274) (lf 10920940896786848227336)) (node (lf 113263121064130) (lf 7600878308063751618604) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810525) (lf 1157559254585868308) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 7305793435686459179020) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 7526974222789667537028) (lf 3490079) (lf 9002902898769591320590) (lf 7526974222789667537028)) (node (lf 12416622771) (lf 5829873772398985314328) (lf 9224444001326417690692) (lf 12416622771)) (node (lf 114912858300559) (lf 8855364996966898057270) (lf 114912858300559) (lf 114912858300559)) (node (lf 1908965) (lf 1098993765584617505) (lf 1908965) (lf 1908965))) (node (node (lf 12282224793) (lf 3539277) (lf 9076689878363098628116) (lf 12282224793)) (node (lf 67623924883483) (lf 7600896313666168111132) (lf 67623924883483) (lf 67623924883483)) (node (lf 102762974726248130400632900) (lf 9372062994310682837068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991730552880) (lf 1107970178647539720) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10551960966121102983182) (lf 3375485) (lf 945847186716180518) (lf 10551960966121102983182)) (node (lf 401441) (lf 8043735266125826129950) (lf 401441) (lf 401441)) (node (lf 14564384921) (lf 747686058225090572) (lf 14564384921) (lf 14564384921)) (node (lf 1144050661371592886) (lf 1071984262045827080) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1351112876781576204) (lf 6198817656675055681552) (lf 1098989367538040874) (lf 1351112876781576204)) (node (lf 128106595147973) (lf 8855419034664868462636) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980353237) (lf 17248239642) (lf 16980353237) (lf 16980353237)) (node (lf 69826975227999) (lf 8781695091172493295628) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 319503) (lf 2105599) (lf 7231817309306648477710) (lf 319503)) (node (lf 8781505959783715618958) (lf 7379472327789397770256) (lf 9076680887656518287410) (lf 8781505959783715618958)) (node (lf 120410282221707) (lf 9298086850338686091310) (lf 120410282221707) (lf 120410282221707)) (node (lf 14967070879) (lf 127554154201130) (lf 14967070879) (lf 14967070879))) (node (node (lf 927828394321764490) (lf 3227955) (lf 9003083042754686468110) (lf 927828394321764490)) (node (lf 11437512784544570728486) (lf 8855274908481676066840) (lf 9076897071433748742214) (lf 11437512784544570728486)) (node (lf 1712209) (lf 8043699252721969889338) (lf 1712209) (lf 1712209)) (node (lf 132506789159081) (lf 909804095508938760) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 50031738724379) (lf 3408225) (lf 9076545766473557393434) (lf 50031738724379)) (node (lf 8389107771) (lf 9150566931048665137180) (lf 8389107771) (lf 8389107771)) (node (lf 9003002018649834406084) (lf 9298276025712291807322) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867061) (lf 134148203560968) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1319057) (lf 878288799225069596) (lf 9224254833649393369126) (lf 1319057)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 67626072694859) (lf 1157552657113350158) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979499) (lf 9002677717688710758412) (lf 69827377979499) (lf 69827377979499)))) (node (node (node (lf 10403045515) (lf 3408145) (lf 1044913185855193102) (lf 10403045515)) (node (lf 16174686383) (lf 9150395787665754980368) (lf 9002956961756329164850) (lf 16174686383)) (node (lf 12249052440094493409292) (lf 9297996781644673400884) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1056857) (lf 1044942876494856260) (lf 1056857) (lf 1056857))) (node (node (lf 114908697059469) (lf 3350935) (lf 9002758786880050085908) (lf 114908697059469)) (node (lf 3825655849) (lf 7600770212876601507868) (lf 130855977467986) (lf 3825655849)) (node (lf 16174948557) (lf 8855419042361449857082) (lf 16174948557) (lf 16174948557)) (node (lf 16040943819) (lf 1071934784021839880) (lf 16040943819) (lf 16040943819))) (node (node (lf 981886983818403978) (lf 3244399) (lf 7748515301152875118618) (lf 981886983818403978)) (node (lf 9298010295745849426076) (lf 7527082316872943042590) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804250415303) (lf 88520618311688) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 1044942872669356040) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368103) (lf 954870335600754742) (lf 127554489745446) (lf 1368103)) (node (lf 7822338331541218279556) (lf 6715425585324827770924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 138003676356811) (lf 891801246838079508) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578791643) (lf 945832893065019404) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 112710479093899) (lf 3293467) (lf 7453367389375915655182) (lf 112710479093899)) (node (lf 102266796671155) (lf 7896107262643771342864) (lf 111063828348996) (lf 102266796671155)) (node (lf 61028197556295) (lf 9150666023434607001652) (lf 61028197556295) (lf 61028197556295)) (node (lf 1712289) (lf 1098987171535028294) (lf 1712289) (lf 1712289))) (node (node (lf 117108525703317) (lf 3424585) (lf 9002812830075578630164) (lf 117108525703317)) (node (lf 12416524441) (lf 9371720694350722990108) (lf 12416524441) (lf 12416524441)) (node (lf 981902380739748034) (lf 9150539933640156676168) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507191861423) (lf 1107966880112607240) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 103914386137229) (lf 3408249) (lf 8781695098869074690074) (lf 103914386137229)) (node (lf 12819292319) (lf 7896044219945569435678) (lf 12819292319) (lf 12819292319)) (node (lf 5973401673) (lf 127554154201096) (lf 5973401673) (lf 5973401673)) (node (lf 1684415537855774774) (lf 13556596744) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 128104984289447) (lf 1144046259834699888) (lf 1098986069003108394) (lf 128104984289447)) (node (lf 57729259987013) (lf 8043618180232095678508) (lf 57729259987013) (lf 57729259987013)) (node (lf 6241869853) (lf 747686059164614682) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025498824769596) (lf 7748524300655548481548) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 7527046286980976582788) (lf 3260711) (lf 111060204470286) (lf 7527046286980976582788)) (node (lf 134702859460787) (lf 8043483061248158040088) (lf 111063962566726) (lf 134702859460787)) (node (lf 122609439695047) (lf 9150539923744552026166) (lf 122609439695047) (lf 122609439695047)) (node (lf 1908841) (lf 16375513121) (lf 1908841) (lf 1908841))) (node (node (lf 12215107736) (lf 3162451) (lf 111060607123476) (lf 12215107736)) (node (lf 138001394393267) (lf 8855274910680699322396) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311307530437) (lf 9150666037728258162766) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506789224625) (lf 882796790993436680) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671579279) (lf 3473789) (lf 1125991174495354918) (lf 10671579279)) (node (lf 1564857) (lf 9298140884738121613342) (lf 1564857) (lf 1564857)) (node (lf 16711885001) (lf 1157552656979132428) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077785) (lf 16509747208) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1433647) (lf 6862900443329807499280) (lf 14093533226) (lf 1433647)) (node (lf 128107668906181) (lf 9298276000423524368428) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980353181) (lf 91270269976614) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711701987074490430) (lf 137448349712396) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))) (node (node (node (node (node (lf 1597579) (lf 140204310388959) (lf 666610812995141646) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 8855148803294062952464) (lf 15570108458) (lf 91277957943850287122137102)) (node (lf 1044953874766045382) (lf 7600896323561772761134) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8523604059) (lf 945847192018108454) (lf 8523604059) (lf 8523604059))) (node (node (lf 43433863553039) (lf 3195179) (lf 115458251046926) (lf 43433863553039)) (node (lf 16443187381) (lf 8043492068447412797464) (lf 115462009143366) (lf 16443187381)) (node (lf 131405532717199) (lf 9298239977124063477814) (lf 131405532717199) (lf 131405532717199)) (node (lf 1621361844068098120) (lf 16778535034) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1253401) (lf 3342675) (lf 9224416953340374351892) (lf 1253401)) (node (lf 138001260109979) (lf 7600959364060951412764) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510330785941) (lf 9372081009808703979598) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846332147) (lf 11140382728) (lf 16846332147) (lf 16846332147))) (node (node (lf 12819095695) (lf 3408255) (lf 8781451911086266007590) (lf 12819095695)) (node (lf 1548465) (lf 8855211866882985787432) (lf 1548465) (lf 1548465)) (node (lf 51133398278219) (lf 1157506477624295438) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 639588115719241740) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4899086345) (lf 3252619) (lf 6567788565847425204238) (lf 4899086345)) (node (lf 3288719377) (lf 9150359758868735950864) (lf 108863597101106) (lf 3288719377)) (node (lf 8043708269824413548682) (lf 9298140893534214635566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 14966972575) (lf 141304022384682) (lf 14966972575) (lf 14966972575))) (node (node (lf 9346855575561) (lf 3391797) (lf 6125012668180596998164) (lf 9346855575561)) (node (lf 105015642841255) (lf 7896161310237346398232) (lf 9002956974950468698186) (lf 105015642841255)) (node (lf 5436448841) (lf 8855364999165921312826) (lf 5436448841) (lf 5436448841)) (node (lf 1117020815994978472) (lf 666610811518697480) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 87421711769739) (lf 3539297) (lf 10335109146) (lf 87421711769739)) (node (lf 8389107741) (lf 6862945487022662680606) (lf 8389107741) (lf 8389107741)) (node (lf 9003002018649834291348) (lf 9372081028500401651824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1675407238955171892) (lf 909824986230177800) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 15369412777) (lf 954870333855924252) (lf 8781541983078813581350) (lf 15369412777)) (node (lf 1459212463857270853) (lf 9150539916047970631720) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 104575551798932480008470554) (lf 1157559254183215118) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13946297033705294348346) (lf 7305604284502109274124) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 24740957921293) (lf 3277077) (lf 1125977980355821582) (lf 24740957921293)) (node (lf 16174686377) (lf 7379535378184181071888) (lf 134152364916786) (lf 16174686377)) (node (lf 121509793849485) (lf 7822338320538517733428) (lf 121509793849485) (lf 121509793849485)) (node (lf 1827025) (lf 1098986069003108385) (lf 1827025) (lf 1827025))) (node (node (lf 936845490254913676) (lf 3506497) (lf 1044916484390076436) (lf 936845490254913676)) (node (lf 8120639541) (lf 9150296715071022415900) (lf 134156391448686) (lf 8120639541)) (node (lf 8855378520966094717072) (lf 9298239979323086733370) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826572574799) (lf 747678904554258440) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 51129237069845) (lf 3482023) (lf 7748524308352129875994) (lf 51129237069845)) (node (lf 4228309039) (lf 6863008537417445982238) (lf 4228309039) (lf 4228309039)) (node (lf 14967038163) (lf 91270269943816) (lf 14967038163) (lf 14967038163)) (node (lf 9150688575524852891828) (lf 1126007667169984520) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11678318759) (lf 1080971125435793466) (lf 9224443984833743274022) (lf 11678318759)) (node (lf 47834058006599) (lf 7822230229749414133804) (lf 47834058006599) (lf 47834058006599)) (node (lf 138003407790235) (lf 1157540562887917588) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034555501134042) (lf 7305712370893166362636) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 95118293082253) (lf 3473693) (lf 9002893891570336563214) (lf 95118293082253)) (node (lf 1482805) (lf 7896161305839299887120) (lf 115461874925636) (lf 1482805)) (node (lf 61028197523471) (lf 8043618185729653817398) (lf 61028197523471) (lf 61028197523471)) (node (lf 1876163) (lf 1044946175029739594) (lf 1876163) (lf 1876163))) (node (node (lf 117108525670533) (lf 3244363) (lf 9076680871163843870740) (lf 117108525670533)) (node (lf 67624059232299) (lf 7822230220953321111580) (lf 67624059232299) (lf 67624059232299)) (node (lf 48933972369477) (lf 9372081006510169096264) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144046262788374734) (lf 882790193923571720) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 8117414157133615939732) (lf 3539321) (lf 9003083049351756234778) (lf 8117414157133615939732)) (node (lf 516157) (lf 9371783745845017919518) (lf 516157) (lf 516157)) (node (lf 5973385241) (lf 141303619682312) (lf 5973385241) (lf 5973385241)) (node (lf 136905775308983) (lf 1044950569250865160) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32438747504683) (lf 5829873768000938803216) (lf 13288128554) (lf 32438747504683)) (node (lf 48933166948361) (lf 8043681230626878980140) (lf 48933166948361) (lf 48933166948361)) (node (lf 6241755165) (lf 891797397272313882) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606975676) (lf 9224263826554996965388) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 13221601413) (lf 9445881521099197104318) (lf 8559955861018387841038) (lf 13221601413)) (node (lf 105015105872015) (lf 6346436645261274316816) (lf 16778215466) (lf 105015105872015)) (node (lf 1486246156383649867) (lf 9371783754641110941742) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 6376054815) (lf 1071947981584711718) (lf 6376054815) (lf 6376054815))) (node (node (lf 113810124972175) (lf 3326251) (lf 9224317870850037137422) (lf 113810124972175)) (node (lf 16443154581) (lf 7379481339386699038744) (lf 9003056051943247773766) (lf 16443154581)) (node (lf 131406606491791) (lf 9372080996614564446262) (lf 131406606491791) (lf 131406606491791)) (node (lf 132506789388489) (lf 666609712007053320) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84628054252200188107194376) (lf 3359063) (lf 9224443974938138624020) (lf 84628054252200188107194376)) (node (lf 1126004373065261210) (lf 9298077833243826683932) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134704738771141) (lf 9372062998708729348180) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 107756703268872) (lf 16577880275) (lf 16577880275))) (node (node (lf 270367) (lf 3539327) (lf 7453367402570055188518) (lf 270367)) (node (lf 1515681) (lf 8855274917277769089064) (lf 1515681) (lf 1515681)) (node (lf 67626206978075) (lf 88520215838734) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905641238745) (lf 9002650696090946486284) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 7748380186566983991310) (lf 22541666230281)) (node (lf 7583703085) (lf 7379481334988652527632) (lf 7748542335944778924082) (lf 7583703085)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 778321) (lf 1044932980890206258) (lf 778321) (lf 778321))) (node (node (lf 44531361898505) (lf 3359031) (lf 84672327663636) (lf 44531361898505)) (node (lf 135801968418983) (lf 6346391615862070296604) (lf 9224416983027188301898) (lf 135801968418983)) (node (lf 5436416017) (lf 8855392020763685584954) (lf 5436416017) (lf 5436416017)) (node (lf 8255299691) (lf 801718802353078280) (lf 8255299691) (lf 8255299691))) (node (node (lf 102815008776331) (lf 3260771) (lf 7231925402294775332890) (lf 102815008776331)) (node (lf 16980091067) (lf 6862963501421172195358) (lf 16980091067) (lf 16980091067)) (node (lf 65426781003847) (lf 2105377) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576181) (lf 1071954575231434760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15369347205) (lf 878300894926897196) (lf 111061815083046) (lf 15369347205)) (node (lf 117111747322053) (lf 9150666016837537234984) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003542139091) (lf 693635715132768276) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140443) (lf 9224065668171392303116) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 1207006483456327693) (lf 3408153) (lf 7748434229762512535566) (lf 1207006483456327693)) (node (lf 32439284441139) (lf 8855274904083629555728) (lf 7748524331441874059332) (lf 32439284441139)) (node (lf 8117504253868195217548) (lf 7822347327737772490804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1810641) (lf 909835985037639750) (lf 1810641) (lf 1810641))) (node (node (lf 46732801155093) (lf 3195205) (lf 1107966880112787476) (lf 46732801155093)) (node (lf 12416639157) (lf 7822176177757792567324) (lf 12416639157) (lf 12416639157)) (node (lf 185823237144659) (lf 9372080998813587701818) (lf 185823237144659) (lf 185823237144659)) (node (lf 13503584177088541573166) (lf 891794094777597960) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 85837127663781805736280076) (lf 3277173) (lf 9002902905366661087258) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 9150404802561591132190) (lf 8523341871) (lf 8523341871)) (node (lf 135804653068487) (lf 97867339808776) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511255) (lf 13288128520) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57727112241161) (lf 1144026468625399884) (lf 11945787434) (lf 57727112241161)) (node (lf 1468220762757857351) (lf 9150395803058917769260) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9224371956933029609626) (lf 17248190484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 8781451896792614846476) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 112711552835717) (lf 3408159) (lf 7748524301755060109326) (lf 112711552835717)) (node (lf 11363464596172608782356) (lf 9372026932528314974224) (lf 134153572876356) (lf 11363464596172608782356)) (node (lf 100949364644900102929432590) (lf 9298077847537477845046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 133056612303042) (lf 1157552661676752978) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 954862087519273109) (lf 3391821) (lf 8560181044298291658772) (lf 954862087519273109)) (node (lf 32439015923739) (lf 9371765730346996776988) (lf 32439015923739) (lf 32439015923739)) (node (lf 46734814781461) (lf 9298239989218691383372) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696787118) (lf 10334978056) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 34636696870927) (lf 3277179) (lf 801731996492840998) (lf 34636696870927)) (node (lf 499761) (lf 8043699237328807100446) (lf 499761) (lf 499761)) (node (lf 14564384981) (lf 725157614727577612) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371822294) (lf 1108000964973576200) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1342130966965370923) (lf 7822122127965194256400) (lf 945866977925742634) (lf 1342130966965370923)) (node (lf 99135754527527676485861384) (lf 8043708252224643252268) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16980353243) (lf 1157540563290570778) (lf 16980353243) (lf 16980353243)) (node (lf 69827243729007) (lf 9002956940865608237068) (lf 69827243729007) (lf 69827243729007))))) (node (node (node (node (lf 122889) (lf 1056893) (lf 9224038647673139658766) (lf 122889)) (node (lf 1071961176731410598) (lf 9150341744470226436112) (lf 8560172053591711318066) (lf 1071961176731410598)) (node (lf 129206509478091) (lf 9371846805035894243374) (lf 129206509478091) (lf 129206509478091)) (node (lf 14967070935) (lf 1125991177113255974) (lf 14967070935) (lf 14967070935))) (node (node (lf 113811198697611) (lf 3506477) (lf 130851414065166) (lf 113811198697611)) (node (lf 34638307680295) (lf 9371765728147973521432) (lf 135253218738246) (lf 34638307680295)) (node (lf 8781650092566125297806) (lf 8855337977568157040698) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 128108474212521) (lf 801717702841434120) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269787) (lf 3490139) (lf 7305658335394219212826) (lf 1269787)) (node (lf 4094124085) (lf 8043735265026314502172) (lf 4094124085) (lf 4094124085)) (node (lf 121510330671253) (lf 9372081014206750490710) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 127550328487944) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319071) (lf 918841536568459288) (lf 8781532975879558823974) (lf 1319071)) (node (lf 2105505) (lf 7822320299542938452008) (lf 2105505) (lf 2105505)) (node (lf 67626341195851) (lf 909815644944941070) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854497302006923448) (lf 7748299120674179547148) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 9597722763) (lf 3178765) (lf 891790796242894862) (lf 9597722763)) (node (lf 11879702701) (lf 7379508356586416799760) (lf 9224281861844227407922) (lf 11879702701)) (node (lf 12249052440094493458500) (lf 8043618184630142189620) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 761937) (lf 891820489163980868) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072136) (lf 3359035) (lf 7305658332095684329492) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 6862900449926877265948) (lf 137452510462026) (lf 16577388711)) (node (lf 16174948559) (lf 8043744288718243676218) (lf 16174948559) (lf 16174948559)) (node (lf 8255266859) (lf 945833992576417800) (lf 8255266859) (lf 8255266859))) (node (node (lf 837756402579759242) (lf 3211625) (lf 97866870046746) (lf 837756402579759242)) (node (lf 12684992669) (lf 7379481342685233922078) (lf 12684992669) (lf 12684992669)) (node (lf 12618104422856315822150) (lf 141296639508488) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905641205941) (lf 891820483057057800) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125355869667460) (lf 1080971125033140276) (lf 115459861659686) (lf 125355869667460)) (node (lf 117111747289221) (lf 6641611587432091074604) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245066955) (lf 882786895388745748) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067163835) (lf 801717702841679884) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 95117487743115) (lf 3522841) (lf 9002812826777043746830) (lf 95117487743115)) (node (lf 102816619602099) (lf 7527172381168909221904) (lf 9224263857341322543172) (lf 102816619602099)) (node (lf 990906280989720716) (lf 9298086853637220974644) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105561) (lf 13288874054) (lf 2105561) (lf 2105561))) (node (node (lf 1243039680132513813) (lf 3342661) (lf 7748434233061047418900) (lf 1243039680132513813)) (node (lf 12416622761) (lf 7379472334386467536924) (lf 12416622761) (lf 12416622761)) (node (lf 133605092925651) (lf 9150512912042392404040) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192090799) (lf 9932275720) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 121506572230805) (lf 3277175) (lf 115459056353306) (lf 121506572230805)) (node (lf 12819325087) (lf 7527109338470707314718) (lf 12819325087) (lf 12819325087)) (node (lf 9076798002144061571270) (lf 108862456250376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684415537923154006) (lf 1126008766681628680) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 11879653543) (lf 1117009268907638868) (lf 945863679390810154) (lf 11879653543)) (node (lf 117661167575234) (lf 9150404810258172526636) (lf 117661167575234) (lf 117661167575234)) (node (lf 6241869909) (lf 1107974028952256532) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227619388) (lf 7453367388276404027404) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 7527046280383705464964) (lf 3522847) (lf 9076689875064563744782) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 6641530511643681980440) (lf 9224480030123436720196) (lf 134702591025331)) (node (lf 131405666967751) (lf 9150512902146787754038) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443547845) (lf 17248878696) (lf 16443547845) (lf 16443547845))) (node (node (lf 14429708441) (lf 3359055) (lf 9224263830953043476500) (lf 14429708441)) (node (lf 94905178124558541550665754) (lf 7822257242551085383708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762089264516544363790356) (lf 9372081008709192351820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577380161131920359472) (lf 1125984577425457160) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10551960982613844549658) (lf 3391869) (lf 11140415526) (lf 10551960982613844549658)) (node (lf 1056817) (lf 8043744273325080887326) (lf 1056817) (lf 1056817)) (node (lf 14564368585) (lf 1157516373094875148) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280234678) (lf 1108013059601661960) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11879686285) (lf 6346391609265000529936) (lf 1107996566926999594) (lf 11879686285)) (node (lf 128107132035271) (lf 9298140892434703007788) (lf 128107132035271) (lf 128107132035271)) (node (lf 14832803997) (lf 1098966830100152346) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634747966) (lf 9003056020057410568204) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 581647) (lf 2105597) (lf 7305604285601620901902) (lf 581647)) (node (lf 1071961176664227982) (lf 7822194185559232315408) (lf 9224254840246463135794) (lf 1071961176664227982)) (node (lf 129206375243915) (lf 9371873826633658515502) (lf 129206375243915) (lf 129206375243915)) (node (lf 14967038159) (lf 344097) (lf 14967038159) (lf 14967038159))) (node (node (lf 927837190414786698) (lf 3277107) (lf 9224443971639603740686) (lf 927837190414786698)) (node (lf 101717107957927) (lf 7600959361861928157208) (lf 9224471024023693590598) (lf 101717107957927)) (node (lf 5436465229) (lf 8855355991966666555450) (lf 5436465229) (lf 5436465229)) (node (lf 136904835670185) (lf 945832893064773640) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 50031738740763) (lf 3440993) (lf 9224119719063502241818) (lf 50031738740763)) (node (lf 4094074909) (lf 9298140883638609985564) (lf 4094074909) (lf 4094074909)) (node (lf 8117540287063797563540) (lf 9372063002007264231514) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528305913909) (lf 135247849406472) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12148121769) (lf 878300893853155356) (lf 7453376409769309945894) (lf 12148121769)) (node (lf 1663171) (lf 8855364989270316662824) (lf 1663171) (lf 1663171)) (node (lf 50033349713947) (lf 10805690382) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979483) (lf 9224038646573628030988) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 13624270987) (lf 3440913) (lf 9529802766) (lf 13624270987)) (node (lf 11879686313) (lf 9297969740255699828752) (lf 9224317890641246437426) (lf 11879686313)) (node (lf 114912724082885) (lf 9371783757939645825076) (lf 114912724082885) (lf 114912724082885)) (node (lf 729121) (lf 1157552660737228868) (lf 729121) (lf 729121))) (node (node (lf 114910844559503) (lf 3375425) (lf 882786895388819476) (lf 114910844559503)) (node (lf 3825655833) (lf 7822131141761518780444) (lf 134154512400466) (lf 3825655833)) (node (lf 14027432081) (lf 9150566947541339553850) (lf 14027432081) (lf 14027432081)) (node (lf 16846250187) (lf 1098956382188716040) (lf 16846250187) (lf 16846250187))) (node (node (lf 981886983952621706) (lf 3285391) (lf 107762474844186) (lf 981886983952621706)) (node (lf 4228341815) (lf 7822230222052832739358) (lf 4228341815) (lf 4228341815)) (node (lf 14564384967) (lf 81372517662728) (lf 14564384967) (lf 14564384967)) (node (lf 139104664330421) (lf 13153894408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691372583) (lf 1135014320695902262) (lf 130853024677926) (lf 3691372583)) (node (lf 8412634141899923931268) (lf 6862999537914772619308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 138003676356763) (lf 1157533965818052628) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578791611) (lf 9395585036) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 112711552835723) (lf 3326235) (lf 7748515294555805351950) (lf 112711552835723)) (node (lf 1089973376620331187) (lf 9150485859658302554128) (lf 9002920942854914785348) (lf 1089973376620331187)) (node (lf 43435743043599) (lf 9298239976024551850036) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445732885817342951584) (lf 1126008766681628705) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 99516071190661) (lf 3457353) (lf 7305793440084505690132) (lf 99516071190661)) (node (lf 16711622825) (lf 6862972507520915324956) (lf 16711622825) (lf 16711622825)) (node (lf 1089988771796639938) (lf 9371909869724328706120) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140203773485263) (lf 1125981278890524680) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 121508719730837) (lf 3424633) (lf 9224416956638909235226) (lf 121508719730837)) (node (lf 17114325175) (lf 8043618172535514284062) (lf 17114325175) (lf 17114325175)) (node (lf 8120901719) (lf 141302814277640) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672243) (lf 1071967769371164680) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 128105521160359) (lf 1135043458626453624) (lf 1126007667169984554) (lf 128105521160359)) (node (lf 40136939708425) (lf 8855274919476792344620) (lf 40136939708425) (lf 40136939708425)) (node (lf 6241820749) (lf 1157516374034399258) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245757) (lf 8560181039900245147660) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1171471) (lf 3424553) (lf 9002920913168100835342) (lf 1171471)) (node (lf 12148170901) (lf 6641539518842936737816) (lf 9002920943954426413126) (lf 12148170901)) (node (lf 131405532717255) (lf 9298113876334496874550) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528037642313) (lf 17248977012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14362591384) (lf 3195219) (lf 9002920916466635718676) (lf 14362591384)) (node (lf 138001394393243) (lf 9150422815860589019164) (lf 138001394393243) (lf 138001394393243)) (node (lf 134704738771155) (lf 9298239990318203011150) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153054011731804336) (lf 891803990382395400) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12819095707) (lf 3506557) (lf 7231925408891845099558) (lf 12819095707)) (node (lf 1564849) (lf 9371927861033094037534) (lf 1564849) (lf 1564849)) (node (lf 14564270233) (lf 17248124940) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950943320) (lf 1099009158747635720) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 26941189349415) (lf 7379409277394614468624) (lf 1071972167417741354) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 9372062976718496792620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9298154428528259072156) (lf 141298384584742) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204578889967) (lf 9003083041655174840332) (lf 140204578889967) (lf 140204578889967)))))) (node (node (node (node (node (lf 13020250244) (lf 9445881521099734106334) (lf 6567707501054132387854) (lf 13020250244)) (node (lf 97318524477583) (lf 9150296708473952649232) (lf 15972810794) (lf 97318524477583)) (node (lf 1044953874766045380) (lf 8043618181331607306286) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 6376087583) (lf 11140382753) (lf 6376087583) (lf 6376087583))) (node (node (lf 43433863667727) (lf 3244331) (lf 8781596013080202592270) (lf 43433863667727)) (node (lf 134702591025301) (lf 7379454317788934766616) (lf 9002956972751445442630) (lf 134702591025301)) (node (lf 131406606491847) (lf 9372026953419035902006) (lf 131406606491847) (lf 131406606491847)) (node (lf 1621357445551554600) (lf 17249026170) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10330573015638421438472) (lf 3391829) (lf 134150351650836) (lf 10330573015638421438472)) (node (lf 855787295844221082) (lf 8043681221830785957916) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134704470319301) (lf 9150666041026793046100) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 1098969576328445960) (lf 16443662547) (lf 16443662547))) (node (node (lf 14966579343) (lf 3441023) (lf 9076599816266155704358) (lf 14966579343)) (node (lf 1548449) (lf 9150368779262130241576) (lf 1548449) (lf 1548449)) (node (lf 67626206978131) (lf 725164211931660302) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554777) (lf 7748272099076415275020) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 2751668233) (lf 3350935) (lf 7231871352502177021966) (lf 2751668233)) (node (lf 7583703087) (lf 9297933711458680799248) (lf 9002902918560800620594) (lf 7583703087)) (node (lf 8634004080183119200394) (lf 9150666020136072118318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114587295) (lf 882803394304573490) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854093) (lf 3424565) (lf 693635709294297108) (lf 26939175854093)) (node (lf 12819292339) (lf 9372026936926361485336) (lf 9076743951245441122378) (lf 12819292339)) (node (lf 7583965261) (lf 9150512904345811009594) (lf 7583965261) (lf 7583965261)) (node (lf 1117024664621220008) (lf 693632409685573640) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 120407194837147) (lf 3162467) (lf 1098962979258712090) (lf 120407194837147)) (node (lf 12685107381) (lf 8043537107742221467678) (lf 12685107381) (lf 12685107381)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 945853783786012680) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15369314437) (lf 981891931620196380) (lf 9002902911963730853926) (lf 15369314437)) (node (lf 178125984563269) (lf 9371900844932887904296) (lf 178125984563269) (lf 178125984563269)) (node (lf 104576584825608357357961242) (lf 1157560353694859278) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946306040904549089338) (lf 7748326142271943819276) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 42333143965709) (lf 3293461) (lf 7231925395697705566222) (lf 42333143965709)) (node (lf 16174686353) (lf 7600896307069098344464) (lf 135251876560946) (lf 16174686353)) (node (lf 114912724033677) (lf 9150503893848021368884) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105567) (lf 1098986072023400516) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 3522881) (lf 9932455956) (lf 1220629)) (node (lf 3825541145) (lf 9297870667660967264284) (lf 137454926381166) (lf 3825541145)) (node (lf 1728595) (lf 9372026955618059157562) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 81366679191560) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537051025421) (lf 3506545) (lf 8560181047596826542106) (lf 33537051025421)) (node (lf 4228309023) (lf 7527091324072197799966) (lf 4228309023) (lf 4228309023)) (node (lf 135804116164807) (lf 141298384551944) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 909835981346619400) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12215189671) (lf 1135014320964337722) (lf 882803388063301674) (lf 12215189671)) (node (lf 5302198343) (lf 7896017206044386557996) (lf 5302198343) (lf 5302198343)) (node (lf 9224371956933029675210) (lf 1044923634168954900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501134010) (lf 7748434228663000907788) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 112710479126669) (lf 3490077) (lf 9076680867865308987406) (lf 112710479126669)) (node (lf 64325255864371) (lf 9150539902853831098384) (lf 9224317900536851087428) (lf 64325255864371)) (node (lf 100949364644900102929465414) (lf 8855274924974350483510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990891) (lf 1157552661139882058) (lf 1990891) (lf 1990891))) (node (node (lf 117110136348821) (lf 3260747) (lf 9224254823753788719124) (lf 117110136348821)) (node (lf 67624059232283) (lf 8043591149838238384156) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327403610195) (lf 7896134317226884448332) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144046262788374702) (lf 891797393312530440) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 8117414157133615939724) (lf 3187075) (lf 9076870025646728658970) (lf 8117414157133615939724)) (node (lf 516153) (lf 7600959365160463040542) (lf 516153) (lf 516153)) (node (lf 8120901705) (lf 135250735710216) (lf 8120901705) (lf 8120901705)) (node (lf 140204310421719) (lf 14093533192) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10994736881380318609451) (lf 6641530507245635469328) (lf 1071965570347876394) (lf 10994736881380318609451)) (node (lf 57729259970569) (lf 8855337969871575646252) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389369885) (lf 1157533966220705818) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606779068) (lf 111060070252556) (lf 1153060609606779068) (lf 1153060609606779068))))) (node (node (node (node (lf 1220741) (lf 9445881518900173848766) (lf 81373390077966) (lf 1220741)) (node (lf 131404458746023) (lf 6641584550441164013584) (lf 7305793456577180106802) (lf 131404458746023)) (node (lf 1486246157188956235) (lf 7600959373956556062766) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8523604047) (lf 1157555957258895398) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198713999) (lf 3375405) (lf 127552879132686) (lf 113811198713999)) (node (lf 9002857885867424759956) (lf 8043591147639215128600) (lf 9076843028238220197958) (lf 9002857885867424759956)) (node (lf 8781650092566125297862) (lf 7600959380553625829434) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789388457) (lf 693631310173929480) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12416393365) (lf 3424599) (lf 747682203357724698) (lf 12416393365)) (node (lf 1126003273486450842) (lf 9371864809538799108124) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 119311307415701) (lf 9372081013107238862932) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 108856349114376) (lf 16577880243) (lf 16577880243))) (node (node (lf 270365) (lf 878287699444989976) (lf 7748515307749944885286) (lf 270365)) (node (lf 2105529) (lf 9297996775047603634216) (lf 2105529) (lf 2105529)) (node (lf 52232909905995) (lf 801729253887852558) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812360920) (lf 5682263784414951669772) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 91268994875406) (lf 40133852274697)) (node (lf 3288670225) (lf 9297942718657935556624) (lf 8560199075189475590194) (lf 3288670225)) (node (lf 51132458688581) (lf 9372080992216517935150) (lf 51132458688581) (lf 51132458688581)) (node (lf 1056863) (lf 11946696754) (lf 1056863) (lf 1056863))) (node (node (lf 44531361882121) (lf 3424567) (lf 9002704743684521541652) (lf 44531361882121)) (node (lf 16577388723) (lf 6420178592157042720796) (lf 130855440597066) (lf 16577388723)) (node (lf 7583965201) (lf 9150539925943575281722) (lf 7583965201) (lf 7583965201)) (node (lf 7449960523) (lf 882783596853706760) (lf 7449960523) (lf 7449960523))) (node (node (lf 120407194820747) (lf 3309923) (lf 7305712378589747757082) (lf 120407194820747)) (node (lf 12685058221) (lf 7600833264370896437278) (lf 12685058221) (lf 12685058221)) (node (lf 65427317907527) (lf 137449759055994) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104933028053) (lf 1098976173398310920) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15369412741) (lf 878304193998700596) (lf 8781559997477323096102) (lf 15369412741)) (node (lf 125907840344261) (lf 9372026945722454507560) (lf 125907840344261) (lf 125907840344261)) (node (lf 121510733439131) (lf 747686058761961492) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140411) (lf 7305658327697637818380) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 1207006484530069517) (lf 3424537) (lf 8560090969007209201678) (lf 1207006484530069517)) (node (lf 168228903354419) (lf 9150422809263519252496) (lf 108864805060676) (lf 168228903354419)) (node (lf 936861435992506508) (lf 7896134304032744914996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105565) (lf 945864784204152902) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 3227973) (lf 7231925398996240449556) (lf 46732801187861)) (node (lf 12416639145) (lf 8043537106642709839900) (lf 12416639145) (lf 12416639145)) (node (lf 185823505580115) (lf 7600977402648716738632) (lf 185823505580115) (lf 185823505580115)) (node (lf 13503584176538449985582) (lf 909808493555515400) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 85837127663781805736230924) (lf 3309941) (lf 9076689881661633511450) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 9297978755151535980574) (lf 8523341855) (lf 8523341855)) (node (lf 14967038151) (lf 97865192325128) (lf 14967038151) (lf 14967038151)) (node (lf 69827109511223) (lf 1071965570347876360) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10920724719606218145800) (lf 954876383787122766) (lf 1125997771565187114) (lf 10920724719606218145800)) (node (lf 118211393167559) (lf 9297969755648862617644) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224362949183415074970) (lf 1098959680723755028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9372076526007534436538) (lf 9002812825677532119052) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 112711552966797) (lf 3440927) (lf 8560181040999756775438) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 9298275985030361579536) (lf 135253084520516) (lf 93091568025198314593337364)) (node (lf 114912858300615) (lf 9371864823832450269238) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443580645) (lf 14094180434) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087250813060) (lf 3457357) (lf 108861583835156) (lf 954862087250813060)) (node (lf 67623924949035) (lf 7379535384781250838556) (lf 67623924949035) (lf 67623924949035)) (node (lf 64327135158293) (lf 9372026965513663807564) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 1071941381091704840) (lf 1974385) (lf 1974385))) (node (node (lf 52228882915343) (lf 3309947) (lf 882796790993469478) (lf 52228882915343)) (node (lf 466993) (lf 9371864810638310735902) (lf 466993) (lf 466993)) (node (lf 14564384969) (lf 666609719321985036) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371822262) (lf 1126015363751493640) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1417261) (lf 8043483056850111528976) (lf 1044946171204288554) (lf 1417261)) (node (lf 114912455614661) (lf 9150539918246993887276) (lf 114912455614661) (lf 114912455614661)) (node (lf 14832853149) (lf 1157552657918656538) (lf 14832853149) (lf 14832853149)) (node (lf 69827243728991) (lf 9224317869750525509644) (lf 69827243728991) (lf 69827243728991))))) (node (node (node (node (lf 319497) (lf 1056889) (lf 6125012664882062114830) (lf 319497)) (node (lf 1071953480082833550) (lf 6641602564839673528336) (lf 107764085456946) (lf 1071953480082833550)) (node (lf 113813212455051) (lf 9298077843139431333934) (lf 113813212455051) (lf 113813212455051)) (node (lf 14967070927) (lf 141299189956650) (lf 14967070927) (lf 14967070927))) (node (node (lf 113811198828687) (lf 3359023) (lf 134149948997646) (lf 113811198828687)) (node (lf 65424633258023) (lf 7822257240352062128152) (lf 137452242026566) (lf 65424633258023)) (node (lf 8781650092566125265038) (lf 9150485882748046737466) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905372803273) (lf 882782497342062600) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 32437673631771) (lf 3318163) (lf 91269800181786) (lf 32437673631771)) (node (lf 4094124077) (lf 9298113862040845713436) (lf 4094124077) (lf 4094124077)) (node (lf 134705007206549) (lf 9298239996915272777818) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 344072) (lf 2007157) (lf 2007157))) (node (node (lf 1319069) (lf 954870333587488792) (lf 9002893904764476096550) (lf 1319069)) (node (lf 9445588753034933305504) (lf 7896107275837910876200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 52232909840411) (lf 1157536164438687758) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854496202495295672) (lf 8559955859918876213260) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 10403029131) (lf 3244301) (lf 909805195020812302) (lf 10403029131)) (node (lf 11879702697) (lf 7822230214356251344912) (lf 8560235103986494619698) (lf 11879702697)) (node (lf 100344237589254090412032012) (lf 8855274923874838855732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1056861) (lf 1157533969039278148) (lf 1056861) (lf 1056861))) (node (node (lf 82209907429036952849055752) (lf 3391803) (lf 7748380189865518874644) (lf 82209907429036952849055752)) (node (lf 9076653869361651925158) (lf 7379409283991684235292) (lf 9224471026222716846154) (lf 9076653869361651925158)) (node (lf 14027448465) (lf 8855401027962940342330) (lf 14027448465) (lf 14027448465)) (node (lf 7181262891) (lf 1044913185854963720) (lf 7181262891) (lf 7181262891))) (node (node (lf 981871590655615114) (lf 3309929) (lf 7305793443383040573466) (lf 981871590655615114)) (node (lf 16980091053) (lf 8043564129339985739806) (lf 16980091053) (lf 16980091053)) (node (lf 119311441748167) (lf 88520215609352) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641074869) (lf 909834881834975240) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125356406538372) (lf 1116999922052169780) (lf 9002956955159259398182) (lf 125356406538372)) (node (lf 125908377182341) (lf 7600842279266732589100) (lf 125908377182341) (lf 125908377182341)) (node (lf 138003676356819) (lf 882794047583322132) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067032763) (lf 891789696731267084) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 112709673787531) (lf 3244315) (lf 9076599803072016171022) (lf 112709673787531)) (node (lf 133603213615283) (lf 7600959357463881646096) (lf 7748542345840383574084) (lf 133603213615283)) (node (lf 1695823) (lf 9298113875234985246772) (lf 1695823) (lf 1695823)) (node (lf 1777825) (lf 17248600134) (lf 1777825) (lf 1777825))) (node (node (lf 86321931657349) (lf 3211591) (lf 8560090972305744085012) (lf 86321931657349)) (node (lf 12416622745) (lf 8043555121041219354652) (lf 12416622745) (lf 12416622745)) (node (lf 133605361361107) (lf 9371873840927309676616) (lf 133605361361107) (lf 133605361361107)) (node (lf 140203907735759) (lf 1071938082556772360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 103914386186381) (lf 3309943) (lf 9224317877447106904090) (lf 103914386186381)) (node (lf 17114325179) (lf 7600896314765679738910) (lf 17114325179) (lf 17114325179)) (node (lf 1777753) (lf 141300532297736) (lf 1777753) (lf 1777753)) (node (lf 1684415537923153974) (lf 945866977925742600) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12416524455) (lf 1135023667417153620) (lf 1044942872669356074) (lf 12416524455)) (node (lf 117661570228418) (lf 9371765739143089799212) (lf 117661570228418) (lf 117661570228418)) (node (lf 6241869901) (lf 1157560354097512468) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 107761535320076) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7527046286980976582794) (lf 3211559) (lf 9224263827654508593166) (lf 7527046286980976582794)) (node (lf 12685058227) (lf 6862891440528599253016) (lf 7748542346939895201862) (lf 12685058227)) (node (lf 114912858267791) (lf 9298086854736732602422) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007269) (lf 1157559260223012968) (lf 2007269) (lf 2007269))) (node (node (lf 14429905049) (lf 3457359) (lf 7748542319452104507412) (lf 14429905049)) (node (lf 94905178124558541550600218) (lf 7896044218846057807900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 102762974726248130400632852) (lf 9150539936938691559502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 91262283989000) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572614550798350) (lf 3416479) (lf 1071947978161602598) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 8855419026968287068190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885013) (lf 801729253753634828) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 15972810760) (lf 2039929) (lf 2039929))) (node (node (lf 12684992653) (lf 6641539514444890226704) (lf 1126010965704917034) (lf 12684992653)) (node (lf 128107668906183) (lf 9150666019036560490540) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980353229) (lf 1157559254988521498) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634616894) (lf 130851279847436) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 581671) (lf 2105593) (lf 84671925010446) (lf 581671)) (node (lf 1450033) (lf 7895981161854204739600) (lf 7453376416366379712562) (lf 1450033)) (node (lf 129207314800843) (lf 9371900848231422787630) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114587351) (lf 1318954) (lf 17114587351) (lf 17114587351))) (node (node (lf 927837191354318991) (lf 3309875) (lf 9076897040647423164430) (lf 927837191354318991)) (node (lf 12416639155) (lf 7896107267041817853976) (lf 8560235117180634153034) (lf 12416639155)) (node (lf 5436465225) (lf 9150503897146556252218) (lf 5436465225) (lf 5436465225)) (node (lf 1117024664621449416) (lf 9395339272) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1270046982769180699) (lf 3473761) (lf 882790193923702810) (lf 1270046982769180699)) (node (lf 8389107765) (lf 9371927859933582409756) (lf 8389107765) (lf 8389107765)) (node (lf 9003002018649834406036) (lf 9372081016405773746266) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 137447141097480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11611218053) (lf 878301993364799516) (lf 7748524314949199642662) (lf 11611218053)) (node (lf 1728707) (lf 9150512894450206359592) (lf 1728707) (lf 1728707)) (node (lf 67626072694811) (lf 17248141326) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979451) (lf 693631311247785996) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 13624369291) (lf 3457297) (lf 1071934784022069262) (lf 13624369291)) (node (lf 11879686289) (lf 7600878292670588829712) (lf 127555295051826) (lf 11879686289)) (node (lf 114912724082829) (lf 7600959377255090946100) (lf 114912724082829) (lf 114912724082829)) (node (lf 106390194915959185433296928) (lf 13153894433) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 792721505079378060) (lf 3408193) (lf 891794094777778196) (lf 792721505079378060)) (node (lf 8120639543) (lf 7895918118056491204636) (lf 135254024044626) (lf 8120639543)) (node (lf 16174948553) (lf 9298140900131284402234) (lf 16174948553) (lf 16174948553)) (node (lf 137454927306954) (lf 1107963581577674760) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 1286173) (lf 3408241) (lf 9002893898167406329882) (lf 1286173)) (node (lf 4228341807) (lf 8043591150937750011934) (lf 4228341807) (lf 4228341807)) (node (lf 16577667287) (lf 141297176444936) (lf 16577667287) (lf 16577667287)) (node (lf 9298276040563618513108) (lf 1071964470836232200) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1324087980348211239) (lf 1144021519950659638) (lf 134151559610406) (lf 1324087980348211239)) (node (lf 8412670170696942895236) (lf 7379508371979579588652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138003407855819) (lf 909815645347594260) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578660539) (lf 1098955282677317644) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 86321394720901) (lf 3375389) (lf 8560172033800502018062) (lf 86321394720901)) (node (lf 133053122248883) (lf 9298059812248247402512) (lf 9076707919149887209540) (lf 133053122248883)) (node (lf 52232104534031) (lf 9372026952319524274228) (lf 52232104534031) (lf 52232104534031)) (node (lf 2900074) (lf 1126008769299300422) (lf 2900074) (lf 2900074))) (node (node (lf 117108257235077) (lf 3539273) (lf 7453367392674450538516) (lf 117108257235077)) (node (lf 16711622809) (lf 8043564128240474112028) (lf 16711622809) (lf 16711622809)) (node (lf 1089990970819895490) (lf 9298140907827865796680) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140203773485231) (lf 747682203089190920) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121508719730829) (lf 3449251) (lf 130852219371546) (lf 121508719730829)) (node (lf 12819226783) (lf 8855274911780210950174) (lf 12819226783) (lf 12819226783)) (node (lf 5973401625) (lf 1318920) (lf 5973401625) (lf 5973401625)) (node (lf 136905775538391) (lf 1098989367538040840) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15637815465) (lf 1144052856904466556) (lf 909835981346619434) (lf 15637815465)) (node (lf 57729259986953) (lf 9150422824656682041388) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389369941) (lf 141297579278362) (lf 8389369941) (lf 8389369941)) (node (lf 139105067049149) (lf 108861046964236) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2080514063) (lf 3457321) (lf 9076707889463073259534) (lf 2080514063)) (node (lf 16443154611) (lf 6862900447727854010392) (lf 9076707920249398837318) (lf 16443154611)) (node (lf 113813078204559) (lf 9371900852629469298742) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528037642281) (lf 16510099574) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14362787992) (lf 3227987) (lf 9224281845351552991252) (lf 14362787992)) (node (lf 105015911276699) (lf 9297996768450533867548) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311307530389) (lf 9372026966613175435342) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731607728) (lf 909818389160312840) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14966579355) (lf 3539325) (lf 7305712385186817523750) (lf 14966579355)) (node (lf 1564833) (lf 9372026940224896368670) (lf 1564833) (lf 1564833)) (node (lf 16711884953) (lf 1098966829160628236) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950812216) (lf 1126030756914511880) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 25841409253391) (lf 7600770206279531741200) (lf 1098993765584617514) (lf 25841409253391)) (node (lf 972891882211819716) (lf 9372080991117006307372) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1826911) (lf 882796797234806822) (lf 1826911) (lf 1826911)) (node (lf 140204578889951) (lf 9076870017950147264524) (lf 140204578889951) (lf 140204578889951)))))))
set_option maxRecDepth 524288 in
private def p39971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd49fd80c31b3e2d44521808318f20f3c0814aed903626fc410881f0cb219543278aed17120eb42258455080e00e4350866f288e14925c4c81d1036323440f8c8b18fe1c644108c8715da2e2433f842d1cea39f43378c8095db206c4df881f103a196432a864f072a0e3c1c494451cfa512c33d8407075a0ebc1d88c7f0e920a346e68113152a032c576816900b6001aa25d4451cfa10b432c864f1cea1a5464083ad28961152640c3d91036207c40e86550c8e1d2439f82650e061c1c3848e811ce238c412788991046232c1d38e4307e6395c2aa852d1901512e73a8695288a39f440d89bf0cb2195432783ad27d2112c01c94490a3a1c1c33684152815512640d89bf288f002400354459036207c645881d191a26fc32c86550c9e1c5c38c8c7f075a1494225845528870024a20c039000d50fe40d89bf000d50f640d8393071235f402481f917ad50ee0b39439807e001aa1bc05d000d50d64268108a86703145215431863e1f6aa17c97712e950b60708112a85713dc9dc895aa853207c41086a0a713007c9c448d3922e234aa13c83110a9375e32c8655080d37266eb87791b9150962f3814ea8470e9ca10c65f1196259c493541f90ce20bc4be87daa83b1c4c1828262a837198c13154199c4239e41008e0aa60319dc3849300a82f0bbc9955415807604f2a09c305026950460bd8136a81f3a1c710881f10360e241c08df3061a0bcc6328cc10e9e32f2a06c6590caa0034203540b8a924ffaa04c03b000d501e40d86230cb9501634c879695b3176c30093c095a72b4c18d831715b12b4e569832315fd500e2ae8817057e0d143a8940186ee1e049e188c0a7ff0e6c1eb53e989724fa29e0d3c1029d4f46323881b27a14ff6259800727a60e641ff53fb8702191c0c441298252001a9fcc8130baa1e8c9f9c63f27e61fda9fbc6c527eb18fc9b893f3930224629f2c1970bde4f929f8c19706560d441cb53efa7b217229f6c673036d4fae11a81f8a7d30eb41ff53e7806e001a9f2c6170cb94f8e1cc84b30c2e4f7c9ea865d082615d41e04701904212fc38053e190421c029efc5e90bd60f029eec8bf06ed4b6e32f92db03d14f6e13087150e12147a9eac4b327aa19729ecc4db09ba1c442e64b678826114259acb67010a020c59a4b6796ce020460753d787320efa9d7d3af06ed4f561f88490a7a70e6c00353d18922125c35d86e6a79f1c3c13053cd8cd6001a9e5c03700e14f26385876ca78f15749e053c5906224929e1c82b12b94f0631f886112ee246a9dfd38b02914ef64bb889084db0cf413653bb832e17e40378166a77325dc4834921905e248431f53b786464eca9dac64309214ece2f181f308762254478c92311e14ebe45e898193062602136c315057209341bb93af04d94ec64bb88a4a75f22944bb88bea75b15ec3ca53ab91fe215e4a98856a38f0bc48e353a98c96101a9d3c671077d4e961be837903f14e8e18082a527431c4c131539f8d3a1e5a9cec6bd08954e6e0a7939984e2218c9cbc95f114d4e56385866ca7270cbc11e8396a72319e4225538f89724e361d68406a717219c1bb882f11894e266d78db1072d37f66fd8dfd072d4e1e1a88306a70b0a0c0eb81b6a6cf0e649b35383927a22229c0c6b7218d4dfe20692fda5fa07aa9bec7130cd94dee2f88524a6f3239447f496f922e25ba9bbc32526dd4dd63fe8774916b260c45a53738d7219b21e8c39b07a11fee409860f0ff54dc640987faa6df20542f38377029e22fc9b6c97710c14dae40c86f326d30ddc4a1894511854d9e28484dea6cb23fc9b1c95312d54d8633b866ca6bf1c3c336490d9306243247ac98311e94d7614681b8925324a432f4cfd9042207440d8d050d8e33f29adc39307021aec10a48d9922e23629acc1ff03d94d5e22b92f6904f209c44653558d6e4d4e20892fd03d94d462a48102a69f003c003534d8d724d2e410881b0dc923964a988e4a693232c4b38898a68f13ac99653458d624b8a9a1c4eb099e4d061d5933fa5e223ea99ec011000d4cee0a08120a673149c26853378e361c6499ac2512652133a999c91712054cc60248d7c925b24b432f532f8e3e4cb632f84cf125b24b4480c93d120121de0df865f10ee25a4494532b89a2094c994c903122e227a993c01b1b3d4c9614b930d8cbe4c341295323801e03c2990c6550c9e003c0098524a63f050406a531d852e094a98dc92d0cbd4c66986865ea62f259c41a5315802214240785313a5b22392988c26b261f197c128930d925a4c2e49e889ca6134b740f55307806a0272982c42d25f14c0e3a98c2ca603207c40e827f0e814bde97b8410a5ff197c22d892f25f6104297ec88b25f7245c47452f9a5ee103a969c00d25cd2ec635892d2975b208c46583a8970f208440f881b17622eb43638b86a5ef209447252f5802e3582471c8d711c54bce20783ab11c24bc64b388caa5df207c40d85470ed94bb61768252a5d70eb422552e98cb219543238395071e152426e83d701fe040c24a8093000e037c08952e7806a001a972c92911af25a446b52e38cbe4b6c0f6488792a6221a412c825125724ac32f52e18cd2199c96fc54909c14b4e96992dd8cbe4b6e44392d992a624aa96bc96910ed4b5610086b103d94b4e10081eca5a31ac471052cf895608c434086f2a59b196432a83cf07f9) (ReplayFast.packedGroup 6 0x4bc003482391c2208c41a80509aa738dc71e83df1aa550ce40e881b1a1e196432a8e4307460ffc672542580220f02465caa11195505e0868a43029d25464b48950a7370e540e480fb01224e6aa07c39527fe03f4049939b824a4fea989c81f103a206c381876d0ede1d04293829104ca4b962669329049d39de38482811ca70aac12f4d57903e20741468cf38cee1d02677c03727f533ae40f881b071e0e0415b87030aa61db25b7c3c907512a861cc8aa09197232c5768e4311ba195432c83ff103e207414686770e861d04285870319d5237646e83e716dd33ae32386550aaa206c66e8c699cae39c42968e8095db195432c83ff15d9232e634866f1042207c34f83d90736390c337881f103a232c146874091970a3438387050cce207c40e874309c639c474383a91196208c47d84cf0b06167c2cd8df31cd600fc2144cd18b36505a619ce311d020e3c1c08c32990f03145364c698cb219542038c8718d1323633b81b6990f0e4c1c4839b103e20743278647051a003c33b81b90e861d041ea850b0e061c1407b81f927ce172c7388e811d0e37cc2cf940e98d30e6c1c98389051a003c33b81b9000e03a402c81f881b3207c40e80db01b21d0a625c0311ab92fae40e881b103e349c4108d250cb219542038ce50cfa00bc6ae4b9b8c7e1e0c9e1891c97134cc45ff4b6f87ba394a587c821103e1a9c40d8d23154e2ebc671868300663572550c51916a1298615a8772937f20c442148a5805a3572032c81b103e33cc4108cef137e002c0328b9b0cfe22940da86731ce927361e692e50cbd229640f881b19e620846778065173619fc73a881f114a06ac41080650d41229640f881b19e620846778065173619fc4df800b103a33d462581b70e3619dc3398e769127207c40e86550c9e1d043a187070a3901964df800b1036273440f8cf3103a33d432783950712019438d8719189633ac0ce807501ce31e203ac659072a0e4c03d8079006a030a032c9bf0016010c40f881b19e6207467a86590caa0e541c9838f00ea2984061803500ca2c3c03c85e7064a067462582c5111e031c5c4488f831e4e6a032c65907260e54061807d137e002c021881b103a33d44108cef1022193c1c4806517d608b41918d2d1cfa07cc33b888f112606e4419882d051a21ac4bd81650fb60454314817302f62dba03ac9bf0016193c1ca8389014622940ce807b00ea00dc73e828d02c92296410881b19de12bc1198193137e010c40f8cf3103a33d44088655072a0e3c625831f058a31a45508113018e09c445288a7105220ac41d88bf10c602cc1bb8c87284a2c3a643c07d103e207440d839502a2036c9fd874316de05b46fb4c69903626fc00589cd0c9e0e541c48c69018e03245878c79a7ce0592634c81f103633cc2b582c5103a33d418f819304e222944149434937f207c40d8cf3104233bc32a864f072a0e3c1c48c690cfe2e6c4df8c79033e06740d08c4b190e05a458781131542322e0648dcc990f207c40d8cf3104233bc33e8cd1139a19ec32c8655080e0f0428c8e7c98f326fc40d8c7914c2193c1ca838917d635f473e80450cee2c3c0b4828d001e06e24dfc81b103e33cc4108cef18d219fc5cd8c7914c2207467a864f072a0e2438d8719189633ac0ce81a317d626fc58780e702d131e632c839507260312634c81f103633cc40e8cf50c9e0e541c48c691896321c6458c79161e05a473e80e70e3233aa645ce750ce650a2643ce75103631a46258673103e2084327839507120a340b48b0f0d4231e640d8c69189619641ca8393033a068c5f580c5137e2982637c6731042207c0ec86a098d339d4339881f103633cc40e8cf510420e3c1c082650e3639f498087411c621c0c3508e8103b230ce70582b7052e1aa25ebd4210755249e493865e971303240898aa0952b197c989840c948721844bb884c928720b44a149bf827e07bc022807b1af923766ab8d5307b635723a4c94511b91d0e3a486630e85250600580068d53208440f881b102219543278c87191626fc63484ab0ace19f463c8a4317122a540c882cb0d522f5c11686f5128220ac42788db18660434a1e83ec986730cc021881b17122a544df8c690cb20e541c9802f286530ce40d8821190e26fc63484ab103e322c33e881d191a1aa45eb8811045a1bd449f882911220c8c0f946a990362084643881f191626fc634867d103a3234637871b186639d4410881f03560674354543d874250b6063852498ff0e8422a4b89948631e440d881f191620746468655072a0e3c73e871b285a30ca521c821103e26fc5218b8898f3207440d8c8d103e322c63f871918df26fc5c48aed1cf92e2640d8821190e26fc634881f191619f473a4aed9042207c521c66f0d3d26fe40d881f1916207464689bf0cb219545768a4318fe1c6473e8b51080e390c33787490e7e1c1c73884ed051a37325a8c67500260f02521c6590caa2d44202867b17120e8440d8821190e2bb463784a7103a32342f189bf10220e541c98c79008610ec4768829127e1bd41198a4319034b4c0614b5197120ecc63c8b51287d31e640d8aed18de19641ca839318f12e2640d8aed18de19641ca8393171231e6062943d14852e265c486550cb20ffc5a894489713195432c83ff0c9e0e541c781130a3a152407f4b51903619641ca8393006e)) (q (ReplayFast.packedGroup 6 0x3146858a6d005a00bc5d78ce3033a2fe402280ad080e02ac29240ad84560e841d6806509524eca055c7170cf61e0a054c1cf1036208432c83950726321c40d881f1042348c4158d130aba246c436881d1a4a179c0c781cf102202ac1b382bf0d5203cc5bf860d0c7e05e405680a91a6902ae4ad881b1042029c62f881f1a4620ac689855d03ca246c45f886d103a349419285e7031e073c408838907020ddc0558de70efe1d4435480f316fe18341a0863f198e09541838115106605cc0568d3483cb208440d81e49057206c41080a718be22fc40e8d25064a063c0e7881f1a46204432c8395072603d407b8b7f0d520afc1a38377018a29b40f2c22f04562ebc0ce8bf8815719541ca838f0225029e45f886d109a207440d88211a4a0c940c781cf103e348c4088659072a0e4c16281e5154e20ac315855d1a2603d407b8b7f0d520d1c1bb817900fa030453680a70155223e28c888e814f208440d8369014e05e407a8b7e8157206c410881f1a4620ac2ae8d130c5621340f28aa7058a22fc436881d1a4a0c940c781cf102203d407b8b7f0d520d1c1bb8179015634d2415c81b1042207c691884d03ca2a9c32a8395071e20ac06381129067246c436881d1036208469285e7031e073c40f8d23102219641ca83930ea21aa40798b7f0c1a18fc0b9807d01520304536482b9036207c4108d23058a2074692871b1022256c3c1884d03ca2a9c48d8655072a0e3c089882b1065223ea278006905719ec40d881f1042348c162881d1a4a1c6c13283250bce063c09f81cf13b6204432c864f0c8e0e541c980c514da011c032888f19c612b431f800f2646001c138944f114e1424415886312f2052c3eb81150b323462447c6590caa101c00883ad01e120ce40d881f1042348c162881d1a4a1c6c19285e7111d0796162818f0ad6032408441cf903a206c4108d25103e348c0218833154e06442b582cb039e317c9fd864f072a0e240f28cff02c9079640d88210016276c0f2800699ff206c410800b13b64f9a0f2c81d10362084692881f1a46073c62f871b00b6232c73e41cf903620841c481e50c9e0e5400589db039e4f4467f8007006e059459080390e2e51445bf80431bba0aac3544cff83ca002c40d882113b633fc003881b1042193c1ca8389006a00dc01c81651b122c8267fc1e50016206c410881d1a4a276c40f8d230caa193c1ca83890e32342c292800725a600dc01c816519fe2c82615cdc91ba50c8e40f881b055a1c3c3b741e584fa073e9e88c6f1042206c0f28323175e4f440dd881b103e20846918833154e0b2c2b5819113b630ac536802d045e042c0e7885110ff251443f4c2b8cb20e541c98c80864707946eb832291230644a0b432390662c3a0f2c81b10425144419819d17f2079407d41f1903e207428387070e7d079640e881b10423494191800b28a22dfc9e8881f1a4620cc55382cb0322010c4ed881107120e040e08c2b069608841bb88bf105222440f881e5198e4f9c183484f92be213aa28ccef103620844ed8940a7f72c842f380c92862290c08448c191820dda677c395006a33ba9e8c8211036276c00593d1000d34663cc85cb1a314f469fd8e2127a2382a9fdc03525ea362a9e8c82110360e4c1c0807d03fe084c6154e139042206c32c93d10dd537f60c8810d016e37de427895f1079242e68580e718bd20be417890a9bd719cc34f48338086514c410881b103a34944ed881f1a4619643278395000e20cc01a80370072514406393fb16422dfc0c785e72862218c41589091bce37746c486a9119603dc2258d13074214642ae84f91a15379e40e881b1042349440f8d230e321c6c68580e118bd22ce4b2829b106222ca419d4530086208440d89db0c9e191c1ca8393071e0e241c08007006a00dc01c945127f62c845bf8cff1bba1aa407b8d130c1a20cc08c81171a32331c2e6830725ea1f0c15582131b1637f461586e70406383a419c81d1036208469283250bce063c40883890702053442f8867106620bc435897d02ea1f5c1a08799061a331a6eec81d1036208469283250bce063c408864f0c8e0d1c6ee814d10be219c419882f10d625f40ba87d70c0e1e642e68d189bbb0d1c40d881f1042348c15f881d1a4a0c942f388110c9e191c1c483810232045c68c8cc70b9a0c1c3cc92f504961f5c14c8973115b260c4564d89903a206c4108d25064a179c1ca93fb16fe207c69188110c9e191c1c483811bee369408c811702da346466385cd060e1e6497a824b0fae384c4b982ab10661aa445682bf053133fe40d8821072a4fec5bf881d1a4a207c69186550c9e0e3c1c487170e321c6c6858c5f0a3e0a3c67f81030556095466392f5022e377267fc81b10420e549fd8b7f0cb2191c26985491a32124408c8cff1b1237ac22e8de6a8a719541ca838f0012044aa28c81d10362084692881f1a46193c1ca8389006e016c0b288cb01b6342c38c8e7ca89f208440d86590c9e0e541c98389089a106c01e803f082e3464060816727f633fc5368b2116fe020c08c8d88a89b258ca25c92310a5512601e800698971a046255445856a1dbaa18c325029d354e38d943091bb23746a948a58cfe2292a1fc63f016620b448f543d9c6e2462a1dc64f072a0e24a1d80eaa86b18fc71ec84f12be2472416c82d107d38de4c1886a906b) (q (ReplayFast.packedGroup 6 0x207c1df86771197208434f43bf86ca207440d881f1a4e277c05383950caa193c1c78389077e05940b4803702262aa44658ce50cfa35740178a7100be001a465c81d10360e541b283890c9e0efc0b48165006e277ca068006914b22945d943bf903620741df8c6306ca207c69389df014e0e5432c865507260e3c4658113080e2aa46728beb0cfa23745388d5d01b2030c01980351766068c00348cb903620741b288cb19ca029c40e881b103e349c33e89df072a196432a8393071e044c6ae8aa9005e29c464080c49453399c2e48def0b3a347a465c81b103a0efc6318b2306ca207c69389df014e0e5432c8655071e044c2028aa901b200344658075033a2ecc4528a7100aa001a465c1f10cee0d9440f881d1036193c32383ad0886343c39f80cb0e0a37146ec8dc10b8e166c68f43bf903a206c5918365072a19541c783bf02262aa21dfcc8b06cb207440d89df0cb2193c46583650cc2198c33a8a292886112a1b2c3651642207440d89df0cb21954576840519ca237428c8011077d2bb61b28b211036207440f86550c8e2bb40f885190e7e1c0c2aa8c691a290d961b288cb0cb2193c5d7851908a92ebe40f881d051a1d0a435c703107f19bc3364365919601740048b908293064c0418611016620e441f8983128a21ac432817706ca05225c8c81d10362dfe4ef800696fb312c6724b2181b20024587c67726b9224e0c7832511252b8633387409127179ca0f9430911f00dca2340d98736036444788cb267a2b82447c89301b20e6c40d86590c9e0e541c9838902d22c3c0328d7d018a223a58fc54901f92c3e5708b018026001a570c65915b7193c22a41f18cea07c2449c0d9073619dc9a7889295931c0c98984e30e7d2a9e0c882cb0ad60424a26878294db25f4433c92310cd28c6381866c9127001c0d4801311250ed61da84549453196432789db0cd927c633a866c920f241c58f8b01023a2b22483c90716ca046466049db8cea115245fc39b0cd921d61d6845490630e6c38392de883b107441882f105e6385a418ce2505da38ca414c83110e910766ef8df905de378206cc41d0c9e0e241ca80d902ce00f432c864f072a0e4c22880c5114d10763278389072a03640b386590726030445f8829114e105c20e934b07260e0410c8659072a030440d8e211afa367c73c820314622b840228bb8905319641c983950182193c1c481671036114403288cb13b635f441489f093b737cc6be81411b9925d633f82c926d21bd2485c0a7103e206c665867f1721241e08d811716f922fe1c9838903f1073e17981ea81b31964327839507260e2401f803b018203640b481cf114f019440d8393071235f40fc888f905227c40258a289053011c0248ada839f193c01f865908a1036632c864f08a2232a053c8bf039e029c4148d80814f229c0e7881b1042029c59083890c9e0e540b4881d13b6207c48380d9111e1d0a06cc81b1042029c5908389039e193c1ca8169120e036445389db0cb2039ca1d8450920f207c40e80e301ca1d0a414c8a71036208432c8393072a073c0628a6d117e193c1c480a7164205a46b280a51b4a20a400884549053206c4108395039e193c1c480a71642059c01d8828914f206c410865907260e540e780c514da22fc3278389014e2c840b3816913b6232c6b28d81014a3694453803b175e00b455380d7000d22fe1c481cf0c9e0e5440d8821014e2c840b4881d1a4a207c69187190e36242a453c81b104219641c98395039e031453688a70712193c0538b2102d2232c40e8d25103e348c0ce8c5f0e3635946c080a51b4a193c0e78389072a206c41080a71642059c01d816913b64d3a453c065039e208440d933117f120ce0c7883290c3158c0c782cb019620ce0868a43029520ae0418d9e9053276c00341e589a61472056c38907021af418640ab8cf20efa054c71b058a09c2053c0a71052218440e881b104234942f3818f039e207c6918659072a0e4c0628a6d0156342c41587170e36317c0f29431008a2fe40ce80a919c62c3c07080ac8153073c40d88210cb20e4c1ca80c514da207469285e7031e029c414886110561c5c0f29431008e01940558d0b0caa02a49c641e59042206c0558d0b0cb20e4c1ca81cf018a29b44768861103a34942f386550c9e031c0f2852507420eb40328047095210ea415c8211036029c4148975103a349419285e710221f6a0f2c81b10420e541c78655018e044c55380c918be19641c981cf018a29b46718b0f03ca06740228bf8815b206c410865907260e540e780c514da19541c781131a7e00bc55340ab9036208432c8393072a073c0628a6d120e218440e8d250bce063c40f8d230c9e1c642b180ad286213e402383a1015502b6410881b0caa0e541c780c7019602b20f2c81b104219641c98395039e0314536881d1a4a0c942f3818f0caa0e3c0a78d35018e00bc056c113154d02a6637881b104219641c98395039e031453680a9075a019402392f51ae902a6637881b104219641c98395039e031453680a71052218440e8d25064a179c32a864f07fe02a402380ab88aa0192054c18f0caa193c1ca838f029e031c089851d0a4a15249808ceb01fd029e40e881b10423494192818f039e207c69188110cb219543278395072621344ad80a718be02a4553856b0596042c08480c70196) (ReplayFast.packedGroup 6 0x63c06582c70219215608683eb175e21525fcc72b0e7219b25f5c619101d2ece30f85549723300c9818c208d9b1b3433f875697130a9c131835501f5100e261824701851006200865308052e0625c85eb0cb91bce40c86f296ff207416c87310f252df60cb816896a308fc0fc4b2384e60e5a590c70f09c12bb619287d895b719043228450955315bc30e84b30cb929861d184a5087528a631f943d02f1277e0c783190236052a465c55f0211229600793ec90a7064c02385e5029d1bd61c38385097a019c0624365902a177c38f87da84371c1c1cf850b09bd0526165856b0c7e38f4084412d8072109206cc12d1036207400580d9006a2dfa096c81d10360e5432c839307120314538812d03f2206c40e8b8919e904b632c8adb01b20e5432c864f07260e240098b91006a00ec01e8167018a19643278451114d049622883ba81b3207440d881f1a4e277c05383950cb2193c32383930436003c0618a7114c2001c06c8ce506ca19f46cd80a51af622949f38039145239b206cca6101b2049400b8d8a824b005453040d98dea207440d89df0436003c0038a61014e19641c98395018629c42578193018e052406c881f1a4e204432a8647070231bc20388cb079e34542ae8aa90312049409680f3025e2c8c66687731a3e0c6442980a515b12aa633c8c6f0dea207440d89df0436003c0038a610cb20e4c1ca80c314e2036440f8d27014e2e0408182b510a602940408c2f03822ecc0db81b50cfe03846bd805d0781232e63781490dea206c40e865907260e540618a7101b2207c69389df1a0a0f5c07a85531702020c429cda51b361de46d346f5903a206c4ef821b001e001c530865907260e540618a7102922aa4017802d19ca2ecc37a81d917d62bb41e788cb038203ec9cd885295db19641c98395018603f4a07885399de03ac1d688a68deb206c40e865907260e540618a710326086c063881f1a4e15ac165810910a6248c4a38a61005a2ecc05384af046620441c781e30cf61bd2530c1491a722984637801b1a8d298606c8d65103a206c40f8d27014e0e4c1c78d5d0cfe1de45d98d6903c6154c530495d8592074a452c149103a206c4ef83d50a9205221b2c821103e37aa10dc81d10360e5432c83930436030c538421b8292207440d83950caa0e3c0898aa90436002c1b28d3f005a2ecc4528c6f25ea36c2452c0d91ba6207440d881f1a4e19543278393071e0e2461581e306460a3c631871d1a1e147c421c70d25dd0d9640e881b00860d946728395071e19540898aa90146052406c881f1a4e029c3278b511646032c687852507e62c844524365903620741ca838f0caa044c55480d9103e349c053802f108635944ae8d3e8437206c40e8395071e19540898aa901b2029c327838902d22bb459180cb0192343c63185250cf235f4022804717fe33d40ce83ad176650a45be41499036207432c8393072a030c5388655070205242028c6f0436084c70941498292206c40e865907260e540618a71103e349c0538ce50cfa0d946cd8d5d014a35ea1b2cbf90cf20d925fcc81b103a1964410881f0caa0ffc6728deb11b92bb66b88d3f014a36120a4c81d1036277c1ca8647070205245c081891057002c9f34149903a206c4ef8aed0012510457680c7103a206c4158b230086029c32c8393072a030c53884af0466208432786470922341404181491b2e045408c81171a3e33342e68d9308b61f0c3728da09773110c01c807295db207440d882b1646010c32c8393072a030c538881f1a4e029c32a838f02262aa40058aed0742210c6728405177200b45d98b211b7a007c6378db09773206c40e865907260e540618a7110562c8c5768655014e207c6938043071e044c55483a11086339420286710016208469f8b210d41210e2b584af0466064c33e802f016e0fb44218baf9192237a576c81b103a0e541c7865502262aa406c86590c9e0ffc2928ce51a1e00bc0658d3e9057036440e881b13be19543278baf170220ac003800d00122bb25d7c0d9103a206c4ef83950caa193c3238381031233bc9f39447001a2bb6035852515d920ae40d881d0cb20e4c1ca80c314e2191c01c8491105634125a8c81d1036277c1ca864f0712031c63c4b21903a206c59180cb0192343c63183ad033a01ea576c81b103a50cc67a4aa781961784448495d81b2207440d86550c9e0e84278895c8437196432383930702086a4aec5251a1d086e24b821b1197207440d8d05014e30bc364881d103634144108c2f0dd602146d04841928e0efe4918840876308cc25780b286cb207c46540d9877e19ec1b28717103a206c40f8d2710220e5432c8655071e044c5548aed154e0ec41ff80d90016206c40e8aa913be0e5432a864f07124f9c0b28b230196343c28e8549000e33bc07e43b1903a206c40f8d27072a0e3c1b2865502262aa42b582cb0e2e0efc33d88110f060644576895d12be24744ad897711da277c32c864f07260e241d081f107622c841d68cf516a205a40628b2314e2011c6be4b51814e129c40e881b13be20441ca864f0c8e0e2402193e702ca2c8c2f2863f086e10242e48d1f0b1e165c6f64b21903a206c4ef8aed0762204438b83bf0cf60e541c783650caa044c554881f1a4e2a9c33b864f0712343c1e080cb164605a402d8b0087630ec41d98b5095db)))) (q (q (ReplayFast.packedGroup 6 0x4e9e0ea81c4889311241e0539f84ca09429c9c4b527254e6e3f586ec9bc337841e95393848a4f829c6c29103914e1659184111bd7149c6f5538388224de4591537f842207129bbc48b07a54dbe19b87e8a6d313bc13592e4a6cb167459182ed11fe4cac9b0c88726bb0a440f6935983f60722989c45707a54c0e15581c8a5ff1c4c977c2ab04c54ba6155941ca5bf07ec0e252dd806e00341cc800693e30e6438289f0a5b30bb4969c25103d60994967c1ef037139b63bc892912a21d62733c6b91c7b0e6c6e44e33865207e2712c9211315385e1ec83d29c2719e41e04df984fe377a6f7c7550d0a1fac37786e49bdb19e400983c09bd7115c9ff4de7873620aa6f0c4570819377e389830504c1377699984cc9bb3004c0dc48e391c610326e9d3410999372638293609b8b00dc0a8813a9aa71674176841104a6349645088ea975f1c4c1304b238b3a1342576c00901e12b661cf92e890ab15a442a4975846225d2553c32f164529860c793c09307063c9df4977831e2b624b4c34327f104961cc8124829306440a44967873e4f624afc18f26dd254e2b28aa690c31784430494d831e4dda4a5c03f1a4925162b28bae81530c7c05448cb8322232a49ec5dd14c124d640a8aec9247205c6a94917903e501248ac2d52725232640f939e8f07205c3c14781902e1e023bec8170ef905360c7814c8297063c0a5414f831e053a3fbc8130fed1fe640987f88feb204c3fa40b1832602c23bfc8170efd1f5640a87d4816f064c05b40b3832602ca086c1910219041e0c8810682130644084410b8322042a3ebc8150fad1f6e40a87da8fb320543ec46f190321bc245cc8c9117121a646488689177248c48a4873924621ca450c8bb1141217645d885c909322ec424485b922e216a423c917108d23de4a288f691df2514477490f92be243a484c95f1211236e4af88da915f257c457491392ee244a476c97711d922de4bb88b69223260c4884933927a253242cc93d10b1211649e8844906f254c41b492f92d224d2492c9671295247e4b389328cbf24bc32f463f924a18fa48ec91f0c7d246e48e863e9233246c31f48c5923218fa1bbc8c506ed230e46183769b830e649694173831a05ca0bac18d02e905de0c68176816b064c05a4179831a05e263bc6ad18ed2fae40d8bea9b7b207c9d64bb9801a2ee2590c39f164102ae00980aa825b0e740964db186524faa1b2c31f06c92c3e0078b0e8763064c1d849df8bb6277a6d3c399284936961cc93de9b4315d49f44d9b87324e9a6cbc00f270933f63658cfc818b066c06240bf833602fa061c19b018505960cb8164877b0e641de40c1833603020b1c19702c505860cb816082cf065c0b34427873a109a37fc8210dfd1bf641086fc87770e641dd43c187320f0226ec39f09b9136e1cf84da9b271adc2074d8b90324b3a1dcc39907710f561cd83d487a70e6c1e944df873e137a270c39f09c1108e1ce842288570e7421541138332044a212c39d084910a61ce84288fd320743f44797903e1e5a407c81b101d1e5640f87948f27207c3c94791903e1e423c7c81f0f1d06260ca8188901b206c406480b9036202a404c81b1011201e40d88068fcf20743f347e5903a1f923f1c81d0fc5100e0cd84029b130cd49dd487d92be21f26c2c253113a07aa463c3770c7e4f144634d81802e3caa45ec8bd06ed35ee1bb88c9118d35d612981ed113b4e0c44e4d7182f6026a6b4c5831a8d0f5e1cd848b07ad322e35986b523e131de358920c927700ec6454499a6f21342249c65f25b224ea10ec4990c8a124a10bc21706fa0872638c6af1cd530063568c008d5320743548c770f3a31c244bc983112d359614882529207207c40d876f0522240a69cc019003a34e2681c58325ed335e40f881b014e340c33e8cd692df4bd470548e98f4e25bc4744d5d803a3682481c65f125e4c3448b8c87120533ee40f881b19f505a60bd800702d204da6a3c17b282934fe3568e789a6b160c170932a99f71c3c66ac2af0edd05a60b480fa969b2d340418a4099a71de43ac4b9390422e4c66a86830cfe334a66ac821103e33ec3408cd49a4b17042154d23903a206c2df87c492ab24f44aa496d927a25b25c9c821103e2e4a609c5c50f892dae96e935894bb2dac609808114b9347e35792fe9757207c40d80a71a3a19fc5d54d198b3e330268ac821103a029c68b879f1975344e2c184d09807208440d8c029a1f254c49d4d0b8d5a1fb41ca43b58cb2193c1da4d058fda1e9a4b5c6b30b421042412c583072b1e9c412896a82d3514c1ca864f071205a260ccd0318321b1c67d4cff8556040a67ac1fb25c533be22b8ceb83f61baa672c7a726ca1342671c17b020505a606b8168999b1b1c9714ca98d96208440d8ca50d8e32a24b8c2912619223644687a7117625c2650c52d184724b42684903920613425cfc6b525c52e76604879f18512e4e5ce8b9f0cfa2e4a600c7ed0d9d2e4640f881b1722308c3a7874d1801308e40d881f17221aa43a88c22991705ec050493992d224e2498c9310cbd321e3d187a101b1320673c845b1cad31e635b8a9498c720740328ca10f3a326a62fc6b726fd312e1ed83a697eb2f6c3cf8bf48d971b2c36480a6985f020c0428b36985709f49914c218b42303e35992f89807303c66b86c719a52ffe59a8a56975f) (q (ReplayFast.packedGroup 6 0x8b43788947085e395ca838e4307c624842ca948c99af1acc3cc86590c8e1b0435f8d1d1902123c6138cd69a3b1acc3cc838907020e6c9898c270822160c2cd866d1a3a39c438a8308aa631acc32f92fb1262209c54a8d1b08ae0f4c640548b8fda1d5268dc6b31042206c2068d9308ae321ca4586ea83e319f47358d1b03e2349e74088430fdf395c217c3df1ac107c61ec867d1cd655a40218d1b2a6208b440f881d1036349c35984ab0cb2193c3f787ed26361bc44998947085e33c4225956503e2138c3908e7c885f23c46968811127a1c8473e81f11c860f8c2178920aad3207c40e86590c9e11446be8cf10862541c7215531903e20744ee881b1a4e346cab48e810fda54c473c55698f321c3433695310d7d346e3cc881f103a193c3238e710b8e166c68d55319c4233be35989311256209c47295311042206c0f48cef0821559e4928926aacb0e6405555638d6e207440d87c50f8e160c170935291074bc44414cd98cfe3362ab0c6b71ae92eae327864709a6171a5d4c2ab038d2e3e35792f892172e3c4858c8717552e3e410881f103a2ea4643879d198a332433f8b8e9753207468a955f0cfe2ea43cf8b8aaabf207c40e8d1b0f3e32f2aaec4931801347640f881b1a3a321c6654ce18d662a5266fc81d1036324c670879f19bd556e410881b07260e0410a8213090a1b92aacc7790ea9348e3888d22aaaf1704aaac54909c1554e1ce864f0712170409b84df000e03945be55518d6207a2aa7c821103611f4372488d911a07b26eecddd0d85553627593deaa9713ac2655549910e23940f686cb08212e76410881d1739309640e8d150d8e30946035547a85e2462aa2c03b026a017c04c5543a8420ea2aa0d5330eb530963638c24aa7f4bec999840d099a54f621684e31bd954ee177930c983352443444c119822208440f881b183154e62cd84d0aa6f166c6114c298d8a30a2a9ac7790fda1d5e3ab953392aa4c6aa98cc8703d54c6698c824eaa57549c9ff4c258f3e3092602d52b180954be2a993feaa57208440d952b181954b62a983d4aa571b1460446c38d86197aa94c929125e1a22a93c0f9013d35969858d64aa4b080496d4e0f838a4bd4707552392862622a90c58305c21f22099c133000d309e3ce92f6982b1e7c9714c118d96208440f881b184e1b146164c039042206c60186cb18221b1460a551f85de3612a8ec3db2845546e371880eaa330b4c3ca55178326247448d882d109e02d41b7810caa2b058c0b3833101dd544e32586430af215cc9f755118bea0cac0b3550f8bd21732a86c0972a01542ea248188aa131c4ca6e550780260ef2a82c33503f1540e11d86fe842f085c10c8237038d54061af8188a9ff0b6c08954fd8aea15b41e851a78e22170c26f4f07a34e006478354fb814253e604d8239018953de00b8f38a9eb005c79a54f3802e3b929c6c1fb271953c622d840ca88f0bb4a2354ef8c46123aa76c3d907a953ae0c0820d014153a607d94e78ae6044aa72c7d7285e4f72a71c4e30b06137aa70c1d9038d537e34e874492e325c40e454dd84fa09829cfd39f0371536e293946ea9b319cc33654d78b8651baa6ac6250311534e00f920ea9a30e7c9f354cf873e5022a66c2d7059a062407d54cb865e08d41cb54c99f2a13c47f654c78f9e1f1c2f69484a98b1de434454c38e0a1cf43e654c1802e3c8aa5fc297037d52f614b824ea943004c33c94a1048a0ef4a5dc4bb27c152e62aa80fca17713ac85d53c58e2609dc9e254b7836e06d413281ef049e22740f454b584821bfaa59c5730aa952c600c8efaa95f005c79354ad802e3d22a55c3dd1dd552a625a83d2a94f07640e253afa75e1fe2a52c27f04bd528e2ce892b0cbe23949999384a943004c33c8701048a09040da549f802a3bf2a4ec01329375034a4cc88b113e4b62a4ac48b2929525e00592e6a92b0f4c38086e8a9271334a48c3d90a4e0f52a47cd6503915236989841080f71524a0583d5096601eaa45c1fb03d901ee1ea946f07ee51d203bc07b000201da23ac47528a552263e687c706ba2faaa43c7cf0f8a0cb43f4548586661fa2a41c2d30f250fd623a83f507a552062c184df09c60eaaa3fc50727ad51f62a483d4a8f7115ca0554798a0a137a6f7c7791bdd37861ec8de0a8ef007c74c54758b5a16dc32e54738f9a1fa41bc880ea8e3141c26e546f8e221382a36c6b928b907760ee946b8546071aa34c45b1529519e25a86fea8cb09943a15463882244fe9bc84ce9a27344c3e441db83b60712854d13f09de42a2a30c137032e056432e545f89de1332a2ec705107d4e0e2ce9382a8b74de420854598f261a82a2bcddd1115515616588c6a8a70fbc1e947cb87e60f4a3e4c7cb0cce1f22a28c0110775513e48084cca89b116c1e65447852e35d2a21c87306ed50f69e18986a87723dc48e543387e60f52a18c42d09c60f02a14c5710f25509600a8efaa83f0e64338866ca82f0f6427193d6a81f38943fc540d80264ccc97d859d1b26133c21684e31c255016a048494a7f70a440e581c6a7f30f9c77353ed8ef21c8a9f4c199032a03f29efcddd0cbd4f6601d93d182f602629e2c2fb04c10c0e495931b110e4c2c96c42fd85fa0c0a9e0c28503ae32329dfc26b049d376633c8dd886070c0c1cb53bb8bf60ce45be53b392b650bc3eb53ad8412) (ReplayFast.packedGroup 6 0x6746b0841d07c633026b0c6550c9e4f6a6aec389070253441864d39981e39aa5d5ce6b0d66345c1da842d1ce2004c1e0892b0cbe138c4729333082237ac26543e39cea39ac1c9838f07c60b84177890b2abe38c40f1930106462eaa1f1c6b312560f8c9b187a49a47149c9ab93fe9a3b34e472b4d179ac2006472b4d15876a1c2c6884ce1807635c266ac553056d333665f811716391a161778d74876b0ed47358e210d6e198440d88210d0a1b9422b86630dce07ecab18ccd001633547438ce126a616842cd8ce59be653447384ce18ce639d433182e105de242c71881a504c133561da86650c9e191c9f385cc999b1984410881b0d0a1b9c0fd86e508ae198c66695631c41333633c8c691d0e206c33088210d0a1b9422b8ce098d3390c2188d7c98530aac07d4685876a39ac33986771cea39e473e8685076a19e463881cb1c8630a4331881f103654a43bc8e810eda149c32f88d9289a395c4218c68993316742674c7198e239e264bd3c31235320670b83a8975b07ec0e29418974f13ac1d44b93a8f610425c3d53329151b0e985824e8d0b0ed433186790cee19cc7218e7d17261a1427184eb1ce2152426e46859cf20ed463886c30d0a249c33c8bad1c851a1633c8677264239e43398e75076a2e4c3428ba70cca196432383d90d020f4c5c38495012a001a361ce790cf219dc3398e75076a2e4c3428ba71c86207c40d8d0d174a1b0c3408d12974f39f47218663103e206c32a864f0cfe1de4740876d1086149c28d8e7109d637745d346858cee39f41da86790ce62e4c73c8e751c8631c4331881f10361a143bc8e810eda210c2938c69aa9a39c2342c6791c860ed473c8c710ce639d4493891f0d0a30a61f38d60972739d473586590caa191c24783fd19022e4a5ccc821103e20746768b990cfe33c260dc03702a201e2609c665000d0ed61da86611826553c73c4c139cae0ed473c881b0cc2208437284851a71240e06c8821103a30a460d452b8012054407843b58cc6207c40d92f51c1651141da89031d0e304c40d881d0cc619843e287c705c24b447388e811be64bd470585830c8e0e0498d890109a2149c63493ff0a5611fc3a98189261a33fc718452b81b2029c2c18d2d102224ac98d88571202134426785270a5214ac2ef93ff08260194253891902422e46a17893492070ed473889031be6325c71049038d8234fc1da8e710cc600fc5c88e3119321d544818e808eab1b0469f881f103a1fb44948931263603644a888a112021d5426884cd0e32321c2718e7d28ca094264cc6c11a7e1994331881f1036149c3b68e8118d21fb44948c3327fe001c49c84570d9e07ec0d381c4972300fc1da86651722149c67d93ff000e11fc6cf8ccd05563262666c663035e097a5c8c6631722207c40d8cd497231b0469f86631d021fb45c88263052255025c8c6470caa0ed473886c11a7e3a043f68b910aaa00fc33082e119ca38842c1842b1252115c23f89390d9e080c6cf4b919d021b041c98381125225443ad829119c608646cf8e2104062e42609c6630cc2207440d8c129933006c7054c978d62045440d864f0c8e0e241c087990b3e0bcc2e5830d1982333468a4c0384064b8a4a5c03f0b8210a246ed2f107550ed63308d230cca0e4c1c48381076a4d2c4a5940b061a19e446e841d180608646028d5d1cb130166548c049807198433286590c9e00f421380070016115246ec6790cc2348c1c08665076a252c1c4830d0cb2193c601941b007a0aac21380072ab611540319306876b198469186651a3a15242a58d17076a001c01f867911b90ed668e85490cc2152c68b8001192e134c214800b0769325e33c86611a46198c26f85c111bb19cc96688dd083a0e241c08309103e206c64c8c971c423a047438e310e9e1ad49864d1d8cee3472693c40707a93476332866309c21084003932109b9345e33c8d1d0cee345a68ec6611a46199433183890702098412f830d01f200fc2e09553026e001c03584289a2f199433186550c9e09f40d78525000e108426f4c038cc2348c332866307260e241c0934b1296502c10c830d04c219e4330934b0cb2195433981a507fa23746018e0e9a27234c1d44cfb99f631a2343c687125e24a2675c52d27bd273627183a88fdf1d344e641f18fde07c46758e869a230e6c9b94ceb87b239ac1e984571c4233ac0fd8d038d6e207440d89310cbe209c97d81ed2a421042677c81d103624c498d8827120207b4a9084d099d739ac4b783d907a6388435b845707aa149c40e881b03920a446758e310a9239c4986931b05c224046894ceb8522149c40f881d10360c8c3898e811a061f2412a87411cda39f266bc82703d91b8632c86470dc2025424a4c8580220ef2613c95913021fda5d5ce7d0ef23a02217c175105218fa0f8c1f110422074735842f1756345c2cd8c871ce23314693881d103e208469080a70f320e241c087790e9e39f464287070e8209541844bab903a207c41081f1085e348405387990c9e191c2e38c271d021de43a68e7d1a221c1c5d5873e984f193c32385c707b2207c40d88430e1a395c3b683db17565594721442f9cd607c40538e2107c71e743cf86b31042206c61389311256115c413954903da33ac73c41f19cd60f6433e81f11c4234b435984ab1022197c97d9531085a178c66b8e7919de))) (q (ReplayFast.packedGroup 6 0x228474083890702029c056870906120e3c3678e87103e206c7108e3105de1d5412981698ea2332a056ce871a7e029c333806507120e0473c80ad05c20c2418682590e1e00fc74080d91a1655742c18457085503660fd81c9283102b673e8e871cf205a436784c71a7e029c03283930702388417782f31c6237cc387803f1d0202b406c821518de39d43bc955d170e115c29393ff19f50366743838f01b239e436784c71a7e029c3338065076a208440f881b0caa193c61687190ef2557460f8e7508ae146c34f83ad084d05a673e881f10360e3c66580d90d9e131c7438d3f00ca195432787190e3605a46598c3d007e147c073882502750e3e3678e871a7e029c40f881d07120e0440887030e1e0c247108e311cfa0bbc43b8e211d0e029c408870f1c620bbc36787031cfa0e241c08309098e34fc032839d103e193c323838f0f3a4cdcaaf85cb265e00fc61c934f051d21de664881f10364c34498829111421dcc12885270e3a4f7a408ce7910223a1a367c0a71d0e1b3c738870d1cf220463f68e808d9f029c367870d1ce11b3e3678e71014e1c546378c328d9f1b3c73a838907020c240538e87103e206c73887071c4238c473e8e8105de1de466546cf814e1c547384415999a2dea191c11915fd0ba6135800f1b99029e032839d076a029c172c6bb0cd905a66f98e871036193c3238e710b963462053c6cf014e02b60fd93032831029e36784151cf23a1c71086b51a5a206c4088393070202b417082e905ca098c14882ab042a382c60880a712061e7c60e84a112ea21da056c6cf082a39e47438e210d6a25c41918e810fda22342c183b500ca0e74336839307020aac13181c9015a086401f816892e30ed4032839d0cda39e41c98381042a382c60280ad12764c9a367c4151cf238847438389070238c418482ef195238847438e3109270bbc5cf44159cf23a1c71086b507120e0420a8e3106120bbc24986cf03f625c2367c4570d9d196632c8c0a8d9f388474382ef0d6a207c40d81ed1aea221414889390ede30047404659981a1e7460344939cf201941ce83b5103a206c1c98381042a50646068c0b0f3a19b420f8c24882b115c7438e210d6a1054249941925b5124e9808e7d1cf2388435a881f103631bc1918e751d021fb43bc8bfd2a6a55741488bad033a097a20ad3011cfa115c73c8e871c421ad45c98415092631bc1918e751d0254d49c6955c892739e47438e210d6a506432c84930d9d196674386b5182910566be8065076a0e7433684151cf2207432c839301b21fb4740832326b6382ca0c801f182e395c024847f018228ba5c9c06512830e7401c8940929f4ccc4a7490399fa240a5b6c2ef261d029e5ce80a6961711fc2154ad98b064ce2564c4ef26592ab6309834f27e525be1a787f89217184c1a788c6914f09ac98c489b8522149c9b4484396162db408b8c9a8e7f170c09b46cb955a2cc408d8b2c83e3134c2e44075876220b4432406592de0ed40328e871a2e01d473887111a2207c468b82ab15b107c67188e6b076a345c0328e8700ea39c43888e211a2239e463881f10b06170c6f982ed2a9251ec9aa889b03f6523a0f8c3b500ca3a1c03a8e710e22345c1cd92e10cd901d60328e871a2e39ac03a93011c4239f44b781f10a4e4ffc22b82ab26b2340a03ac4c700ea3a040328e871a2e0e6c73583b5103e207432a864f070238c43658e7d0e0a399c39f8d570e8231c4271851d04ca3884009949d1be6210c2668905114252f41278e0b05220724a0482169087345c1cd86590c8e149ca0293fe8d9701d474080651d0e345c73586cb0a4e4ffc1ea845707b225bc6378e750ef2388435b8d03125207ec49781c50dc3072c34446cb92de07c603a8e811cd60ed46378e7503e21de436589290d6e3882365c92f12a21a249fd875880eb01947438d171cd6207c40d88431a2a1c2c7388c711cf21db471085270dc238c403a8e7d0cbe4f7c67784eb0d9654fc72146e19a2e210c73880651d0e1c2c710881b103e1db42938d1518e20c8ca0c8cee8d53002ca68441d859615ac3c086f312862582032c06518de25ba032c0651c41095e00981b480eb0ed440f881d1591019673580750b36321c2d086b3083a24ac44381eb00ca003467240659cea01d432c864f08a20ed40328393018a0e240fc838f002606e40da83c103c6095c45380e716f9095e1c9838903f20ed40dc8e6b0816321c2c187991a2e0e6c40f881d07021e74485830904aa095c3548007039219b43708d00921720749988a508d530e4c1c481f9076a06e43cc8d1707360e04184825504ae001c19181c90cda3a04370874f0d5101961c9838903f2321c2c18799076a207c40e838f07020194631879d06122e64678801303c606e419182551d021d3c636441d80ea39ac3598821103a1964327844b083a31a4032879d19da24ac54a888711ca1b1468d8e78883b01d473585a10b36002c67240759cd61acc3cc8d170c9e191c03a85c7125623945c940759cd61acc97c8e6b0d6601d47388e6b1a2e24ac32f88e507c74ccc208845726724ffa03ace750f3239ac03a8c69076a07c40058d5d1bae337a03ac3930cb20ed469c842d00ea03141c48bab0c9e004c1e0850916fa0f8c4534075876a34e42168bab1cea1e6440d864f071200341e085091aba242ca68816500ea) (q (ReplayFast.packedGroup 6 0x319465e8c3529ca32ec25794f10f2a506c3a5876519564dc465a85591c4953c633d869d0de6324c4a385691241539632d839129971a649f041798ca20e1c3cc87e7032a065c4838415293a2be465f832516ba184c1a7819b1496204c32d83910d821bfc65d86c7046612bc32c81991532066c525819516ba062c1c8837f042a086403e817918ca07045c5802d058e510e05a882d118505e615e944302f152a62a982b5020110560ca81970f461e7c20a549d832a065c3ce832386462d8aa23c201288d523e296945e91d31abc17885a112d61fb447448e388b64f5c1e083d9085a238ca26548d9cf2079aa45c2f904c1349ea0c8d26a8eb0b5c07094658af2044aa31c5ef02cd5186405946d101d51162ad86090c7d506e16c87370f2d144e11f80c48a1b143428981e6a8330f5425993fea80b10a4258842a9b4f19e42848da6a7f7138c07853f380025042026c04d01a14fc6313880aa7cb1ac432f4d178bd6559425c8d16a7c7199c2704449801a11229edc44308494f5635e948698530d440dc8c2919192ff61f893d68c9f12c4388864f0e2251bc5fe84dea75313ec6cd539389da133a27fc4ff0a72136a9adc6bb08554d660ec86a2a6af196c328844b0336065c005807299ab0e340ca837f033203ec66a80fca69b1ff43724e4389d6390caa5534b832a066415a80faa5fb066c0ca847f01352c7e0ca8199163d35ce3c287409adb364c35b92fc9527052c0ba8e3710bd009e0058026951b213c4604a878e5a053a0f2c1e501f92a0619287d693c71c2412f402793c600040cd8195033203ec5408d731a6200540138d6d1422070404c4a8193c6008469849e3833606540cc89e3150235cc9a6934b15262a340e08a87004634c29a6c19503324d5a9a5c001033606549a641e58cae19440f24d73a69635ca9abc29101f54d4e3de880ca69b07ec04080991ad94d2e00b8d30a67f0f9c1ed8d549a7312dc69c533985aa0b340e3493787ce1de41d489370d114cde13e88a483e317a430a81f0a663167c268532f841a0c1a993c03b02f6351c990c1350bde2df2989c25f064e098a981c38b07060b340fc81b0a6031abca7852f5846612bc3794df7859615ac0858df701694b46040834b02f14b3e16782370382078a966c2cb0efd485600d949e9d0f1c5490a826306aa06242a28e86a42b1c541ad80f903123a1e30d84e09d03167c2674e7d8392071c12f826306a608dc16a827b01b139e62ba856d07a939d62a093fe9ce31dd43b7853b0f2d39ae320864d092939660fa81f701b1395e2668e43a67e0ea2718c35d0c3e1dac407493791a624da68ac03d08fe109a055c39b079e3454a8385f1015538869ff86e90dd61ae44ba4e138e0252a49f04e0f87a64ffc2b784069c171aec24284269be715c43c74deb856207226eec4bb2a05375e0e38359059a01926e6c679036d367e1b18627031135f62f687e69ae312dc0624d61834607126aec4b9275211526abc1d905a6071a69fc677146134e611c808f018134b62bd8577015531b61b08c6c9a3b1f243e787050fd1346e1ae880a9a331b9411dc6ed04764f8268bc61503ce15bc2b680aa9a2b0e3c30e80ab0ada079a688c0130cf2384c21495070aea185c2f484b303cd342e1e993ff186718546194d0388620e9a67ec6212a0133ee2cd946299e3551c3eb4cef8b36133a676c5f916f9035642480d499cb17d45be4cdf83720b540da4ccb87ce0e9a660c85d11d532ce10881c89953488c1ee9214993717c40f3481185122042643c1b5065e06da229c55301fd113e229864d089d31c619881b898df188c40648af915e2302636c6232a3531a616d80fa98c70cdc06c4c3d8b7e51ba61cc4dd2a1e1382619c56f072530b622083f103cd30a61678c24843b189410e8495096603e41ea4c25847a0ca406c4c1f8b421e9a60ec4f10751305e0ec86a4982b06540cc8c289823146c587851c981b0c2409a4c0b8e2a1372602c019003e3bfa5fec56d175b18740f34bab8d6a54ea5cfc6e70dda4e4c0e24b9d8b7e10a25ccc71304bd2e4e01e86bd08512e063b2948295ab15c43ca4aa98c6618ec31e879f06865392553c54b0e1a1372464c2dd1191290e19e82b927b928be162871b0efd27ae11686f092eb187c1ae876b10150136010804c92e315fc16f8112922b2454023804b1435245656a804913d5240e12380c490ef15bc2be80fe904b1b5437f4821a7c21bfc40fc7e70d722076a2e87e890374ec4a17826f05e21f5a408c15b0eab0024074472d94860422367c57f0f2d197633981b28cab1cb4199866d0d721f9a327c5eb0be2137a323c07900e608fc061406580ca532a03dc06500f50ed60329460872f0194a3a42fd80ca0bf21c9c06517010e3e0328aa887130194553438180ca4f8a188c06527c90c3e032891485d301949f8425980ca4f520f3c0650cb903660328396815b0c3c1bc8310814f14b41e6406580ca02b471882591cf24b4405383810e0a39f471083b5263624ac986930b110e0a4412880d904ca0ba496781e680cb02b47188e21014e019440e881b05c20bb43e485c51be50966053934d00ca1af412c4381815a019405386bd103a206c1c483810f8a1f1c2e28306815b019405386bd073a0ed49be40a780ca029c33380ad26960966242954f1a3902b673c80a7015a1c0c7438d3f1262) (ReplayFast.packedGroup 6 0x62c32d839110260d0c2cc8d7b06ee05044c683bf016e18b425787f916ee1b0437f4317832a081408b819b140626ac3cd81790316065c1c386510fa60c5c1b382bd05960b0c5a58b79167e53945bb84af12ca241c3f9874b0eca2dd430587f7131624843f789a78e621fa23f9c195032e045c4d58965120e066c50184af0632195c1c6818b16fe1e54a4187ef16f61f2433d87171d121f5c4bd897d128624843f992f492cb195c324838d06fe1d8c3ca946129050c5e1028117032a26ac0bc8197062e0cfc19e8343166e2d2c48381c112ca269c36f89ef0c920e341bf880b056e1c4c3e649ef8ffa3a124d3c39106fe08524b2c3870ca21f9c3f487ab1b91252632d83910db21bfa18bc205022e1f4c0cd8195140605e40c58197070e196c3288391062e08941198b3716ee209437f88f90d821b6c36c8b6916e2241c68e84ad0c1e1f9c3fc87ef1c4923063eb8b7a862f081408b8195062e2cfc3cd819b1406062c3e983191182213c6bd897f070e19444a487e90e7a25845b943178316081408b87d306322304427879b01920c5c0864961819600840864949840a045c0bc81950fde24d45bd48f98cb60e4434d93e0917b00bc2568897821a210e0a080b68fa7065440c881716ee53945bc4317840a065408b879b0336008450142058f36066c0ca818b032e0e1c3288199158227bc1a08205163a1fa438b83170e621cbc57380ed162a0c5416180cd0aca34ac2cc8acf29ca2c6411988c1272e09c22ccc02d045e2a3408643178ca20e1c0cb8205163a1f9c3f48705032a2b041a089a70f36196c1c88b1b059615ac18b93e1163216643d587d3062a2b9c39d866c8fa7065c0cd89ef095e08cc2b582cb102e1c5c324818b06fe35ec4b28949259a1d2c40786c10de11e861e784048b33065c0cd89ef0722196c1028b1d0f362c6c165856b062e4f8458c8233102e19441c387e70fd21c140ca8ac1068205e40c587cf120e1aac35e86131c3e0b8c6bd898d0ff21b1497b8e68862f065c58d88170ca20e1c3f387e90e2e06545608341033627bc4d3818b0cb60e4433d946d0cde1e0c37f8965163208cc6bd8317062a2b5c573819d0d410b9e324837f0f5621aca304205832a065c5608341033627bc3cd865b0fa20c6c1738b1b0b321f243d0867b040a08ac112823315ae2b7c58c86d9296908163e887c90ad60b2c40a8197033627bc0ca8ac10c92062c1bf8d7b117a259447c8949112e1e043a5880f0d822a149b58b190dae1b645898adf0c22020c236801f04091e863e882cb0ad616643e48815032e066c4f786490316196c1c8837f27c22c6411984af1af625943d0878126d61d2c360880e8f4325fc0cb83910cb64f8458c87d102f20654328867d160e1f543ec87790e32178c73f8b1510861c2c1d6939d0f9916660bc8e848b1b1c3c131876b16410b9e3e8817905ce0dae3e48e8485cf1f4432b8649071a0dfc173880f10161e4c35c87050f990b9e0ca819906d505e6324819506fe06643cc817910160b9c1b5c7630ec20402173c1790ca20e1c3cc87e7032a065c173836b023a046c3d08ac686d71e64324837f10161d2c406819b032e29fc1b5858d12c204644f484af09462bec36b8af28b1b10542b582cb0ca20e1c3cc87e7064620542cc858d0336062c0cb865b07221964490867b12c64f843bf87d3118e29dc08c89e904662bea53bc19b032a27ec1198b5e86d71e6420a864906fe2034360880b0e9629dc1b54a7f832a065c5b0811915f90c8e0ca8197064529de0cd819712c204641a589e915ba12bc36c8afa92c3066c0ca89fb095e128c5af86d716ad10560ca8197033229dc08c8a7e86d70da41b585990b1a06540c581970cb60e442b58659124219ec4a393e10de22d7c08c8afa85cf1e64324837f02f220343608651070e1f9c0cd81950316196c1c88199082a4f8465a82e716ba292c65f8a99197a32ec40a8325059615ac11984af12c226fca138d7b02da0bae1d8814102110b9e0cd819503160b9c175879b022e2de45bd8a0317ea2dda65ac19b0316065c0cc8af9163a2c6c4f78a7b16320b9c1758bf5902a0b2c11984af1af625864a486f0882b1e64324837f02f2202c3a5880d0ca20e1c3f3867b12c21052542c6c10336065c4f792f509462c6436b8b1292c30bcc70f47ef822e179c5bd479b832a065c0cc8a85022e29ea32cc817059615ac64b8780882b1b040cd81950316065c0cc8b5d149632fc57c8a99197a20542f382cb0ad61e044b0896312864bd465d86d719461844251892082f319441c387990fce066c0ca818b032e196c1c88199120e204c20a949d16ba292c65f8af91532184c2f381790f3608ac119822f044a2fd465d8b8b0cb252d49f086990d361b6c65e8c93194615ac01784ad01062474a8b882d028202c23cdc19715f219441c387990fce32fc2f38325032a2d74309834f03322a640cd8a4b1026062c32d839129e20ddc6bd898d26e21d2ca908cbb27c21e6c65e8697192612b42b488c68f37065c57c8651070e1e643f38cbf0bce1e6c0ca8b5d0c26066454c819b1496204c0c5874d0ad632d449084ad0946324c3f78ca3079e3952a90c18b1af625240cc8a990336292c32b838d095e4bd4463867b0ad61e5465e54f1832a2d74309834f03322a640cd8a4b1026195c1c6818b058e0af416582c31716))))) (q (q (q (ReplayFast.packedGroup 6 0x18043028b5b0fe6241a173c19502da26a40bc8197070e196c32883911032204c40a8d2f16be241c5b193e105ce1fa20e8c19502da065c55a89a90286105432b838d0aca157c2b48b5916b62d4c3f9890702e229dc19081d10f2a1e5ca0d87650e5e2ce45a28323063e0324161834912bd07460b88a77032a2d7c18c819b13f60e441bf867b0d3a2c9401682c7016e20f41df887d128e074437981bb0d821b1c10a8b32864306540cd89fb032e2ad432d86510086011c43a8b5482e3196c1c88170863306540cd89fb0cb60e4425784ad16be2d4c0b8c69727c105be0a18195032e05b455a85db0316248431f897d284e050c0ca819702da2ad42ed841502f20e1c328816f0e2e1fa449a832282df06540cd89fb032e2ad41c3865115022d8c3f4872f0e622d6459c82c312c105b60a18415033606540c58197070e19440cc81190c0e27a40b68907102605c457d84af06321f9c3f48d1d0e2e1af40b78a7f0e5e1cc457a8ae301da17542b280cd123236fc9dc859d09ed05be328838706321f9c0b68d1d0d7a19843f487170336065c0a1811913d205c457d84af032a241c4098607082a196c165856b0cfe162c33e8aef0642065c0a1811902e22bec303819502da241c409819b13d212bc328838706321f9c68e84150ad6387c3558179031624844c5893102de209c36381ec8b17062c73287830b16325a33fc7770336065c4f48afb095e062c32d86510cf61a7c3c1896312420c862eb85d515e24bac57a431982da05e41b54317870e194435c8d1c82e3065c0b68143023226840bc865b07221bfc9f0814506d505b60cd8197028604644f481950cb60e440b68afb0dfe252436b8add013e02046ce416d832e050c08c89a1032a06640b68171063229fa0b8c19b032e04644f48add095e20643038415031615ac0b888c51c6e4b420b8c197070e19442ec8aff062e1f9a0b6c16d02860464324819706fe05c4407880d0e960c8453f867f0bb22bfc18bc7ab062d19fe0a184150ad60b2c0cd8197023227a42578233103205b4303818b070e194432c88c7124219fc4b18acb0efe1c5c3f4832315a60c7c0ce8ae28643065c08c89a1032a066418cc9650fe604020b8c19b032e04644f484af10322684303841503161b0436f86e315e6020c18b817114fe1fcc57b855f145105c62b58170862f065c4d083870ca217642ea8aff15ea08165fc87e882e3066c0cb89e9095e08cc40c86570316196c49088c5128e23d4379846d0cf619f41e1840515dd05b60cd8197028604644f489a1082a06541b4834f02da0d2c1a3890715ba2bac4a4896515f629fc25780211bed050e0ca8197040a2d740a18cbb02e20d3c1a589071292301a0b8c197040a2be40ca8b5d1386196c1c8814319761bfc9f08145199a0c942f386c103322a6418b8cbd0ad60b2c18c819b149605e40c58171120e184c3fc898b131a24846bd84a3044a328c36d8c0682e3196c1c886ff0336292c0ca8b5d0316252436b8c071946089430884a3118d05be309896e828f4ecc3c14145870e194440f41438332081454c8317197a15ac1658319032e2be40cd8a4b032a2d740c583870ca208cc2578171199a1f9c3f4816f028a0c741908143028e30d45ed8dfd005a06745c5416f9386066454c819b149606545ae8197069e05b41a58347120e37dc6038c6505ce00b49678b8a828b05bc2578233118e0ddc0a282eba89604220b7c23302dd05c6119856b05960c943cd816f82e205bc1bb83bf28960baa3cdc3250bce12bc119856b0596231c31f816d137e0ec40a08148862f0c6410289c303322a640cb8af90336292c0ca8b5d02f2195c1c6818b070e19444218317058e0af41618b8b18ca30d4a7289651976241c25786130f361fa43c988c9199a1d2c64985e70ad22ab23cdc1991532065c57c819516ba062c38b87370e6232ac66685e10aca33c218cc205138606545ae8179032e0e1c32d86510722206440988151a5e32ec4838ccd0f5620749f04317840a2304421831703322a640cb8af90336292c0ca8b5d02f2062c1c3865106ee4f74a25942f0f362e2c016894519560c643f48ccd0bce24d23cdc2051182210c18b81790f3523064e1819516ba065c1a78347120e25946324843832e081457c819516ba0e1c328831d064a30d44d38ccc8f37066454c819715f2066c525819516ba195c0c5837727ba512ca1783671926232418c8cab0aca032c0844367a8960efc2b488bc86331c5c3978ccd0bce1f5a18bc19b149608bc1198b8b29ca32ea102c179033606540c581970f36081408b83191356280c18b862b0c7618cc2b2855f0ad215ac5b98b7516d22de41b387f3120e210c4608d7b045e08cc59388f916ed230632b8195058e0b0c5938b3f0e6e2322421c657071a06544c6897f0fee1d2c3c987170e5e23023f9c6570c920e341bf87ef8ec21e543e9d4610f250d9e0ca89ab032e0cf41a18b4b12ca241a18bc195040a045c0cd8a0313560c643cd81790316065c18b8b27005a08bc1638367120e1f4c5bb8819095e1fbc19e8b4b12ca2de433f87f3016e20f443e895c8fe70b1c117802d02820434428887f12b91fbe163822f005a0ddc2cc83bf10851f4e0cd81951406062c32d83910dfe1b5c4a48b71013e2cdc2518c2f067e34a4a2143678f360b1c0cd8195022e280c117802d0632) (ReplayFast.packedGroup 6 0x1efc30c880c8bab1f0c184459985961e022cbd52d092d13de3d184f68b1750d408541d3923223b421c402d845e00b416388c310fe074a27bc3430fed126608b8ae686d700e421443678d625492191c6ad2ab90c86386854b09c10c66386854709c10c5e242935a85cf08cc37842e38ad65152102c7ed0eb5050e0ca81970272050c6f841d1805e2f620c5c07f1b0d05e6163859882e319bc3c2869e82df1264207416d8b364be20a2c2cb0ad650020a1c657071a066c0ca818b032e0e1c328819902f2050c0b6811d023629cc4f281451586206411984af02de05c436081d1120e0c5c1a187e70ff22b1c4c289891302176418d942f128623143eb86f30ad61c5c33d8797158907460b886c102de065c0a1816d023a066c0ca811b13ca051456184af1032266c0c583870ca2074410292f5128e24842ec85d5158e2af43f387e90f562fe2102c14302da047408d817102de065c0ca8145158605e44f7867b03a2065c0cd819513ca12bc1198819033229cc32b838d0f2a2b14165867d156e08140cb819b032a27940cc802114e508160cb819b032a27940cc8a730316196c328810b10a2213c416891b016e175c2ea8043157221d455e417182f20e1c32881710fd20dac0cb814302da04740ca811b0ca20e1c3f48ac7063617640b7819b13ca051456184af103205e40c581d1123250bc3ec41d1832e06544cd819914e6157c2b58abf0fe62b120b8c16f032e050c0b6811d0336065408d89e5028a2b0c25782331032266c0cc8a7302f2062c38b8171158e176418d87d712fa24842b2855f0ad62af455f8ac50e6e1fcc558890705862aa20b8c16f032e050c0b6811d0336065408d89e5028a2b0c25782331032266c0cc8a7303160e1c32887e70e0a05c4398873d0e762b1455e866d059615ac2ea87ab1242241c1a1837705c6387a0b8c651070e1f9c0b78197028605b408e819b032a046c4f28145158608cc40c819914e605e40c5865b07220dfc5588315058605c44838d1d06861af41bb8d7b077e26343fc86c7155e086403e83b1008611440fc8ab900921b2a0b8c197032a2ac432883870fce266c0cc8a730f562fe455e80ed019a372a0b7c14302da04740cb81950236266c0cc8a730c920e1c328837f0c0218142cb85930c062afc4838abb02de203c406876b0ece0d9c55986bd0cda1f343f487390e762af455880ed04ba03341268db282df065c0a1816d023604740ca899b070e19440b7831b062a2b1c55887e90e7619520b7c16d0286047408d8195032e1814483860315761b8c557833f0dba1b040cc8a731336180455f87f3158a0b2c0cd89e5028a2b0c257823302f2062c9b5867d156e0f3c10289751cbe072400f8e14828b050c0b6811b023a06540cb865b07221bfc0a286050c06241c36b8aba828b050c0b6811d023607440b78195032e266c32d83910dfe4f840a28ac70636176440a867b033627940cc8a7302f2195c1c6818b124218fc48d897d1102509c46d87d70e2e05c455b802f07da0e841738ac50f2635ac3fe87c885cf1c5c0ca8199032e29cc32b865105961c64086942d157905c60ca81970cb60e449f0867b033627940cc8a7302e223e45628aab005a08bc4ae41d1832a06640cb8a730ad215ac55b8171158905be0b681950286047408d81971336196c1c886ff27c20514563831b102a1b040cd89e5033229cc0bc818b0c5a128c2568abb156e074436d8171120e2abc5628343044a0b2c9d7416d828605e40cd81950316065c1c3865b0ca20e4420a816d13522ad44fd82e702de29fc16583190c5a12bc2518b5f16ae1bfc0e886db10421b044838b3306460d341128325275d0c660a1841502de29fc2b582cb05ce06540cb816d156a176c0cd89fb02f2062c32d83910632241c30289210c7e262c4df942706421bfc36087f906d222f427b8b53005a23e45924321828610540b78a7f0ad6062c0ca819702da2ad42ed82e70632241c30286968633050c20a816f14fe15ac16582e7032a065c0b68ab50bb6066c4fd818b0cb60e4418c863f06421bfc2c5432185ce050c20a816f14fe15ac0ca819702da2ad42ed818b063218fca1389bf1242258c165819b13f626a432d83910cfe2d5c3bf93e1129219ec0a28b330f060c8c11280850e3222f40598b5906422d4a3bfc19502da0b9c0a1841502de29fc2b58197156a176c0c583190d2f18fc165819b0b1627ea33fc2e7028610540b78a7f0ad606540cb816d156a176c0c583190c7e0b2c0cd89fb03a2162e53b802109ef509c4df88968633050c0b78a7f032a065c0b68ab50bb626a420a81790c02165c2c9860316b62d5c0e88b5f063213dc36e858b1d0a08163fe82048b1706541e7847d16a619f473242058cae19241c386510aaa1c443e6820509bd13de2b58195032e2ad44d48649070e19441bf880f101a1d2c3b383670d7a1f3433687e90e761c5c39c8b39259a2d64064942a86cf192432d848f0a8e398a18cc16d032a050c3018b5703a229dc3008b5b082a05bc53f856b0596066c4fd8197156a26a432483870cb619441bf867b0632203c406874b0ece1e044b1836716a60f3ca7786bd10d61fa43e643198cf605b40ca8b5f0286065c55a85db033627ec4d481790d82051497a8323172224fa0e8c65b07221b5c37f416f85ce06540b689a90286065c18c81d102de)) (q (ReplayFast.packedGroup 6 0x6c82955478c3e203256ccad90849550623f93feaa77138ca9d553f80364282a9dc7770e89255698d8955040954d632686450972172c21255318e0654c2a99c6bd272954c63c28744aa4b13442c18424a94b23fca528904aa431c4c9b9551b8b42103aa85c0171e2540b6780801520591fce3a287f30e814df635e937ca9bb0764a6e4dd7a94e07640db8dd70369541e99c8064a9e30d5c40754e58bee1152710c48b0422388465954dd836e06d464381c7038a4ce411a81f906b24d5c72c44458d7a1112546c6bb1519529644388a125b1527600d9048a71b226449293eca6cb154c1eb53558cc6154c3b84c6f86c21b8c6374a038d6e0bb42ce93650a4e4ffc22b8a03271a4d52a4ac11b01a9524e00a8ed4a58b19dc9624cd785da4c3449881bd19ad520e193828ea8e31ac495754618ce619849d68211292951563578930a88b13c48615443891211dc0f354358a9a50b624493fe97b32f6432f4e159c2a094aa15c6af0d6e481aa0dc59d08224de49c95401890e4ffa9f8c5c508512e2e55b83d6888b2e2c2dd85b108894f6e17692d4971710ac5c58428a023006c80849179186245a9d9c90511aa2e729d7c4ed17592b9e27692cd07b22b9a9c5d38b10a54ea610181eca73b50ec233538785e247aa9bac3f726bb14ec1ea49179a2a11fc48b534d89de133a994c0191e494c0e0c689208e0319e492d46f9929208ec37c8700a5fb231447a846aa5d7007482d52d18cee4ac2966c4ed2a854aae1e383a69647167432f92f726660f2c59152158cee482289fd3c30b3141d633992aaa01713ac64c4f9b87ba3d62744c6791fad3a1633c92169cff17e40b14e7584222e7a70fc4ed1c3d39a627684eb220d22ee45d897c9cc713b42758f9a9cbf13bc98f4e1f89d6432a70ac12310b6227a5adc26b16b537f61488cb29be3006477b4de183c606c26dfc5c5085536ce00c8ed49b0f00647b34d6b802e3d026a9c0a10c36172a697c0191e1934b68ee914105da4872695d1d90d6249aa694c80b173d347699484d09a2f00647bc4d1185da07aa666c6611a3131de63b92c70d6a481a65fc3db1e5132f600c8f3c996b00647574cab856a071a069c26b01a5328e1ee8c1c992f13c495e4c938c8219342474c698d6247ea632c01f236930d62788bd6985f4a4435891e4985b0ab43b8423b8cc21ff411d8948985313ac27690f0983716745644c178ada1472603c6172a1d2fd62168bd697b3234c97d8de1074d2eb64699333173b524c1d44b9182a203aa222c039088a079c2378426971711ec22242d985b21e5a5c3d421103d2e0635a892696ff04fc0904b7b8412070a559c59d1565238e0c688e296f30abca0e4b778afa101a5bac0191d692dce225807896d30d4406c4445887e111259fc47b1ce92a1653f8a8496732c9c1da4ae386a22cda558c66316d1126657184991562046c59f4499823a1262571cae3186a046459c4b718c9a39ac7074b698a6e39e426e4b6385da2d76498930d104e4d725adc2ed04a12d5e215940517592d2e1518c69038d2d169c38307166f0d4c0e44b338c82190c2924b278c9a194c2924b25a0ea1de48374b218d5a426258cc4dd1632138258ec01920e12c6e0cc819701d12c662f48524962714dc1fb83d4960f0d844064aff8cc6198419c82e90f8d2bf62f687e295f70f741ed8eb695ef1674176933495eb16742074af3855a097a578c6910ee12bbe29b83d495d70f741d44ae7956e0f5256fc3f70a7a0f5256ec01f20e12b5e28d857901d12b4e2f485f108512b3e35b841095970a5c9954ac7a0f61adc81e4ac588fa4ffa561c47d28152b0600c8ea88a47197c4698ab70a45245e685842a8c9f16fc48b864f08552afe2f481e69577005c75e4ab987b2550a55bc52727bd2ad622b952e8a4753b41d445218a46192c2904ab3a27e103a557c3db2a852ab684c86b320f52aae2cd86b326592aa623e952e888b11140f34a998b96050a546c47d07a64ffc2138c3308552a1680584f121112a062b983d094ff13ac276901092174cb45eb8583085a10a2171c19105c5238e409890a90371abc471431b8636206a53bc6ad170d00b60c9802c828b06440a24179832605e2525c18d1559290e1ce950a911b1ad444643b5806e0ed2501c6b71aa521560c8885492d318144b44659832219624f7c49f288927a61cc8d1693cb19dc61440ab8cf202aa4e1c315148526ae1f78c2c935334442134149902e05224d3c70728e10b9e11982e68d93089c36445d5865217524cdc2cf260525be35c93948e630b7439845998ad616624b2c5e71501258633a80110a324f5a4afc71509c1257600e921492931ae49a6494587f64ea249fc009183524d601c93da904b08d441249178d7a2e72483c673182d240e385937491f31c54a6e48c986c2546a32ac3570ca9230e01e92fc91830d8c9f848bd8af62322367c2df0d9d225e1cc8d2c910315c45c0487f8986240a43ec57d29fd212e38a8262908719e4a8348418e2a0982410c7092949207e1f383a8903b12dc06047f3866e1f9e2f987e68f3719dc14581b28eff4ce412f45d18cea147a173c4af0166210417345cf8ba219042e7476b856a07223adc70f055e097a39dc7090e891cde2b3867d0f011cc62bb89168de3089c37946c98d921bca34bc23706b20704109467f82160a6c456884a8cab) (q (ReplayFast.packedGroup 6 0xd40fc565d861a17340a154378c92194401b9436aae30e1c1c8866d03f219e49ab54378b92596299fc0030cd92ebe1708bae9ca3134c0a14e29860e55c26b3c6570c9206540cc839b073e03ec07e82b50aa901b603694369ab700747144bff801e0a3458d4087833606540434a5d8cae0e343cb819b032a34dc6ad8d671ac61de452e4b35890a08521dac1430cae19240ca83870cb60dfc1da4a2da67e356c1ee8e50876b0ed41864087966a2ffc516808713f92ffe0cd819517fd596e324819b032a196c04c809b0422123ab2cc6570c9206541c3865b06fe050c1da8306acaf0c1c0a147c18f82195c3248195032e0e1c1bf8199117e3054183873f269652e2b2ad65308922ff40f356538a1e14540f348b391661e02b28c70f04bd593e16e964d847a078a16cc897117a0fcc16c8dccac9705ac08f564986ae0c32b23c3f303c559160eb81c698c7004c6e681b903aa318ab21c8970f291f9600786730fc95906b1b81c906be036239dc27f0cee1ceab1fc43125e558f62bc81008fcb1f94452563b802637343f2cc25037116b63f287e90b5a17ccafe56398f2a2b542bb84dcac6f071c11b81c8ac6b203c5f5861f12bd58ce2b9857909b958c60ec88a4ac5f090c062562d833a06843a347a189661e82b15c56d0be6079ab14c03700721732b13c35b01fd56363b8880a8f5f1ebc405426f85720934137514585f62eba8a1d1452286563493b5145ac4e4a242d09144ac4f16742cd9150a8730e74a1c56258816175cb11c919122616a2b10c3c508d9548e36286f32a461fe2b02c2390dd5544620585a8825704ac0034e738e0e1d1a722c4c90b4d38e633c81b49b9f12f46e783850181373e0339604825304a4a8845fb8bf61fa26e1cdcf1c72370c2788e729b9f373c6da84ef1c89373e27584ed1b9d2796384827f13c9587e11e9504ac3b08fc12181b0ac370cc45be56018a0658025b4c2cd16d139f63848e7ca74f081c9d35619841e37aab0bc0e901de17d40b356158e120982b09c0171ec558462f4861903cd44e689c96110b3a167c9305611a4ce168492b5139a28244ec2cd9138a91b523424b4dcd80263732afec71509bd46de56995fca31f12d436d9502a17717ac20985cca16f09fc33b81b29803152c157810280c30184003493992723002859d0b7231e465c27790b2a16f46dc85d90b6a36f13c427691b6ac1f1c5412f560d8e1e098ab05c1b32c13198c12f56078e1e1c4c40456058bf2059ab01c2ab038527964f28260ac031c1c26f482583b219cc0d98825294d57fe29e811301f557f62b68b56abf717a42b6861503cd57e61e98554abdf57bc9eb440f8862103aafbc01d22e157d6a029407085557ce16682d30e8151a63579468abe30c241aa8136abdf0f0461984deabdb185c0f34c9ba7ae0ef42b68c9aabd7110c1de544589d65112af4c2ef1de9579e1468c8cabcb11fc6df55a1a80a17e422a40e380d6038c676553580165682a8fc4b32a692bfe1c28afe9497204c52554718d6a547aa15d42b28e154ce1ce9532a6fb0e749be464f8d7a193a4f4c9e91bd9224e40a8892ab9319ccae44d738cde35ca0e7c6b5039d2bce3868af28d93128436453f1807e4fc26dfc03f1b7d578e0cc819701d636ba540c57d150157860a88134abbf080484d5215a0164852aeec39b25cd576e01c8a8cabb31adc93d55d7848a384aaeac23d066e07e2ae9c4311fc9574600b8f46ab9f003c76655c7827e571aae6c4bf2969572e25f856f07fd375e3398dd6a8bb0e7435e945caac30bb4ab055c98006375aae3c26501e1571635a81ecab870e74a2455c188fe0f4a48bc03d122d35ce3818d72ab7f1abc22d865f27be2364a2683a3152956f600c8ebeab770054773544f89d6513aadcd049002a3c8a7f8c3db1fe156de00c8f149be3007c6f855b5803e56ce00c8f04ab63005478755afa34656b600b8f4ca7071abc9c14e5787b614b472b55ab8d6e0c0a9f8c6bd27e136fe35e8dbeab531ac494855a5831e5692ad3c4ed16dd56960c880d0ab4713b455555a1836e06e40eb8e5885670acc10681c8ab3f14b4266559d80323c7aacdd09d0d5e4202accc6bb1461565e2cf9346ab2b1ad48f2559385e24ceaac8c6bb0dfd2dbe49393df25e22dbaac7d58f25021adc8f5558f8d6a1acc8ef53838a5a116c9c1558d8b3e4a02ac5c01b20a14e1612180c291d7167448288eb2709562600b8eac911b1fb4446558780363ad2ac2c0151ecd560e00d9038a10f07fc84355818d5e1adc8fe436386c6203a691c6b31a454efe47e84cc9a0b1ab468249558d5a25529a4d349277d55fe00d903ca7574eac99d534189da4d04213557d89da11fc68a9341885610b42c19340a88f1ac4a23557b88f64ffa821c015208555e635e8dc8a8e351c48f85341a6824e4aabbc01b201d55d600a8ef6aae710c47d955718b92050aab7c1d9036955b68bd86ad22ed4d86177892b26c22eaa901d56d23da1acc901556d8d6a1adc95452c78d6a1ac49634c8baad2322c90652afa55e55ae35986af258d4abe95a86ad255d55a635a86b72569558e178920ca76713ac9d943e3a5f60f8a5cec4eb1739557e4868534aabb0bbc1284d238b36348ca9b555b80364212aa9c0171ecd405600d9014aa9f006c84c554b802e3d6a54cc6b30b364d1a185c37f0ca20e1c1858a98aa93) (ReplayFast.packedGroup 6 0x62c08e805d004206540cc807f01f60ad408c823b002234da11dc38d070e0e441bf9388823300840c5807f023a06540cc80fb056a007caf181191b5d062e010805d023a4d2c00f8e10823b00841e1811c80bb00841e1811d0496334433b818b2696008471d8195033203ec07e852705224d2c32d86510baa00040028037007e00ec4b7823b08a20c2c1e084e300ba09940dc430b803e37fc70695bf1c05062e01083c3023a06540cc80fb056a06640ca824b01fa149c07d829100420e1c1bf83070286160c516801f2656376c1768dfa823b195c3248195033252e2010ce55004239bc0ca819901f603f414885270826062c72080211cde04740ca819901f603f429382910826062c1858dcb09da0174266826511f6241497888a104a60b840a183b5084232021dac0010c9219442e48e290cee06e2185c2910736092c00385d50616226cabc83b49137092c1c3837f060d17560ca81971135062e1258195032e062c96e85d5113704d469a81368bab062c33a865b0ca2000401f841588a20f02209c199032a03f429380fb0522092c66a85d5023a008473786570c920e340cb83870cb61944271851d00ba133433a8265120a228412982e10286062c96e8135264e334401f870513e21ecc35c8741092a1f2c3ca418b94ba0c2a08ecbff004339bc0cb8199004234dc00880eb02332c6c271826500bb06540cc80fb01fa0a4429392e4804339bc12580211b76017469d80151b06230c606405d9ba2092c1c3838d051e06540cc8cd501f603f42ea82910a4e37541258195032e046426684d109d6160c6db8137002619e46a4803f00ba06e208cc195032e23f448289511142334c1298dc705c207643398135000206da010ce6f032a0e1c0cc8021023a09ac72d8de7073635fc07d80fd0522149c6b1818b099a2414450825305c24c9c08c418b8336065c0cc84ed019a033c72389e100260294a048da2823b39bc1258195032e066403f8e5b01f603f41488527049e227c99984d10b0604dc6a48d63023300546d1407f832a066407d889b01f900861258387071a0a3c32886570a3e39bc0cd81950042378c6fa826b09de28dc59e8c0d1186062a010c6510cae147c737824b032a0e1c1bf8199004209ac72d807f0192033c5418117060e2a5a03fc26b0ca2195c28f824b070e0dfc08c807f0b06595a03fc197032a2af40cd89ed0c92194458a85c9118601fc6d14119870e0e3414786510cae147c324819b032a065c1c8819909da033472389e114e637b4ab28dcd2c8e046453d85c90826230c53c80831b4504660cc8197032a29cc1c3811d168a1052010c24b070e0e3414786510cae147c0cd819703322b9427684ef1c8e358c08c8a750042279a08cc649033606540cb86510332032c0a08a7d1afe04645dc85c9151d2b960ca819715ca2cf408c811726693526461803b181934de32b86510a36065c0cc800f01d533461858195032e0e1c1bf8dab061200fc09a4a5d93e21af4606430b8c920c2a516c195033203ec07e82b50aa6381400f8e4e876b00043248195032e19440a181350b91021e9b4808714ba334411d8cb326fe596c15681a1145a598a11dcd491a6e2974324865b0922334404383870ca20e4433086630cca55c40fc823b07693526668808726d235249ab8d5119a2021c6ac870d2cc6001c0098e289ab34d5c66880870c9206540cb86511b56171c3879663026d35463248195032e1944002839f0b8e04da6a4cd6712dd34de6689369010e19cc0ec81c7055a28b4b31966112de000c1cc94dc99a34da40438a5d0c92196c2478cd107220dfc10c876a99a3066c0ca83870722597c04d4a5da6d217540434a2d8e1a1c2c6d545d5832a0664a5440878baa0e1c1c8965f010e4da42ea8b1f2cb5021e2ea8a2d181a00ec0434a2d982a4da22ead369182a1752191c20306451f066a88a2d1c6917569b48387072201746b38007001607e2043d3691ace59840ca819706fe30340038135026e06b42ea87c080bb4da466894a7070e0e44043805d1b2a356473296651abd021e9b494a7070e0e446c68d491c365994b338e1880bb0e1c1c886b7286e06640ca936901f60a4466894a71ab6000432b86490cb62c7c24884051b22017433b947f0cae196c2028d51010e34da02ec6570cb6529c58f84050002297433c93d70a1219e4000805d27ad297632b865b080a354400c8a5c80bb195c328852500ba210a6c8c6570cb610146c88087145a38d433c93d70a0e142472d88a71b753346b348391070e33446afd6671c9533466688d8d002a3522668d66907220dfc10c8d5b032a06646af8d91163e03ec07e8d990522149cb358cd11b05357e00a8d5eacc70014b31566b800a00040cb8199163603ac0d5966b09aa598ab35c387072250dab34c01d1a6f006469b4d5b9b1e356c1c383912ccf2c7ca1bd43703f1599632b86490cb60f0c1ef8491080a021ab31d6630cd938ee00f8e049a8b00646a24d55802e35526a8ca2d1c760f7c6a8405d870e0e4402e81f8acc719241c3865107221ae40fc83b5ac520ed2b30d3570e7e36aab2ec39b2a414da670480171abd4d5e32483870ca20dfcb2e4e29870e0e440fc803726ad36ae32483870ca20dfc18485c70285334666893691b56399c6d14c0d8c920e1c328837f1c511cfe0ca8197070e0dfc39f8c0cacbf)))) (q (q (ReplayFast.packedGroup 6 0x2cbe4458b2990b60482511c0c7022528868708e69220111ae24e840b08d5287e81780151e09286600d8eb892ef20cc7e882ed1f5920ce17982ef1f411b2e36087f88a773e8c2758fa68a5f05ec09a44978c061274b1243718ca62324371853b092d074606181d1011a023c59441d1965e022c5db41058aae194c0c88527020a03240658bc9177a2f145e58601023615dc40c863f179a21a4a1382cb029a010c50f810a820b155c329852f06e204145f98b691032030c062804314c218343048b31011a2fb2082c5570ca60644300810512ee18fc0218869018a277c0e88a18820b194c082881917ba2fdc5f3811b0aee00cc01780ed170a288c6d6962f006e04ea1b8c55703221b2c3008a210c7e20641b88bdd023620ca510c869284e277c08682c317791b2e2ab864303222f6c5e48be517e60b0c40c8833021a045408b8851284e1b2c41689ef03122fb403e808d1442215611980b48a5f155c0c8881705962d5c086944b109e258c48d860117ca2fcc33e87370a5e21525abc8170eee149c2ab8653143e010c53089770c1a18245988b6917da02340614a1f818a287c5ab8b690bb618045dc814901922efc0178a1697732fa40178a2496d32f940178a2096af2d5c5f384af14352d5e01784ab1445287e5f1802f143d2d161c2838b051d2cd6008850913d120d61cf870d056a152c55380ff0206138406f8834963f185c9ff4b1ba7fe506430b81e6962b00149b9414381fa040c2bc8142960f05ec07e4b039802152c0d6813112bd2b9609b832b06112afea0595550a9201ec56f8617151a50642d781e6957b186c310895e8ee70ad42a993ff07aa07240e38abd1a4e1a74013c02718de1dca55ec6430af6009c3b986e3160d2a5e25883f907792a3e30e83bd09622782546c4dd180e1382541c7070a0e27a253ed3cd04c529ee1c182d52c2d29e62b6855494eb166c97b4a73803e006c81a4a5d8d7a245a52ac58309b527a64f484dc929312cc25f8948945b16c40f349e584c6097c571832701b124de0e689368477198caaa85490475008601089e493e3008473e49e9804257ba4f3c0212a0d27860108c9a93570084b2949a98042318a48ac0212c552416010965491f700848db48c3804257d244dc02116ad1f9601096108f830084afd473f80422da2353c0212c75196e01087e48caf0084a46465180425902327c0212b91192601095348bab00846eb45138042510a222c02108891436010864e882b0084aed441380422a321dac0210a190ece0108d0a872f008472c4393804230ca1c8c02113d102ae01080aa871f0084612438d804226aa1c4c02113510196010806480f7008403d438780420e5a17ec02105f90e06010839286ff00841c7431780420e22187c02107010b76010940684b300841874257804209620f3c02103cd036601080d8847700849ff8617283213745588abe83cb0ad40e387710d260b7439985770f2d05be359859b02dd06b6157960c833700f418b406980d2144a0c1c03b030653ea0ccc0210bd214742a394192bda4ffa0cbc17b19c6065607e814385a2044a092c359013d047633c8256823309946ec41018d764d7a043c7150a160a043a3407f807a382a02ec4311b25011642d933a804f1c2c3b84021808a021c01381430042195c0cd8195032e0e1c32d865106fe01749b48c15060e38acb2c8d4d1c4e35dc09b803b089a10c40008d8f061602942038e2d07ce295202ec045010e004c33c81b9004e050c0108195033203ec12a8e2e808b01fc60a804500b901fe0138143032a065c1c3837f060e047409b4045804e050c0cd8195032e0e1c1c8837f007a026404d8485042a305409b932e804f066c0ca839106fe009c60a80450202009c60a805c808b009c60a8649032a065c32880450b92171ca09803b00bb382400d8d9c808b011458f8d55003e01160138c15163e380460a8d44804f38bc010c02700422c7c72a402780420e7c01380070cb6195c03f8b1f00ba0ff408c87c10ca20064b348035010e11340228d308233009cae19668820300f404d8b350131009e32d865700fe008458f805d07fa04941cf824b0c92066c0ca800127d2046426c96692cb6026c39f85bf2176107c33687c1035a009c022c19b032e24545818a55008a2f8202ec021163e01fc092810102324fa426c81e5000201720f2c39f0cae196c1ff867303b219b435186bb03c904060928021073e092c3248195032e0e1c328837f0332040407e84d301d6001cb148309047659a2185c6732add08ee32483870ca24c9cae185cc83cb196c1c886fe83171b444064101804204941cf8195032e0664388818b01d62c6c2698265020219cc148866d0d564c620c5c021049601fc58f8657071a065432d839106fe06641ff818b154e03ec15b9669294e070410886ff0d461a9c33787928317049403f819503320792092c3870286092c1bf8307032a065c09b803b2cd104761c3837f007e0c1a03fc021023a2c7c32b865b080a59a4338811d0cb619446e0812500fe000401e8414824b06541258021033203f41bf839f070e0ecc26994092cad0476010824b032a066403f80fd2cd200041c3865b0ca20dfc01d80352b860c1c728812482330084125838d032a0dfc0cc93e901f6152c15b407f80420e7c580405dacb659a2010c02100ba04749a58e3a80bb) (q (ReplayFast.packedGroup 6 0x24649dc84f907421154160c64509620624652808316bd051e2ff81e7031212c45af8611194902a621683a307763f5a02dc33506562f7419c8cc506260de402d8c9d015218e40a38645096613046528a4d045601242a1883b016601f4041853316be32ec0c481570581150e9de81f28a6701f40418b5f024e06221c9c38306f21fba175c7d315a90b066528c9d0b06102c7f384230d7a1aec7fd880d0f3a331a0a3c32b015214cc65b805b0aae0ce4662833517ba32741c2815f0c3a185430f8ca51976331c3e4840b0f3a4ad409680c51ff6012452640a986560ce4662805b066230dc0548147194a12cc0af83130afa15ec2ba8a9b198632b416180cd0e360bac138415f86560cd45ee8c9d066230dc1c1838503ce057c0ae85f5018a044c6568a4d153601240668f98828f02a41958339198a0cd45ee805b193a178c40a8331186e0e0c189814707260d943ed8923195a1c5c66185750581113606d8a9a872712744bd897d105a248430486110c1e180c65b8b5f198e32ec2b785ef024e079c6cf84c100fa293411580490165051e1958383070a064c0c88a4d15361304062857d02b6044a054c32b0672331402d8c9d0bc60cd440a83310bfe0e4c4be8147196e187431080a88727190c1958339198a0cd402d8c9d0bc60cc461b838306261f6c491871719860b0645e865d0f2d08a632186450c820b741888cc703331e7465d41478bfe33142f18815285e051c65d861b0c2e2d7c652818d093a24620a3ccc5102a178c4be8147198e25cc4c0942f0c8617fc2c187c90f3a3a0c48c849d194a18945af834f0fee1d2c3a9874d18ce330ca8c869d0cb9051e32185ff0c8a190416e8627015332945af849d2605016e1958339198a205419a8bdd062617e425c844d0e5217fc32183931976176402d8543195a051c40280a9196e13240cc879d198e0b743138ca516be063466889188333176425c85f90fae168c4bc8409121213cc1d0844a8153051c02d854306560ce46628729072632ec2ec86430bfe11342fc8815066a2f741988c3707060c4c30e86210c3e32945af8cc7031a0d3c654879d0e661f5c5c680a912fd051e02d832b0672331439483931976176432185ff089a205419a8bdd066230dc1c183130c7a14cc65b86210c3e2d7c663834f0f3a1f5c4b9897f13021fdc3a587950d3a2e34054c2c1045235ea02dc7290bf20cac661805b0ac615742b58cad196e2a6c1d6854501b6305a02dc32b066230dc66182c506723314394839319761764321844d097217e418980a9195a0eb40cc867b028e1e7422a844b198e016c0ad88c30a4a19845704199865602a465687290c864e3a054c32b066230dc1628339198a1ca41c98cbb0bb2190c22684b9066a2f741c18313100a256c3c1867b105e2a6c0cc8979272e288c054419986560ce466285d9062606643eb482f819a09c44558407105e0e8427c48058bb2190c2ff85f9102a50bc9dc87d70f3a331c16e86270c3e32945af8cb71952132422a83a109e51ca625c85f906560ce46628331186e079c2ab857d0af615d454d8cc3195a0b0c06680a905d70bac455439386560e4c65b85330bf20ce46628815066a2f741988c3707060c4c2ff86430c32186c30b8cc716be32940c68c9b195a177c654872919861ccc5c682c104523344471473389721a7445e87950e06276c3a347298a660cac19c8cc5102a0cc461b874d145e258c66889208a8717e425c857503ce17fc1d6844d06560ce466289c507060c4c1bc8c9b0896115465d85430812056c39487330a3a131c2d1879903321e743c28cc70cda1aec40445a38bb21f5c45d85a28a87146c2a18792889b12e42fc832b067233141988c3707061c5c38d871f198632b42bb8793075a11340f3851b0a871c342a184e08a670cac1c185570ab2157c65683fd9536036c089419986561e746638799066a2f742fc85d9102a160c1c183790c8a17fc321861f0c4e188c4028cb716be32944048533195215642ad855f197e32b464a8a9b03320ff2299c32b0f3a331c3118ca50c4e2d7c30f8cb70bfe19141988c370bf2115465f853319a3128c37a8a4c8a671d2c0c6879d198e176440a8921118a258c71b890d145e330c3b18c67068e05d42cf8532997f15642ad8cad075a3252402c62716be06343118ca50c3e32dc32185ff0d8220143ca8cc30aba32a456d840926b6066c01f8dcf149a020c25192fc995306340218067149a08ac04184a3287d066619c83310706036c28e852504761c1c418874103321e5264dc5f90972079c1d6844b08aa16d40ad851c889b17e425c81e7075a149428d815b0b6a1132640c4b1062131be0e4835f267203ec081857304fa044a631c32706a603624f8c2ab13e12cde0dc81b704b62cdc1c744cfa61624044b68251099e1c7c3d24c338916549c1eb4c25802607140e38dcd1c72279e1ac89e6982b13ec0f3438988860e22569c4b72c5d195ea028549082611fc23d84db15a6195a606c4b303cd15362a693fe980f05ec07d4bff868e05d25fbc57101fd2fce269874697db3c841ed8f2297d30bc41768f1e97cb2f945f3cf21197e3c8a5f2cca917c70f7c1f3920e97c323bc4bd4bdb8a9e4ffa5dcc0171e392ede25485e301661f64a17883a970b589c0c44b698d6e4d1a536ca6d02952d5ea2291d509de42f2598ce1f23b5) (ReplayFast.packedGroup 6 0xcac19a8bdd00a608846048025149a0e140548b5f011602fa054c379065617d40128a4d066a2f740298221181234e465281f100b6325424f834915360dbc1b4837301020ce46628331186e0e140598cb70ada031440a8383062612f40548c9d12fa22c42f1863f0fb6248ca13871719861e4c440874b18ce0a6c00b810a81670de419585f5004a293419a8bdd00a608846048d39194a07c402d8c95093e0d2454d836f06d20dcc0408339198a20541988c3707060c4c1c283c501ae25f40628653097a32742f188c50fb6248c4868717198614d43a5879280a717d41958025149a0e141bc80530bfe02cc0f88ca5096e20740f3808d0ada1ca2059c0530c5a18a41958025149a0cd45ee83130086055c0338c9d02e623c421c840900be2d7c3068607028d017e1958025149a019c0ab85ff06f2062405d808d02be32942b68609196d014e1958025149a0424029805f016505ce44a81f282130e141958025149a0cc461b8339198a016c64a808106922a6c06282c303220c4c1c2849b015204244be822916be02fc0458c09068a0d346338173198d0d261c180db28c908a64be818d102a0c4c1c282c306ee0d3c1a3834b198e319c6048d39194a127c062817387060c4c3228653097a32742f1869d0fb6330c38b87630f2502a640a849b097a02a44904109902a126c25e80a9118d035e439944b021205d4063811502c50206195805b192a0e0c2ab856907f90096195805b192a0ce46628815066a2f741988c37032608ac0408043009232742fc80250c5615842ad8569195a32dc54d80db01ee18e40b180f518ce21cc08a8bff16bd0096195833517ba02040248c9d0bf2010c02d8c95095a08ac0c98339198a20541988c3707060c4c1bc8173195a168c06b80250c860d242ec8921123a25f44168749016a0e4c65286250452188c5af87d7198e292c38b871b0e961e4c66143938c8a12b40418b5f0c4232dc1e28c7f07d10d263218c9d095a32ec30a8c810c3632dc6528b5f078a020c05a8839107a23d446d8392804b0e0c195805b192a05cc65680d706f20cc461b8339198a0204021833517ba012464e85a30bf208ac2c58349194a330c0128cbb0a660efa06bc02f01ae15e454d43bf997632b425680b5107220f447a93c311b628bc3a583bf196e134c53c83c307250efe1e28469171e11b21a4c37906560cd419c8331186e016c64a808100862f740248c9d0bf205cc6568cc50b46162c652822b004a32ec29984ad070615dc06b80b5107220f447a88db069232dc1e2839388d211b41f486af25e50d261bc832b06260cd419c8331186e016c64a808100862f740248c9d0bf205cc6568cc50b46162c652822b004a32ec29984ad070615dc06b80b5107a236c42783bf032620544e28393198e0fb433d8ad50eca319c15c834906ed0fb626983ed0742147406380db020e2a6a06bc02f089a035a012c4ad032620544e2838306261764490863f131625f4a1385970d3a330c0128cb70726331c3ce87d70e2e1e4c440874b18ce0d243fb4025902a064c25685d9118a243448e88f70e9224844be838306260de41e287330fae1c5c3cb867b004a0faa399c7990f3a331c405880d0e961b04298859b08cd1a7640a892112fa258c1898379058a1c6c51788c70fae1d2c3f887991016331a2cbc5971959162e2568193198a205425881e70af22a6c161802f0c7a32ec2ec858a8b4717e42ff81f1194a12c40f3856d196e180431e8cba83e317fc30486110c06150c65b8b5f1976058c0f880e5148505ce195833517ba02040248c9d0bf2016c64a84ad03260ce46628815066230dc2ef85a3153605cc1b2897d1242044434e4729996e18345af469d8bfe079c2588ca50c12184465b80f516bd168e161802f019a0434426942f06c905ce195833517ba02040248c9d0bf2010c0b18339198a177c02d8c95095a064c40a8173124217fc2a182c1194a32dc258857303cd05ce1958339198a0cc461b871f0bbe0cd45ee808100923274021805b192a12b41158193102a0c4c0b985a3196d05ce2fc8163022a064c16089190c7e4ee4489882902e632ec26485a509e610241d0844e82e717e40b18115024e2d7c0b9863d89622d9a160c60d0c020b0231cc3130ab615a465b8a9b0b4703dc07a8c6716be0ae41a3837682e7329404181728b2f15e454d802f0586042a2a1c6110c060b065af812719750206040883b277a0cac19a8bdd04560c4c0f94147996e07c465d40d7805e044c54d40b3938a001a054c5e319390206195805b192a12b419a8bdd045602dc0178a9b0102056c06b80db058232b40548c9c81030cac1988c37067233140a38cc30e360b1402d8c950ace12b419a8bdd045602dc0178a9b016601f41c1831306f2044c32986430ae615e465b8cad0e86177c0408b5f0312055c0938cbb09b613247f6408180fa325425680830102238c6528c09198e23243718596858317e41958331186e0ce4662814719861c6c162805b192a159c256833517ba08ac05b802f153602cc0c9881506f2031c0a980db195a177c16085430bfe248448c896327721e0c1f384f88a8704440f342c180fa0b020a3c32b00b63254256833517ba08ac05b802f153602cc03e81930672331440a8331186e0de42bf8971018e054c0ad80d702ba036c65685610bbe1c7c0548c9d028e))) (q (ReplayFast.packedGroup 6 0x2b440f384610bfe05d642f89811c6e2444086837102ea2caa1b8c5ff0c36189c3128bc917a22f0c1a18372821b217c4888e37130221a45de8ad108c217fc0c78439178e10d4595861b0c4e18945e48bd11786204c1a187a30fee128c2d385290c7d02be19983370692285c1df833915a20cb45de8313070a0de42ab857b0afa0dc45e68a89059611b403e80af11220434021804710a22f04416805317964f841fd845488db0524160c72d0295052608a82c0815f0ccc19b857d151215ec5e682cb0ade2f1c19c8ad106e2190c1968bbd0626126402380af178211b40a589df022a2f240a486090c162f0c5e887ad217512a65958bb5012e2f0a24cc57d151215ec5e682cb06e2155c543434986720cdc1998ad1135a0c4c1c283fd15120d242bd856f06e22f345e382cb018a010c0a7846d90c6213c4654349870a0d240624461822e046c595861b1791113648885a682eb0d040ba4349877e079c1998337135a0ff419c832d07060c4c1c280c3069201f40f38ad11b820ffc22686210c2a150421c84990a3a21b49b6834c889b50b41ff44398bfe2ef431086151656126421ac34102ed0d2601a85ff066e0ccc19c838301da002403c8da1286a12241888bc327fe2f341a4862116550ff61c183850afa031408980c307db002497343bf86720cdc1998ad1065a2ef41c18313070a0de4320864b0bee1f7c2f987e10bda2f2408d834d26da08a41df83ed018a2bb408943ed977a2b445e4811b01da03140618035027642b21dfcad1178208a45de8bc902362f140c78077142e011c25483bf01da2a247c78f9d1ade15943d1891917a216442ca880d1f2a3e4c35d894a877f2ef45688bc902362f1408980f10002004409d83ff1f5614ec1c9c54909b50d360a58229818e044c0cc410b80ae0cdc19982eb06922f0c1968bbd06820ce45688117062621b4439936d131605340a5834d02162efc1b881e70bee17cc5e08bc5008e08a450b43718aea15f40cc410b8626015c19b832d06662ef419c8ad1022e21b49b6814d008620a417583491786205c0c783850ace18fc25684a50956285c5e08bcb018217dc37f848508a1015e19b833305d60d245e1832d177a0d0419c8ad1022e26b41c285d30c6617842f285db178a2f045e4861703ce15e42ba8a89177e0b2c0ba886f109e042c0178a17018a018c02b800685d70cdc1968333177a0d0419c8ad1022e0de4322865305d617942ed8bc117920e0425e84bb09622efc50b8bcb178619f4041817710e2250c97a86c10d8a2f443d6880c85d7126c19b832d06662ef419c8ad1022e205c0c7834f03e638dc4628567177e12e41758bc0869f205c0c78bc50ac60d3a1a4c337065a0ccc5de834106722b4408b838506e20d2442f8e3702ee01f404180c3142d0dce3d187f908c216a21b8c333066e0dcc5e3833915a217841b8856d17890d261998337065a2ef41a0833915a2045c40b831302960d245e2856303e608a40b98a1686930ccc19b8373178e0cb45de834106722b4408b8383062617cc2b689150a8a0d221b9c337065a0ccc5de834106722b4408b8817031e0c4c1c2855d02ea21b471b936d06e60534462804309460dde0628a1686e70ccc19b833915a20cb45de8117068205d4437890f0aba0de42f085db178a2f241b886430aea2efc1e285350e961d345e887ad10150dc619b833306722b442ed8bc90ba6079c19b832d06662ef41a0833915a2045c30a8619178e2f443a683710ff6262c439817486e30cdc19983850d821b1437f8bca869f231471b81f2869b17fc31186170c3a2f445e48bc70f461d343fb434982ea38dc40b818f1526031c28e8349118a15ac1a5c11315110d2624f849d177e0eb45e043118e5e1e4a175c337065a0ccc5de834102ea21b49b688291c6e194c24d864d06722b440c783130bca2a4c0a680c7008e285c26184c1096e2f2c5df8bc3103227bc4628bc70ace15a45e68a890e5e035c16fc54b0a3d0b0608b811b16562f2414dc61b031108a6189886d26da053402183370666138c0cc80c707060e140898653018907ce5de8341022e05d20f8c4a512324db40a68043008e030450b419983322a240658bc48333033c0648a8a82e70634251808302e5064608981e705a2187408141738c2228a20afc1e70a262f6a0abc2650eee138c38e87430746033c8714147a7e65022084c4b903cd01a625e806881af15fc16f879281671d4c3fb40a98c125882040c1910ad62482033c7c10bd2134c25d85cb0b8e04bc213405f8ec215c430f82ea80b70d5c3d74053895e2152012c32b066230dc19c805b004a293402986f5198a32b41b2897b11de25e4484897d192a017c38f85df0ac2205464e84a5074610d427c84f3018e033454d8067124239ec71f86750771019e2c78cbb0bde058c2a182c1194a32dc25b85730621017e0218067193a24f45f0836480a70cac0128a4d00b6325419a8bdd067233141988c37062617d4040805306e6088460480a90086019c0ad8c9d094a017c5af80b30bfe18443068613194a32dc66384b7011e0dc416e40b38bc62054490891912fa23b43ed892308761c5c66183a10aee149202fc32b00b632540128a4d0152019c64e84a50672331419a8bdd0bc6055c029822118120dcc040881506260de402f808b124206246cf897d0c36331c0cc87d88153) (q (ReplayFast.packedGroup 6 0x2efc5e584ab031e06644ef886526da250c48c92f50de2181c0e88a16829f0cdc19980af177e00cc5e584ab009e0ce4568832d06260e141bc8915029d0306360867b066e0ccc0578bbf00662f2c255804f021a0ce4568832d177a0c4c1c28379178603045e480850be624540f3814f978e15e40828a88818317b40f385ed016a1b9433086b90d3e1e343f140b58bda1eb440581710fc502165e285610956063c08d8603124218fc4a388691b164bd40a68b83142e010cb174033809e043419b8333015e2efc19c8ad1031e0cb45de89ad070a0de40198bcd0ace02d45e881790d821b4436c86d7176a2f0c24f80c127c202145e380a91792180c1a7863f165621a44ef80f5033102a62f687ad101621ac3f14085893e182446288f5015201f404281f28217495417791d081830cdc19980af177e02d45e8804f02f200cc5e6810d070a17cc48a81e7178e15e454482cb27c217cc19c833706662b440c7832d177a26b418986d10db21b5c5fc8bb517861f8c19f89ef0f5235ec33682230d1e2e0a05ac337066600cc5e6804f065a2ef41c283430182079c9f086ff0cf61b0405a89150af22f1c544860b0e9a4dc4a1e8598816b0e1419b8333016a2f0437f86c127c219ec02780c103ce0cb45de8343015e2efc0198bcd0ace043419c8ad1031e26b40858bc70c161d349fa9371093e12b44c38bc3142e4f0c3c082c917062b4c061803500c6001a085c33706662f141968bbd06860ce456883130ae62a240cc814f0e9e2eec07c8b2b022e184c085886102ee00bc03e81f38806285a0a7c3430b3225644ad898126da1fec4ef814f17862f24021863c816b013c06081e7016a0cdc1998033179a02bc5df833915a20e1421681f30c26182c5958bc7122a15cc5e2819901da0e8c07c8bbb0e9e43941dc867127c107ce19b8333015e2efc252804f065a2ef41a18033179a159c086833915a2063c462898102f21b049b8874d0e9e2f1c5dd8915069e03e45954175894a063c08d87a3092e18140f88bc30c7e01f44348829086a05345958047011a285a060c337065a0ccc5de8343015e2efc0198bcd0ace013c086833915a2063c1c285f70bda2f0437f8bc9094a1b043d18605281d02d619b8333015e2efc0198bcd0ace013c19c8ad1031e0cb45de874b016a079c2fb85f30bda030205ac7eb0066013c19980b502f205d433795310e0624543b64179870a1bfa0bac67b0c961d2c19b832d06662ef41a187eb179a1b043f1879927921fd42b98987227e2a22029c53f178d00ce1c293e1070a02cc027810d066e0ccc0578bbf135a1a645c1805317a205d433686ff0d821b4c35c8bc302f200cc3f0878d03cd05e63078337065a0ccc5de8343009e0ce4568874b0f121e143fd81e715fa26142fb8bc912262f0408d87a32a2105d619b8333135a013c0298bd10d322e0c08680af177e0ce4568818f065a2ef439380330e961e243af81e7178e17dc2f985ed0ab603065e08bc5179212944b44033866e0cb41998bbd06860ce4568838306261e4c06b85570aee2a240cc8bc500660b1c0bc8953142e010c43f4053870a02cc1bc80c100a504361998337135a0e141bc88191026205c5e58bd1179a014c05980b501831e2440587a90f5619b205ac38527c102ce34593e080a70e0c1bc81e70fbe1f84406880b0f2e1b443ae868b0cd9013e19b8333015e2efc19c8ad1065a2ef418983850c82190c230804f178202cc029881910262f2c5e8862705ba18645e18bc90272102c6f49591084502ce321833706660e0c2b085670ab62f145e68bc70aa20c42029c4a508c217fc0c781f10c7e01f441484351656186c313862517922f445e187a32c49013e1998337065a2ef419c8ad108c2190c2ff8641015e2efc0c78313070a10b40298a17009e2cac1a080b3131a02d4060863f093e12ac5e18bcb05ba185c5e88bc90dfe1e8c36540c186660cdc1968bbd06722b4423086430c822efc4098bd105ba186430f8bc302722f1c1e283d11bc902d632185ff066e0cb41998bbd070615842b3855b178a2f345e383110c2a187c3a58bc917a21e8c3fb40b386260e144348829029a10d4021807d0181013e23085ff031e186c31386250c422f245e88bc3178e1e8c4098343093e27bc2ad8921117221a44c582f5029a02cc127804f262e2262029c42d06660cdc1968bbd06722b4423085ff015e2efc0c78383062612b40ba810d0296014c5448569019602d4595861b0c4e18943108bc917a22f0c5e387a310260d0c1e289ef1236231445c88db12220bdc1f485a90d6e2f5a05ac6430bfe19041a080b501062f0c16e8bd1102610ba05ac17710e238dc41688c506ea02d2029c31306720cdc1998ad1065a2ef40578bbf070605d425685ff031e0e141b88b2b03e60d24438810b105a2f3402980b5179608bca658b8286e317fc30d86270c4203cc5e48bd1178e2eec3d188130686156c71280b2869312b432185ff0c82063c04181f3178638dc16e861d17a22f1c409855b118904362568bbd15a2118432185ff0c82063c42f8869021a260448883711656020c5e182dd0c3a2f445e388130ab618fa0bacbbd15a2118432185ff005e2a2408980c702ea052a057c339066e0ccc568832d177a0e0c18983bf0692285c05781e708c20dcc0a5814d018e010c0238bc1022621d40cc4373977a) (ReplayFast.packedGroup 6 0x183c362939c816b0cdc1968333177a0d0c19c8ad11782179440c80330936063c3a580b5083e2f0c30793f6816b0cdc19989ad17f102ce4069599101502be19b8333179a2064019864509360cb45de89ad06260de45e380a917a22034ac6880b14621b7436f8bc3176a182419f822705d60b8c59580f3151102a62ae88190066126c3268339066e0ccc568818f065a2ef41a1874d0c1607449fa867d0d8a2efc2598bc2810b00cc32687e280af2064019864d0e5e1f8c1c180330ca60c443a5872f0f2e126c3268339066e0ccc568818f065a2ef44d687990f5a1ecc3d8939517a2507c34883430a362efc26384d3178e156c30587f7130e262c48789210a6217941e28bc100a712c45e1403386660cdc19c8ad1065a2ef44d68383070a00cc2e986290c6a17842ed8bc51792014c5e8834300ae2f342bb872f03ce0c443cb86170e9619ec5e1808517961b149b8898912861bcc1188afd17061ecc3499394810b02cc37f896f15f9015e19b832d06662ef40298bd106860ce456880330bb62f242f08bc50f822f1c2f28bc10c6e18a42e989ad06260e141bc80570e9a2cac30d81e70aea15e4544808f179652ec042867b0f32309c2cc408f85962efc5e3874d177a0d0c33e8737028a256411982271302285c5da937101161b0410c408595fa2fe41da95910895014e19b833306722b4401985db179217945e085e1178a26b41c283790c321f943d685750aee15e44068bbf179a2a240278bcb29761b44054404f86f20cdc199833915a2176c5e486190f5a2034405874b0d8217845e28635135a19f420e8227176a1b7c5fc8afc80670ce419b833315a20cb45de838306260de40578bbf009e04340198bcb016a023c5e8805303ce1f7c2f987e10bda20343cb8bc90d822f3433e8179010a2f0a029c3370666023c5e880af177e00cc5e584ab009e0ce4568832d06260e141bc864b00a615c42bf8bc7151204143d6880b0f0e1f8a029c337066603045e28557011e2f4405a80af177e00cc5e584ab009e043419c8ad1031e0de45e6867d00a6248431f88c512c6251c4348911020e2f1c0a7880d10161b043a586f306de1e020a7c339066e0ccc568832d177a1e643d68bc902363912083c339066e0ccc568832d177a0c4c1bc85731512066407689df029e1eb45e44053866e0ccc0478bd1009e0de408386c1101a203c3d68052820f0cdc19980af177e00cc5e58bcd0cfa03040478bd1016a013c086833915a20cb45de8313070a0de40838bc70ae62a240cc80ed029e1eb45e4860302e1053e4058975220a1d2c3b3859904ba256c86b936d05e2052a083c33706662efc5e6867d06722b440c7831306f2149c30086090c1a16045e48bc316561eb440686e3176a089ca0180f31775030619b8333011e2f440578bbf00662f2c255804f06f224542bb814f0af22f1c5e687ad151219f4406880b0d821d2c20e8659044e18245da86e31785023e19b833300662f2c02780af177e05d40f3808f0aee2f3433e8176811f013c0ba81e7066e0ccc0578bbf00662f2c255810d06722b44189838501822f3433e808e8183155c0c785710afe2f1c54481990c16246c530884f0086041c0178376816b030419b8333015e2efc0198bcb0956013c086833915a2063c1968bbd06260de405a8bcd03e22f441a1817503ce155c3c685710afe15dc3f18bc703321e6430589210c7e262c43487f902961b143638117095205220bac04f021a0cdc19980af177e0ce4568832d177a0c4c1c285f70be617b45e08bc5179215840ba41f186f2203440787df0f12079a05ac0c10cf60cdc19980af177e00cc5e584ab009e043419c8ad1031e0cb45de831306f2159c0478bd1016a20344078bc90fbe1ea43d5874b0236079ca0f81f108aa010c0a6886326da4f0c48c85990c022a242b98bc683e32ef45e4811b06f220343cc880f0ace063c18983851782125c5e1805303e22e4c9ba94ee80a72f243008052811f0cdc19980af177e159c027810d06722b441968bbd06260e1404781e70bee17b45e081751791023e19b833302ee0cb45de8343015e2efc2b38033179612ac027810d06722b440c78313070a0de432581d1178e15cc544819903e6183c3098bc3165603e45dd874f028a1664119822712b6285c5da936d011e05240a541f385c62984119804306ed0746305874d1242262c4b187f70efa1e6438b87e282ef0cdc19980af177e00cc5e584ab009e17cc48a81e7178e15e4305874d0cb22a22060c333066e02bc027810d006605dc2f681e703a22a242ab80c10d822efc5e584ab06722b440c7832d177a0c4c1c28379016a2f441a181f30f1a15c43f18bc70f32182ca0741f397a20d0c360867b177e2f2c255818f179a1a7c165866126d61b9c1198a17011e030a0e8c5570d820cdc1998bbf179612ac19c8ad1031e0cb45de83790afe15cc5e68bc7016a2f441a1860b0e9a4fd20bbc0c10cf60cdc1998bc902ee05e63608337066602bc5df8033179612ac027810d06722b441968bbd07060c4c1c281e70bee17cc5e08bc50ac205d45e886e3176a1bc44a388670452277a0bbc337065a0ccc5de833915a22f2408d80c108ae1b0433d80af177e00cc5e584ab009e04340c783850c96155c0a78bc502e215fc2b9869f178e19bc26486010fc623143cc844c82e3155c5de8ad11792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218c43293c311de01d45e58081178612c45e0804712790206019864506660cdc4d6838306f2183c30486030c222f445e38bc916561eb402f80f910162f345dd874b057e1cda03ac31306720cdc1998ad100622f142f0832d0066015c1bc8bbd00a605240a5886312120e0c017804f096a12ec5e18bc10c1e180c1d18bd1179213e43d6871715f9014e1bc831307060ce41998337065a2ef4019803100ae00bc317864509361934568818f135a01f40298bc30c1e18243018bd1178e2f243d6805f12ea20345e68bbb0d820afc19e8067179612ec36c8bc100fe2ed402385cd044a04544c14067846619f49b54053896212d45e08bcb008e01d4429402f95a2013c5e285e10c8a126c326818f135a00bc07680671796206453088c50c7e011c47a88691782052c4ef84b9022a045c0a48bc9177e2cac03e80f527de2f1c2048053078a11a2033c0a315a22f142f0849b097e12ec5df8bc100ee0e8c0238a6128a235e2017cad1009e2f142f0865302262a2403388191a7a2f2c01784bf177d019e329849b031e298431f804710d22f040a584b902922efc03e80852a2d015e1c18ad10ca608a2027cbc50bc2194c4d6862b0ac2158c2b28559177e2f345448bc70966130425f805f1786285c5e58bd106861b14027834d022e0302027c85f10ca26044a1937125ea1d2c33d8794806300cc19c833706662b440c7832d177a0e0c189804f179612fc26184bb177e285c5e080310c76159c2ad8569179a2f1c544872f11021cc4a328bbb1706031c19e822f05764e2a018c339066e0ccc5688033009e2f2c25d8bc10bca12d45e184c3142e12fc5df86450936063c189837900ae031c429886510d220b4018863f13de183c3018611178e2f445e48b2b0f5a062c033403186720cdc1998ad10066013c5e584bb1782130c50b8047097e2efc24d881706ea2f3405b872f0e6200c45c1405786720cdc1998ad10066013c5e584bb178217942618a17008e12d45e18077097e2efc329849b031e0cb45de838306260de4042805711e6020446f83a107d210dc22c8d330c7d02061bc831306660cdc1968bbd06722b44019849b009e2f2c2618a1709762f0402385e50706194c25f8bbf010a015c25a8bc30c9a063c593851d0e5e2f3440b863f13de180c5e384d31791015e43489bf029a02c403e8148809f00cc329849b06720cdc1998ad1031e0cb45de83831032013c5e485db00ae12f425c84b1142e2efc5e1860301022f1c4f7855b078a21a448d89df11b6031c04283e907d60e8433e8b270e5e2f32042c02f0695020619b8333009e2f24019805709622f0c30184b9177e12f450b832d177a0ce4568811b0bb620643298645093619340c78379010a277c063808f179a159c33e8921118a251c48892f50d821b145e8880d0f321f7404085a6811f0cdc1968333177a0ce4568804f179202144ef80c70066194c32683830e5e0b7c1884085866e0ccc0278bc90066015c2588bc30c0612e45df833915a2176c40c86530936063c1968bbd135a0e0c1bc885f26da260448c8567179a0c4402f874b09ee2f4202bc337065a0ccc5de833915a2013c5e4811b0bb600cc24d83131782015c30086030c0e2f1c5e18b2b096e12cc50b8bbf008e08cc0a68865105a03d405b802f1511015e19b833317820cb45de833915a2013c5e4811b0bb62064019849b031e0c4c0478bcd05d62cac02b8a17008e02a40a693c7178d015e1bc8333066e0cb45de833915a200cc24d86450ca620640278bc905d62cac042805717a2046c2ed864d031e26b426084b7177e2f0c2b3867d081624844628497128e24443cc86c90b4a20345da84c70dbe2fe428f40a99032063c023814d26da246407a856b151102162ed818f018e277c9b689190aba15ac042408f866e0ccc02b8bd1065a2ef419c8ad1009e2f242ed88190066194c24d864d031e26b41c183790e5e0c4402f87970eba2f1c04780c713be4db448c855b177e0fe4270851a811f194c32684e10a3d015e19b832d06662ef419c8ad1009e2f2408d85db0066194c326838306861e8c3028057179a1cbc188874b0fee26149b6891313be169c0638081898e147a02bc605066e0cb41998bbd0f460d0c19c8ad10bb62064019849b031e0bac595805713162484040855d010b2a2407a8bc680af1fdc3a6874f015e2f1a027c81909c600cc329864d06720cdc1998ad1065a2ef43e8858300ae2f3402787990fba1eb45e88343010a2f042f280a9178e134c28d851f018e023c3078bc3096e12cc50b8077177e3214023867d0ce23fd47f48725129e132a047c337065a0ccc5de834300660ce4568831305d62cac04787f70e9e02be07c8bba811f179424d818f130a262c9b6892110a6159c50b84c1177d021624d84bd097212c450b8bbf178608cc33e860f2a45013e019864d0fc60cdc1998033010a12c45e184b9177e015c5e688190ca61914326832d06720e0c189838506f21cac39c80b30b8e1734285850709a6113c5e380af2c52182409a81131512013c0478bd081670cdc1998085135a10645fc4085866e0ccc02b8bcd00661914326833915a226b41bc8bc10bca02143958739015e134c2e380b317a202d4315856b05d62a24060c0f5165502d620484d306720cdc1998ad11782179440c80330ca6191424d818f016a15541e1846f1786) (ReplayFast.packedGroup 6 0x26c11c8c6288cb186c0f3432388ca0c8a2cac5b903cd0e8e15781ad0a9619541d1458d95e60ab42ca43a38e2a1dd216ec39b055e1c3c0d683a30cd909ee2d7850509b50376155803b02f62d2c07d827b01ba0bfc06c82dd040e090c04c40dd84b6037453e427b82a60be409a427584ea09ec06c435d8b86469c6ef8305283a1cf4a6187c906ba1ae42c696348d1f1af42df84228d1700f420946598d5a4ea41018939110918f64699333173918ee38684e08c73167c9d58e808c6f10c49558a948c6b0a34991463380d258bc26083bc8c5f304c0dc44f3801e13ca316c11d083b1074b0145e5855658dc63780d88af705449e543f38af60ffa11ac47b08de00444d58235071a0f021a4c3f306910c7633a8a8280a34c5c9788051075604fc9fd42c385860c7406493990295178e0c9818f1b8627b22f0c5e30bca177c2f08b0c8bcb178c58485e719d1178e2ee85e30bca2c5a046c39b073a0234248462b87320e6c5f2462990264fd2309c5dd0ac22474477893c8c1b06d40d9800f1689182e5ab8b3123fd181e86a90db09d6433a302c8130c161d4c9fa45ff8f6e35f2071c33101c5176e00985d48b2f1c5415585968b53079c3218645070e1c442d4443d887a079a2ecd50904fa0cfc5cc45d380363aaa06fc2b50ee203fc06f89708ba3108c3e093fe87a31c341e845a98a8a13822d3c0112871169623794528b470a34587825d2c9e1d122ccc8212a321cea2cbc25f0b2b150c42543578ee21dbc1ab95468a870c9c57196370a8509e613c91448b2305443aa458f807a14322c5c5490286302a2c0c5410ad714040f34569aace4fb22acc0110cf209f42aac33f04bd150e99c80d88a771c1c3db8bf28a6b007c78745338966130404d45318cc61dc439a825e869319c41ea83d3152e19c41a445298e222cd2283d3d709f3198c26e44f7828e351c1958b7c89eb1acc53a44f39b2e0aac13e8b36896b09946e644b189521c3c257c0ff12e21dc2256c5f50a3512ae13e93ce895309f43ad449989d6395a24bcf5b0d6e3c5a236c663038e06dc0e289e703690ace159963701b111a61068dea886b365c21a446184fa394a226c6b516d911161a8835b026910e61078b9f06ba072221bc39b269d10d6324842f8512036220fc1df03690bee388839f26e508561558215085e0d8414e820901b20ca463182fb2c1206e217dc29d085e08541048c6306c20364194960b0dbe084417c8d9f05f6000c0d3935f083d08561b09607053a085440695471012190c1568c2d29c220843cb4215885e0d8410a8237175110be1b0842f2c0e4bba217d2ff06c20a7410480d904ee394c1b0870f1182107e405861f19fd085617d80d9042a0a7614e9644883b09cc032440b8ca64ed2201c61b07fa172c2e7803d012e17ac21343fd8c3654021fdc16b0a4e040a1f4c03d16150f462a383c589c20efe26e83b1a7fe506430b85e91cf2079a1d1c66727fe1dd431183570dba4d4a1c7c315049a270c45b82f486ef0d4c1c74373807211121b8c3270e7d0d3e30b84b103cd0d3626083fc869715ec3c943498c3a27821a0c6730c9e19b219fc351037206dc167838e8623007c8f242f7a3ca0bae00c8f1685c7007481e42df84d64e34a5e42dd840e070a165c379070a084a164d4330f960fcc30e8234858f04f409b832b19d90b063bc952885770804aa8425d801e579a123c243017d091616d81e2846b00441de93d7096226aa114c3d307aa12c405542258b621ee40f384bf0dc9088e35e8705117d07ce1ea80fd0222101a0f8d5010205079604c8ad3014107466f582b106be03ea0ccc19907b652aa0ccd3f9228d062e37480b70dc905e633284d3029905de1ed83e71e91052633185c1029213820bac6630a9607945534171aace1c8a0a7d51501d5053609580ea8293198c33085c1007e23ec26f41458ba2147208dc5bf09bd045e5818e871801043612282cf01b1032e06585e1058100c638e8030820f15bc3d04105a7d608d41bc821881db282c3628a048183185c24a40b786c2202a05acf9f10663eb2059c5011bd902c61be880a815f005c7aa40a98772028e33184de811f108c212866100020f02044cb15082502161a8838e81030e7c1cc800315ae03c203ac819102a2762023c04701923a32010c0211041015e02b89b30e36275202bc71f0e3226da029c7070a161372027c2472c0900ce1fd8d9a80630b143c1402f866e0ccc19c838315a200cc329803104520cdc1998033005e285c2608bbf00622f1425e8bc10746130c5e58819096e0de41898383065a2ef419c8ad1009e1784322849b0c9a063c029863f123621a4484814b13be13d408a811702922f242638b2b011217242e587b3084d014e19b8333006600bc50b84b7178613045df84c317960ce45688031178a1784322849b031e0cb45de89ad07060c4c1bc860f0c12180c3088bd1178e2f2459587ad00be25d4406880b179a2eec360874b057e19f419e873726d6256c113936d176a052c0458148805f00c40198333066e0ce4568832d177a26b41c1831306f2015c017862f00a62efc25c84b3097e2f045e18bcb008e214c30786090c0608cc4328bd1178e2f2441687ad00be0ec44ba8bcd00fa2eec15f8149067a260a029c37906260e0c19c8333066e0cb45de80330062015c0178ad1178a178402981490296)) (q (ReplayFast.packedGroup 6 0x3fc03a86c50a3a26e4231899c80eb155c1cf839d0e8e17243c9887d00ea15842b189ca80eb27242ad89d0805f08dc1b080d90f5a070430c87bb117e19b41cf874d17d6084436c839d267e1b043cc8c6d08be1b143a385c9005e2ecc17a402f846e0d8406c8619073a0e7c2e487ad17d608441fe8127022a1e640e08877005e03fc2b88075133e26944c780cd04dd01d61cc839d0c92113c2f082c3132e26644c98157132900be0e088770ca608dc1b087ad17d608441fe81270b6604540b586d900ea0e7c1cc839d17321e6463680f501ae1a7c06185e30c92113c2f0862b005e033c883402f939e274c4dd89d1005e0e3a315c9a3133e0934315474d81f652cc08145c981e205740a985c88d8b0e7c1cc839d0bd229e42e480ff0206045409385790a3a031c13789bd064a267a22fc075073e0e641ce89b1093e26d44dc845f0bd229e42e480ff020604540938579133a1474231c0c70649117e4dc839f07320e74189874713661b142ef87d712f6250c4f589ad066a2674078818f150a33c4231845f24f9128640c8815102e348224fc4a1093e128c620872514711cde2b6963c8e6b1cd46268c530e32315239ac7370e6a33da39bc71d0e3e340239ac71b19f11c8e38287dd0e811c8681b86ef802a3c42367c0151ef1189e313836304225402362d25124ba11748324655807a01fc0cd84850bd624ec6a9463f802e3c82304c577181518162a78b1e8b5b16d42d58c1518150dde15783768acf039c672455d88ae31e21bac01f1fc10db674f83751d3e1574744801500323ef47c48fdf06da51847f58ff70c7a4f922aec6771ff112b607780e91cf212b2232c2ed1c290dde22986cf26a90dd600b8fb286df006474f40ed8cc6137c33782610bfe03b21b6c23b1fbd0da635a86b31f710d9638982630f9a1f2435c8e3086bf16b4199914481c700041828ddf27e21714071813a863f149c671431b807e143218ac63d0cbd04a600086650cc609f40778261025203a2169c4eb16dd09661ee8ba684630afc45942278e461c8418f87d8843f205440b872082970aac3bf40ed8e2a1374b07874305a61d94b1c40318e6a097a017c609094208b411882330dde0da41ba821f031e246c9e1865505b600bc2bf81e70c3618644fa8a0b01da0ddc302940f13f61e7c18a402f846608c411684a106ea063c304891b2786195416d821f029627d4512835f0c3603640f385790afa287450d867d0ace00c438c802f144d052e1198231045a12841ba818f0c12246c9e1865505b618fc434891906da0dbc10f8377044e293c503835f0c361fbc06c81e714760cdc2bc8a6f14ce033c38f831b0295089e1198231045a12841ba860912364f0c32a82db123250bc3778369043e11940f385790afa15741af87ef01b2089c19b836504b11576119836f043e27f450085670e6e1c643a8831488cb182430d861901da15745054365846615e42be8a5906ca297a12cca3513ee15f42324227843e0b6c06c83370fde0dd448d93c3044e08cc1b7867d0ace1cdc3a687510d8a096407989f68d8b00c438d8a6914e215e43f2465593e628341af861b0fde079c50785790afe15f45098a15142219f401845738ae619522aec55d0e9a18a2302c4a10d8a18122b3c36f06ea159c33e8b9a85ab0b54631431593f228241ac831484b328ac4fc8a3306be09623f7c2d700c91fa601d80a08fc31304062406180c202fa026c849028201323efc0151e911f6e7a4801520d91f4e01b95e08fa30e74a2047b78ce64a2a3abc7790ead1dfeb1b86630efe27923d9c48303cd1ec617986588f5f0fc457744818902079a3d5c7ab0f5e2fbc38f8bfa8f5f1c7438d8bf08f572f3c5e6871917891ea600b8f2e8f470fc49ae47a1a0e21e7600a8f4c8f2b005484b45fb867217ea3c6c01b22dd1e1e00a8f368f0b1ad435b92608f07005479c4781802e3d0a3bec67724d91d9e9ed889d16b51d8e82380151e411d86a2d934c8ebf1adc0e7882711d51d762ce934c8eab402400a8eca8e7f16ac0f3473d8e821d1c2bb95188e731de460c8cd28e6b150c1314733abfe040a398c6f70d411cbe04994d4816b25dc05a8fb505e23f0a368c2b5020512ae130833f2ca10216007867304fa12ac99b9651010a06e233fc0110a12366a2f6c5ed0fd10af615e867e85330cf414c45658e2e1b42065c56501950b7e27782de82db1acc0b6472d97c62fb20c1c64503051cae33c89a88e53002448245e78d6633ea192c3250bcd1a9e33c86a68e4f0e0c57f408d8c4a02322bdc0090af5046e388811a859319c41644101873a0402006c00d2bd5021616780848bff0cb42ff434f8bd60d3a1b1c62706c51c96260938489e713cc33184608deb0e6499e46f39e5e41540528fce8533093414c46f186be0d6407d46e385da2cbc0f646df81060b9a36bc61d0c3e1b92246c01f21e10d5604d848d06a91b4e75c908f07ce4182368c60709de13c490946cb89da33aa301c01f1e4511ae301846a8d9315e407f4315866e036217ac11301fd08ae024822b176d0b9e02482e684df0c5419e826f049a228c45a82f4871f0cf41c7446b88d6175ca1d45e792ca179c53646c78286137234ec38728dd0b2e1a982cb060d1a66aaf88c486ab11e40f341318c360d5409881888d27187ca78469186a6019232ac5eb0c2a079a11cc0050142) (q (ReplayFast.packedGroup 6 0xf4c2b783f5019a16c4211842d0a4e0f641d288cf11aa20dc6e98f6722aa44040268fea819b079c22a86150845022623e83d3158a15bc35d8089019a16941d78d190846200451640cd88fa0f4c562856f004a033408d937b0d1d033623e83d301121be4562852707b2009435d80cd0212049c1d3821311a24afca2792c8824f0424932926d24d249bc09393be84270e9c4668dd3257a4ae4093c951125e37ba066c47d07a62b142b7852707b2009435d868b085a108c2c185bb0b62079c25f89490dca1fac066810901920ea446688d112a2240426592bd2572556495f41099442042493284ef24d904262768c96819b3cf47b38e431ef1022623e83d30d76022408484230972033468c88010719042623e83d3158a15bc35d85bb0449033623e83d3082a3572012c02504fa11f4066868b0d760f4c21185b10b762b142b781e7097e1b9440186e9004a0fbc34789491b7e33f41ce81090a4e0f642c182651b92049c109902d1c8650948134213aaa6390c3c0863f1a3a52f2093d1bf0036425a084c209169610ba066c02508fa36fc06786bb0d160f4c9ff854f0a7a042420a83b30972049c1c685f90bee03ac07b80cd0f921f1437685430e260b2a066c0eb05ae0f4c9ff853d080e200c06687cd0cc60a2403a841f01b10336401832704fa0c1a012c0cf08fa03341bc8385070608ac07780f115020cac19c815d004a0f4c1d984b90f9220040f3410987a64ffc2a78108804b11f454086bb0d16108c2dd83d3158a079c25f89490dd21b9407b82130f7200940e3422b88fa1aec1ce94fd06e60f4c093868f084617442f483ef045508b6ac29084824f0f4c1d68126819b033c066847d0d760f4c11685a5075a1742116c0cf019a11f4a7e83730d760e74093868f084617a4115cdc90a3505ce00d906082af0054786412787a612e4093414588fa1aec03683f50ba2049e2f88454819f000420940cd88fa36fc35d80ef01e22a041b9816728c617e421140cb9e7a032600a906081031aec36b8ac480eb4fac0fc82410dd101b623e87ca80cf005c7b7406183aa075c06c405f83aa075c33b864900af0a2c06c405585825244736402f85025852012c06d00ae00bc332836117d60844033808100da0184017866506c22fac36c82110d821efc30c87ad03822e643cc823701b20c4c63681bb01f6040c3a6805f07860f4c1d987430d2a21f40638391001e4c8c0d08e0f0b92056c24d8409004a01d4064805518a903263ea897312f623d44a180cd178627ac628407593ee2cec595804906d90096250831300ea0b1413888a311524ec49cb88f5115a250c4bc80c9019600940678299169e2d1c5a485dd0fad033e5af89eb1659009618980cd019e0a641a3802504664f72067cbd313d631ca065c0cb019a28fc14c8a46819b184423340cb93f60a644fc40c9831a064c318846713fd01d60648a07031a01d2064c6f30192093463a8bd518d62d341738c8281932d840128ca7193e1b7c5ef4075944a29045278a6b045a09b2036c02f06c22fac1088619038201b4064874d1cce01d2064c5e90cca07041fe812f000e0edc0648145182e1b22030c02f0cca0d845f582110c32070438b806100da01d41fe812f000e0edc064852080eb17a408187370e9a1f0423a851a80db170c2698627020501860e0871700ea0d845f586d90f7e1eb411b80d9062606ec02b806100da02060e0861918da0d845f582110e4a0f4c3a6802f0cca08dc061865317660324a7f80fe80db128404080cb0e3e32bc63d8d0700da299a065c4a1191234846648a6f00db0ae403640818e3a1c6c1628a69196231f4684806d8532064c119833d115d018602b8c6d038200bc332836117d6084430c806100da21f41e980670e9901b61b08beb0422070433280fb00cf0ff409781a7000d0186017866506c22fac10881c100c2032407d406183821c5c03a8c6d0f5a1cd402a8057005e19941b08beb0db2084436086190f3208dc06c831302220324081874d2bf20ecc1a681a10f56018438c8b4118b628ec36f8c4680c32cf451b8c45010608aa02bc02f06c22fac36c82110f7e18643d6823701b231b40e085c309ba14e408d823b0c4e0e1c07d81130196015c262824702b62bb202bc66500ae010437a844e80af056c036833a80ab0d845f582110db2127c3d684a1005e1b043df8619046e036418981c118ae31746308c3b18620afc19e808100ae170cb19862716860634089823b0cca08dc06c83130196310c33e806726d628f41168247179e015403040cb8d2a0e046d3840080af070411b836101b20c4c3d68beb042230c415f80810f7e30ec19e85630db2317401786650c3231b402b81110192040c3a68b432bf20ecc1a68c49147a17740b940c987fa04bc9a7408181f62a441fe812715d204540654057986206ec43e83d318861d3433e80f504621d4462c402f86c22fac10887bb0c321eb40e0866d117e0e641cf874d07fa049c2d9802f0e2e0204290807500ae03244dc407580ea1e4a064c05713ae1c744ee407581ae2fda017c36117d608440e086190f7622fc336839f0e9a0ff42d98127022a0e643df87ad0f3200bc4d089af138e0c9406380cf019227044c885790a3900be1b08beb0422070430c87bb117e19b41cf874d07fa16cc093811507324cfc3d68799046e036401785571766) (ReplayFast.packedGroup 6 0x16bcb0042578166095a42fc03b10bd1f6638987d890c311dca29485f8aa654b458394190afa2ddc37a819690ab170c8d385f581ca17d2429c533019d21462ce871b8e364cb2427c0171d29213600b8e9a907b005c765483b803e492a41cc03b0de920de00f94ac8c0f007cad64565802e3d5a0a3c6070aca13b491d40e5a81203940a34833803e5742417cdc10beb051c2fa84f6905b007c79a40cf82f6033a414c0171da920761708d6890370c146ef803b02f64c9c19894128d1f1adc3474819802e3d8240bc0171eed205600b8f1a901b005c7af456d8e0a15b2403c5eb0895201600f94f49003005c79b47fb802e3cf23fcc0171d9d1fde00b8ecc8feb10c49a147f1802e3c5a3f7c01f29811fae00b8f0a8fcf005c79247c7802e3c4229dc0171d8d0d9600494d086bf4c8409e435da9ae170c1ae830506be0d92140c7112aaa15242db84dd08de050ca32837b053500be10d805301da00bc140853a8bdb17b43e347e589da43e21fdc29107f5184e25286128fbb005c78647d9a98e09823ebc0171d7d1f5600d80171d651f3627684eb21f91f2e00f922080d7502403581468f8b006c00b93e51d75038e01f80e28f83005c74947bfab6240d23d9c01b1d75038e1ce80e3000d19c633887b28f7b0dec0c4423189c61324118461f8c3e4f523ddc01f2b5a1af448b87b9802e28623d9c2350f951eb600487d08f570f64a624541802e3c3a18cc0171d3908ce00d906c816f046c61e87110b7e1af418c8541046617cc3e680b70f891e7e00d90708e37138c38d4087810e086c017832d1af91e6607c818718711e0600a901c8eeb1adc9b0476989c6206a209c76b056a54bc20986252a191d961558cb28ea3072c5d4474d8d5e1d320edc20703b51d3622d95bf16de132497b473f89da207a066d3771c4203349bf41758a9605d22a3c7130556151c97f40ed8502142c076473780323bc2392d5bb20391c7e00e90208a63006477643778a620dda1abc70f06ae098a16ec70f055e154ca968af105b914c62a982af0a620b72215c54b08551c6e98283c08db30f6436c471982da50c455546f3871e0e642a4830728151bb61ef82c08dbf005c77946d78d661b5a36cc3d50a4e54e236bc52d2a6d1b3600e901e8d9310c45eb46c5886230d234fc0171d4d1a6e00b8ef48d2b160caa184e307251a4e00b8ee0877f15241df468f88624be4a718bd68d1b138c2c195fc8d171c441e2466fa02e005476f463b802e3ba2318c0171dc518ae07d8cfd01fd189e0e4870f042a39c2114c2291085187638782ad006117fe0e581c5038e07ec14886cc86ef154c1bb82dc8bef154c2298d270afe1dc22f1d349183905d6386839f154e0ad40ba863b0eea19b430c87bb2a1d178638a867704fe208442085ff0e791776a108ca28ba3003c13e85768857257c60583a3055e3004481842a8b93076435095cb120d16ce3b787bd2c910efe38383bf106116c638a83c58a920f122cac0130691160617795c48aef583c19f88408adb19bc45f456b89c6160c1c945618a5a39b22abc2032689151e2a1825e8a7b10a4a0294e48a6f0074754451dab2a47aa283ce9f1e7a10c47ad44f9802a40ba265cae5027912061778480898b2fa4af48ee08943188c403449f8c3a079a240c6b516d511f600d904488eb186c2e6447195720f4a237cb8501f9119e00b8f3288c7188c093445f86b604bc14d44498892117cab1912488bf0bbc17691628893473492482f3226910f6267931a885f4de4677442b957a543a211d55d2421107e2a48194882b044c16893508827154c081427184e2252a1fad3e312950f3e35d8423077311c424043b7865a1f9a1d9c2f104a10ebe23987b2875b210c6f685db0aea10121c7c54904df004428484f9078105161378144870f15140c3814287031c541e2437f8aea15bc6054373852e51c21a6c6670dd10ce60a18625281509be27d83f115620ee20a2c3390b4a09bc23d81448673023c33384dd09f614041ea83ef2af6079a0cac19502050cae17a84b9075a0fc42ca84da864b00442848506860f0b0c28485eb0c2e4fba17ac5eb0be2136a173c1e70ae215dc4b34063848612f403180c485330a648e4938722410a66173829905e648aa173d12f05de4542165cb45065e07e2162c66708550b0e28484da857f138426d870716650ae66ec8cdf29050a6617882ed23d509c633384de815315b42b5408f811e150429b822b08de0f3c2c080cb0151023ea2985410a6e08ac2c080cb011d09be2d280cb084509b630a83910ada1f0411583ef1085091e11e8e32801b0dfc00640a38a02028c123424d888e210a123c501089108cea43869328e508c65bf80f0842708ac280868f181a0ef205bc0b7042508ae220843c844b0314b17887f07165162109c5470d25051605981e6819f00eca7c893a816334542f583e881031c3459a40759d2600547c240258d7611f4067841507a62aa404080cd004a4ffc2a784bf01621a3403a40b19c2602c468c41278ed2346a066c69b2bad01d60da8c8700e902de561868b04590206012847d0d761ba43728081016d032e2da873e80db01b468c40899a5a022417982ef225902268e3911e80db02dc40586e906fa52ea026d005002a3b1a012c39d0d763724345808900da032c0128089082a051408d806d02121aec23e8dbf158a)))) (q (q (ReplayFast.packedGroup 6 0x1a2c1eb956b0ad5014e2a48381081201ec1cd80530026533c00386f3016d01160229498816f152403d93ff0f5e024c20f405388121a2c03d83d10a920f5c20382bb233646548cc917d00a6465c05b919115be5064a05815f08ae09ec4749112816f1fb4495875726c60a44671911305e202da029c68b0a9201ec383883100a61374302950f02f6050a203c54900f64ffc20385d515be529c0078097083d09ee13d8196880f152403d93ff07aa349c244864b1cf215f45838966878b1f9c8c043bfa74e03621b4c3691f850caeab48025258d0b562188bd70d1a4be215dc32b235e1ab48d94281a35e1fb48d941698d6e1ad491a4119852e52dc0e594bf10f221ec443930b0576046412740b78fda307a047c431184101ee03d80b70e2a023c45183d10a9208ec140955501fa302c2e885e10b5622420a2c673117d02de03d80b7077e05140b4869f202d05a603d8025016e425405b814502d25624812428180f60efc11d854915be0f14a0c947d167e032c0f3846f07261414a3a887d036d05a603d80b707a205142a48c3d12820efc11d82810d5a0bc4986931b05222164985935104a205ac13281230b06502c0b4872f00020de41be81f903710a0681890a3288e41120a2c07b077e22942a485a4816f01ec0a280b681af0bcc5d840b787a2035c20380b700f60efc16a807b077e009400d911b223a443c1409118877f170401f8169a5c2195a06bc3d1080e035c0b4801b230d05a603d802501ae02dc2038169003646143b6918882d3006c8b640d7882e02dc20380d705da01ec00d81690d6a01ec11d854907360f149ff83d5000e52641ec84210efd05a601285572389035e20380d7003645e206bc0b7022a02b420385b7003601ec012917722f61fb4ab6854927fe0efc23d84a108de32e406b8169261916de17885b6882f101c05b807b004a0f443c6889d0036466c3b69194880f01ec2a48417078a5064a05947d07ea101a2d2c3c52832502ca3e84078baa101c23d86dc85ab006c888421d86620a3a06dc2d510e902de06d807b004a131c05b40db80f61af471e407b8b6201ec2d280db07a241fa06dc0db0b4a01ec825821d205640dc345908105de225210ec07b0b4a40dc345908105de2ab42a4821d07aa349c98d8d6510ed169606d801b0b4a087403d87b08b5b03cc5c245a58b621a2c03d83bf246201ec1cd854907aa506420388770aea15f414884db01fa117c9a786ef0f7a1ad45d592b7114e43fa047c5a5011e16b44af4145811e0e340a248a5828a023c20bd3ff078a105c9e9438d87aa4ffc23d838c91471c54aab8e869107220c1d4489d8036466244cccf50c45225655693248f7b00547b147b1802a3bfa32cc6ad0cb10f160008549078a5064a3e940b0cce11ec32b85c10dba032a3bfc8d30efd1db6a3d87b08cb30bbc60145b7803645ea20ac34b0d410ce635a9360861f006c82d4281a8160bbc22b8658849b0fbc12641319d7e3af42b48eb681c31adc8ec40db882a036a03dc3d100f503061778bb080f7225403d84090672036c3b6827f0262210203dc30f037603042a494d705021524a6b87112aaa16dc23784dd047601ec07047758cf214a2060c3bf112a102406d8775112a1ef418781bb08122274831906920ce411c83287ed052e1d5c82f80c12816226480d489d8eea22543de856a9133115c47448958d16102444a84158a92500420a48958eea102455687750ad64182448d6330a490386007810f01c2162e0db964d037104c638a95550262162a3b6c7150a92302c58c857528f90ce611d85d083230ce43b640db8a925064a3e940b082a1ebc06d8e6b0c4a1bcc0c880fc910b4c8c43ac1b72c3e06e2439c283114921c635b86b323b91ef620486b32b351056a05947d0a921ebc06d846f0de610543de81128eeb006c187c5b1061d1b762be846e8db710c45ec46238392071414881cb00a90c3e345830e8673188c36e8494861f287c36d8339061e41422ffc92b1a1e1de43f68a770bfe149ca7694c4861f0efc2048775155a0c3c2b590688eeb1acc2048549283251f418784070c96190c2be88771cf2259c07e829109b604bc21b8bab2632410413590048673287c204801506720c3c3ba8f2090d71adc35991ce8eeb21ac7994339802a287c2048871061e3c343ba8f44861f08eca05947d0a921ebc0098c2501b60c3c0eb86f30726044c19c846e90e30054435856b0d6e3c7a437c4e314a921b644f888b05de07ac128811983de0462435c6b30ad7197c97d88d30a920f54a0583d908ae0ea42b58410843b19cc10e48698016008236dc6730812287c10ec1d9162653840e285d5001e0f440ee940b077e107c3c9821d0db61a823bfc9cd0725189e00a8f7a8b67199c2d942ad855a189a183c39f060d0ae633c82b8842713ec109446b893a11aa0f9d41903e5051e14e877e81db0e840a3408781da021a19cc549067112ae38784aa90cf0b6c53d46578cae502a215cb0308550fd62e083f48167110405945678d66546a25bc67326b10b561988566846f08dc16a408d896e02323bfc77f166d21960c68a288b4719dc2d144b1855e12c21c7d03b002a3c52195c6b30d5e471212bc0151e89036e2a487af06560e3c20f862504ad030655f870d0a925064a059433018212541c9817f057e4d4407e82d101b60adc1a8813890c7) (q (ReplayFast.packedGroup 6 0x570c76048d1802e3c7a310c62127fd23368f894a32249232eaee957e8ce3006c7594033802200ca319c8d1243d0ff60088399281223320dfc1bf002218ca0dfc1bf0022322c46d801111be19e41cc83fc837f00440df8633ab8619c2164c01b15b906fe338827d1b9a072c008867903720b241cc83ed10ea091c3198c2b01d2096c27180f305221bd441b81bf10651bd600f92968ce3006c56e82c98376238c164802518ee19c423b86f5007200fc22488cd04ca4c3cac542c98592232a2acc27d0ab123a62cd8d92919b19e400888cc91c706ec00883490cf20e644658c8b11b6237c1fed40907fa47ec91c830322a90ff61cc94090cf2238c1fe91f091c719e445f88d12461237eaad88bf0fa9236e645839925824ad490692490b92006c8b19409213123364668dcc8ab3156413048d58372373443a82470275179e49588871556073c8a941bf99de179c47e845725ae06fc04f48d18606454a467c0171d812336433858a919719e4008827d037237342c5823d059e0b6c1bd838303f2096c2c8830c8f2f225c3cb48c9804a47f2462c01f2501230e00f927c917f19e41fe48bd803e4a722e4c67929350ab614e82ac860f19cc2e4426f860e09ba15cc013057122ee9c090fa85d319dc174434f8ca60d3a32dc8730cb522e601d94ea916f00245c8487383c221ca45ac4ef155522be35a88ae8c3f138c30f443d8b3610f2459c6150b8d00ce4d5803303cd22c613583b2915f166c5644891912240d2205c65308163462454c265115122b635a831487a30f447b186b51e2122ae30d85c691530b8412d461f85da0484ae382508b7f2c8481f86b5213901ee03d92a081c3038492d42138a0216fc61e861f04252296418903c91470e64447489d80a22382098c019026120d641a84ae9137006444ac01d1d71224600c8eaa911b0e74172488580323af2221c5a126750fd600e80191d810bc600c8ea48147216498582f0801b110c2e0814907ea028c00689348d0b1ad4342487b8afa10121fdc0151ea90bc6480825385e2167c99883fb04a521e60128f7684633a04118933090d70ad482b48558862493a41fc52b0af21642418c6b1212920be35e85c527e200fcad0813a8fdb1ac47bb47ab83961eaa3f4c0151e5d1e0e3c1905c8f7b005477047b19e8e1ebe00a906a8f3b41c4029879c8f1b160c982477f80a647923b6c05324491b9e37384630dd11d5e07c85cd09c11d1e1cf8707107d1cbe1cf94d7234e170c0bd83af0a8a14e4072882f16711a3634691de8de747b495192a7254a4a7c35880548ddf508466546e38d6e4aca36ece7f07811b460bb92828d5b00647a1469f98d24aea34ec2b10205018e03195c282d321ac0b4416f886205ba0b4c16923951a56108817b0d29060e30b81828d2b00ec3f4809915a60712346c0191e211a2e00c8f2a8cff006478946758b3e0bcc4464415882a1a8a031c03d090a0844031807e8a3f1934329851e8caf0f6c7cd42e985161d1a031c09d00c6071209ec13d05d204da241c5cb007a191424194fa86ef216c08f42dd85ba0dda2fac4ed0be918162be81128beb2adcaa045b7885a2e4a2a4c59d0a91034e27780d28b6316842078cc1267516961e9951f1c1d09d61bd82748ad7168468f4557873e512213ac38b053e09d2102c95704090ff62cd8c0f28624cb20acc643022504b632586430b8d01ae1cf944900d604b40ac43af873e2152138c54b0ed60c841fe86d082b300f41cf85c102f60b1c2fa827080d70e7c2e0806b27e5037e386854b01be2a9a096c03d073e17042fa93f309fe136c26f81550cce226a035c06b02b20fd40968539075d0fee1fd812284eb09d44f1434f897a0d3c67044af8e1a0ad42a584ae81bb0374155817b19c62d2ca74454982821b8a250c6750e0e2cd223bc01107325122237c59f26750816296820488430bbc98843f9802219fc4a283f90166079c06585450585107e0bd94e919c5105e1ce888e880f13ec34e4087855e338a017c02f010d0e8e38a854b074613821fbc2b508a50f4635b86b31e3d06fe0fd81be878b13ac364439387ee065a08cc2010cf204621c0c1ef26164e7a168c28d11090aee21886b70cbe31e446984571c2e340a140c43102d909ee17793088477055409c41bd85e218e2060c493037a2eaa03dc6b723f5014e2d8854900f6550411d80530182454a11dc54900f62c1c9ff83d5283212242be827b03cd03061cd81150476014c20383c500f60f442a483d700a6101c345947d07b2030403d83d10a920f5c029868b231a46c48d982bb05020bc434a839481834abc060881882bf0bb417891f681834c9400b82f11ec5014e2d8807b0d160304029854907ae15ac35986af002e3dfa060c053037610241cd815f018208ee379823b05a22c02060c0530c7e014c0dd815f01810b4603d8093281508ee2a4839b01fa107c0a195130725057e03d83d10a920e6c0bd803b28122c1c67182d1056e0df41ac835101420264aa284770189030602984090d1601ec1e8854907ae08ec0af89a700261bccab58381082e44a48b380c122d5105e14b80171d86229c7784381aad60c0c20b8bb882bf01ec029868b07a215241eb838102be53ca20bd56b264a005c5f4415f82be005c14b8f4287031acc357927282bf4c341788125802e3d1205bc125056d014e029854900f6) (ReplayFast.packedGroup 6 0x166c44e840e870302dc468437d8066499403385ad06fa007c01980b7001e09f40dc81ef0ace08dc0b480171e6a1d7c772416984fa003ca0481830cd61552033c0670f52019c21e94af0fce213c05b81690789019e21e80b7003e1ba4033838101824b0a1c0c0b7101a18d400784310f460bbc2cd88e91ada0e0447347a3816e1be600b8f8280cf10f400f86e90df202dc033479fa5121b8c8ab40678182019a37cc0b709d61be435b83c515561c2e00b8ea28df302dc37c86b52c251be63ea8017001e0c0c8a986e31e8d1ba640a950b016e13ac3e386e915563f0a374c4eb016e003c3fa859b0b3a47ac895801b0dc62ab436446358182400221ec693006635ac2d6803329ee00cc05b8785046e0bbc21e837d8066200211bc033016e04920a7c18302f600ec0a782370612028404c837d1ae1060e6a3803b0a5e05540c185c680bb234c97d805c8c6308f40fc95d5070635cc0f141ff83fe577a23bc01f0585059e00f81668767014c93d42798a1618d2119c80308ed0176218948100b902de00f80b702cf014cad6410d80a60e7ca04906a816f04340b3950905c202dc119802514ba18c400d83b28467043405b800f2b8608ca086c00f016e059c389827d0bb2542417086f900f6097c330830104f224c441388372a16006c97181eb03f607bc0d8810d0dd2005c2458eb48df34aec5d891fa876740e41d992e28253006cae1904c80a3014449340b78c0e02dc00781670e2609f413c95090bb2097c17083010df21c2c3cf93d32bba570c094942b01ee0f5a3cfc4a1004a006c418470b84be008400d865f0e1657744cd8bb125c603640fd961d1866005c31e8f7c8e17197c00b863d1d791be6a84830104fa377c389825f001e09e4abf95dd2b86266c06c961d119a50ac1058c3282cf059c6c046e38736502236fc0d905fa15ce0c087d281c3007482940b7816e15cc20480330dbe09f46ef80e08dbf059c349c0330c7d1a4690880252431176600785d88cb7003c13e84aa82cf059caa9463b9bce454a319d5dd2ab518c603d80250d3d168e218836c82cf181c0b385a30c621adc00795dd0736005c66b801b27ce3a9a318c00f1195168e303839b001e168ca0487f102ce1adc00b8cd71dd9168e30381670b4655fc00d801705763a2a2fbc70b07361ae49bb848b12de536437c45eda9463b822ddcf3f1e86511c77245ad80661f722d1c03302ce181c1cd8567001e502420480e181c2528c89e4567806605ca1ddc3970369059e30385670ae6003c2d19439004a570c01981672afe0b6400d801707763a9a2d1c39b001e001c01987d52812454c3e382ed0b46206498e9447002e227c7ae88d32666399c5ce8f5e8b4754bc2a9809303e515ce01988010adf00cc007851482cf003ca1c95c30d7a0e6c38585531a7e059c2fb85ad03e5159e303800f0066159c339800f2a961af4a9995c3004a50e42b6957f0ade18f43e2456f8ade006c8119447213515be00b8f808acf200428ad5c302e5143e43381e2816f007c05b44778bda1f3a11bc8730ce6003c1a9865b046e1a440da41918d624d1c40e8bb0816f53d4019c0330eea143c0c88033016e11dcac5450f832200cc05b85150a1e1adc3f5450f8a1e14540c88033016e19e400883990abb50243188851295d14560c88033016e1f9a287c033016e0644ac543fd803e52721fcc0110a1e2ff20dfcaf52a7a32620c8c7b907320fb40df80330f7229741fc84a103220a5c1fe81be83230e6400881bf281200cc52e81910dc619e418186de87f31ee41cc83ed037e1ee40198a5d07f2128600b849687f30fe414b81bf0f720ff6008834903764c6413283fc87f3064490543bba88e3aea1c4c01b11490b6600d87d6837f0b2400883992892007c1648011037d09be01c826e837f0b0c0df8679003e004418183ba837f19e40df42c3abb247920dfc39923c2477c4288388832300cc0c886792a6506461618399006619e44b782d92b021c2c0dd81bf003e004494291fb06060644a04863a8767080484342d985860e64019867912de007c008942b05b20ecc2e483bb0f4614546f6842d156a2a521ddc0110732005ca048ee687670b641cc80330cf225bca1582c300222144a0486928713502489042d980661c2c0dd81bf003e1e7c0c8c3990cf219b4a96952f0aa60b641f7819085871f541cc80330cf225bc008942b23e20c0ca04915284df1af41c4422583ea0e5c17e817d0fa506fe38281bf0a32168a0dfc6790a32258412e828d29bd059e38586410b761ffc9ea414f86f20a2432d40b78e261562019c3990066525c47640819b4e19e400881b91b124c52019c1bf0a1255946d384b9085a014c0a78033080a15bc1618583003e563c97c80532ba100ce00f81bf1b4e06ec28495650cf202042e884b911da00444a284a1044a20e401982f500a617e407580f5264609940a78c8b085a02dc0b3826f0aba027a137c167053233d20b3d12102ce47aa05bc6790ba2014c008826e8067053c05b803284df18cc8ef4167a44a159c69283b2829f142400880b30b4e053c1fc8324816f14240088167030e1514081826f016d059e1c1814f02ce0b5c07843258a12014c008887b064a4f5c1dd86630ae64d9a476c1bf11d7014c16448e3803a4142119c01f0465237e1fd90768b7f006c2df47a3a86a1e8c43081e691b7))) (q (ReplayFast.packedGroup 6 0x5a400795c3003603048464183ab86556a0b4c051001e570cac18137826e05a458781ef00a2003c0c195c306ce552401283fc830704dc0b480510f5a003cae18b0f03de02dc0dd801b0306005c16c837311b5060e146825d0c622c3a0b4c033001e05a428a805082d304dc0288169016e1ac435a80171efe007c0128f5482d301440b4800f2b86562a0b4c051026e02dc007803302d2570c0c184eb03fa006c8498b8711b507f632f88d309021b4c5d341839576120437c4169873a003ca248673081202dc007931b1262197c00d8303261624cc41388d3157613ac9a3954d174e087c1d586010bae156c252818305de05a20c1cda92c4505a6339800f25a5053e007838507060a240fe413f87ba3c5209bc051001e019eae1957e80a3003c0288021016e01445878067191619dc0e781ef051a04dc498882703d60b84224852b046e1f4c28b88aa826f019c007801f11961502033c13700ce014458781ef001e00cc09f814f003605a47e39213209a10c42b291310dc61f2a0b4c051016e04dc9018b0f03de053c13d813e829f02dc09b920300ce014458781ef051a003c0198fbb078a475209fc0b7026e480c0338051161e07bc146800f0066499c1e28fee826f019c09b814f00a22c3c0f781bb0306166c11881690d6e097458781ef051a19dc007858b05b603a4077813f09c608f47e48b871d2908f635b84311046103a118c18300a2019c09b8b0f03de05a43494183801e014433b825d161e006c0a7823d051a02dc0dd858b0a1e0dec1c18309002e060c760414f80ce04dc0288b0f03de053c0b482310502213a118c05100662c3c0f78067026e053c31f81698d6e09ea0a7c0b708ce02dc0288067026e006c33b800f2b561a6c00b814f1d8104de3f58067070216b40078137002e007cabf86e31e1d04de3e086b30b36103c473801701463b82033c051161e07bc05b87c700ce480c916827b2551019e3e38051051a19dc21e87e7001e1f5403386e31065019e17786b5001e454ca4c94a510b605a2028c0b7001e06ec02880670cc619cc09b827d04be09841a881ab061a0e141c181fd83ee37820d5c665111d05a61189152826f04dc05b805100ce322c0b48245008600cc06381ab258248e498d896d10b20bbc5d58493002e3ba414a829303fa1684090894d0f490916332922d255212041f6907882d304dc05b8067191601440b482450cc202dc019931b035625b418c859b09ea115c22492e317621e9c9a381fb27364b1218cd31b1202005c965900b1de9091609b8169016e019c64580510086003c019931b126224ac4b6882711ca06ac89c808903d62b3c97c81ed093a07f49db87a5048a48720d5c36d051206ac18f4245a6364c2c42c91392282187c9964169826e02dc033866500a205a495b923309020fb483e4169816e019c645931b1202014409b82450ce600cc27583191d02454c1b68289046e48c42c1816886db14ac2c885790a3617a42f8823703ee24fa18cc4eb255a2e1c7b142458cca02dc019921124c212041f6905a826f019c02891fb0b5a19943398137016e322c98d8901242a09144479126848b4d1c2cd920c826f02dc645803323a647cc8f784eb170e3c42033c051016e09140338c8b001e09f40dc81ef036e24c441381eb05c204da033c31900ce48e218cc24506320bbc35a800f06d34c6c498930b104e4b4a18fc2370f1a24fa033c067048a0c6418f8a9901821ea218fd2b100ce091418c84eb24621ad432f93331d02454c00d8bab099a0a4418f907a8633091405b8319240602dc91e800f0606006c846801f0f3d0c66122805100ce10f405b86f90d6e02dc007892b1262221c450831903d607bc0dc826504a2492218cc2e10d6e197c999900b09d602dc99680170b06371477a42bb806e5042122d1fb0702019c8f886b30b364d1c904423782a200dcaf88dc4839f003c14481f70371019e01994f700ce08dc2d68033016e21c4028800f048a09f40dc81ef1256221c55581cf09c614aca79424580ce08dc2cd85ad006602dc438931b24da05a490b41f5803e495209bc25b03ea07dc16782a701b1019e028803323a600cc05b878524c2003c0dd801b125624c482d88871142019c0db81b903de073c8a98591026e07d412241378a5616440a8803510e60e5c0c081110a3617a409b406784ca09f42114051816e00cc0288c8b00ce0c641b485a306da19cc1be865f11a6340c95c83db05764a121bec16d016e197c469801f07560aec275929c86d34a8432f88d326664b4405b92b5001e13ac5d38e8120ea0f6c8a9927b0dc61f5218cc033016e01440338c8b0e02499405b803324e2166c331866100664c6c27a84570efa05a4742827d04c20b849718bb1072a07ec9cd926a82d30bbc2674067a3b247ec8f885a302da4832028c06706fa0da40b4855500a20c622b2c2f30b4235b22aac56502d315541b4816906fa02dc3858567002e3a822b3c59b16d115561b4816906fa019c028c00f04fa06e40f784310d6e09f4007805082d30da41be8067087a203435a800f04fa06e40f780b709d6179c00b81690ce110f605b92b486d30df4007806704fa06e40f780b706d2480c7dd91ed078b10c402843698f8e0df4033865b016e0f147df8fc306d23f0427586d70cbe550c7db93330db10f16007827d037207bc21883810d66) (q (ReplayFast.packedGroup 6 0xc3e04383731916569a043c167052e0dcc0fa80af0066097c92590df24ba13bc5648ceb27be44e492f8527010e0c3a057c03306ea02bc00f90f10ace43d2057c01f2b4602ba1bac03306ea43740198db91b6a439c871804307fa139c274816d09ea127422c891d11de10ea1fecaab21cd0dd61ba83fc8303060404c437589de0dd4555925486eb13bc0b386b7116a33ac99693df24ea44e4293801b055e338c83441f5852e0dcc0fa88c306e60a5c0fa8375118a1ad416995d086eb0a5c1b9883b03eb00cc0fa8375091a2a6400f90f486eb108445e829306e9108635b82d309da2aacae98bd683eb00cc0fa801f21b907d60fa83fd803e49420fac4ef155607d21e8c0171da10eae2788b871ead05de278954302ee0eac7b243c58ce609cc0f081b687574a0c2ee9262852f004c01082970f8e0eac14b80330a762344359859b002e0f065648f1a87570a5c1d2c1672a150a5e0098021052d0e260098020852f0a5c1b9801307320e2497387d4871300cc3fc961300260e641c4915328121f521c4c84d05e618e4277880c852f0dcc1c480170d6e004c33c83990066006c42882968713004c35b83990712005c7c1801b1592233c2ce94090d350e2635b8013117d0dce0b3955286cf2b2475e42479bb2091c6e6431d802619e443a833119ca33b41e04315856e42da027c479009d0b6613b948a856f068c0ef948b01b10a567ee85691fc509e60ef90b716a24fac04e420b8ce654820dec6b5252d013e105804f013d05c6592817082330b641c440c190a20dca051c03b066a14ba022c01706ce011479080130cf20e6478580a300a6030408c8f2d0d62006c7568a5d0aba3c9208cc03300a63c9c76480251cce3c9479786b709de006c5c58eac8183004c00d8ead0182570c79240c19e66014c6918f268147005c3018045802e0d9c02286791e79011600b8367008a028c78681bd0a6a03047888a5d0ba5030629a8f1300260e641a48f1501823c64357801b1d5650242f640c180663b1c733896f1e360b7c78e40a3808a005c1b380c10146014c009831d073e00cc00d8119003e0bec7a74119803e3b347a8876704250306022801706ce030418f8279052a3d6c00980252a6629743d986b10036046475f429580360a5214bcec328123a9214ac6b70026172477680130732502475c427980260e6413c8f572a660a5213cc6b700363ad4a048cd71dd1084e77394091d61030674b8f390182007c79a839b04263cdc0129533287216ea109c0331d961adc00d8eaf28123b9417694990282167459440c18066007c79a80c11e6e0094a998f3f1e861ac4100801b288e3abc1098ee4818300cc7658e97003e3cd400086b701823cfc100801b1d5e084c2a48ee4842706ec0bd83151e860a5c6ba82e1264e0de41c182b70e6503060198ecb1cce3d0413584ef00362bdc75782791dc9011600b80c1008a06f60298534808b005c1b38045018200cc009957f1e263a4c7638f1f07325024ae18ee1015a173c5f481bd0b3e050427186dd15f103061b38017008a0304009803304263a3475186b505de0c749888ea08427014c109801f1ea9084e029801300660bbc1d2885b003e0b2476694cf0aae3b9c2218f468183005c1b3804504260f1406080131efe1ac400d88db07550f1601283d1003603041d5c01307323dbc7b18ec12812172477a4213a8ee011400f8212874b1ad4436421380260e640198ecd1eaa3d2435a82ef003621b4758885b281211bc77340459e1a0114051c0531059011674b80331e8a0bbc765801b1d5e1ad479c801f1e6a0e6c05194091dca167c02240a39e723d1400d8eaf05de1ad400082131e7e08046ba81ed05220a5c4448f43014654b42a98ee510ee065a109cf39004a4d9413c83d71e8644e42938aca82370c743888213023502ce0598013007e170446a82cb2c360ae409d41cd839a1bb21cac48500fe066c1a780ce87271ad42104385800209e21c0cfa928123e2a1bec01306390dcea0490a686db13c42914367802e0c7c0198f1706ce1ac443c849686cf197c0298ed5275e3d9a1a8c4f1155d0c7e00f8f4c8633000428643158aa654b41c9885e85b300f4abe4295804a014c7b48f6d2b0e511caf28ee8852710c413d428197623d3a13dc4ed085e23a213cc17b26ee122c42942618d6a1adc87f42458d6a1ac488641ffa17e00948644169970213c446e414f9a0648ca09fc431081e21bc1d240b787b604fa047c3a10c16550c1ee8f1680a3430c78985dd23fd00ce028803311f209f4b0783510ba219cc05b81bb011e053c0b4408f816e014401985d111f209f4b0783510376003c339899b011e0c341cf940911d5023e1c283291bc100ce122805100a600cca6981ff001e01442ab839f07da50241228053016e007c9158fc5243e023c897425f90e21e148e9424580a202dc0298311002e007c0608f54847b3ab400c90488437142c587825d043609e4383962d066a35f2118c45d25ed07fe475805083fb003ca1c41f381ee03cc0f941838b064d1a094c4bf0d41014602881290add05a60d5830c825304a4028800f030504a60078051016e05a401295c30b7e01440948169062a003cae18025004202dc25494392afe07fc00d90a12136427c33a902282d301441ce800f28920b2209bc8c923c104a609b8051001e04a40288137016e) (ReplayFast.packedGroup 6 0x1d6c15781ad05ba12c413981a90346049417087b50f8615c42a880d912e217f407d81e703121bec05e824903f602740f640af826e014403f800328560dcc3398033078a06b416e81cd278a0b8406c81df036a07bc0f5809d91164ccc00f8017015e3b9c3ae8f5080070274001416f8ce6077c0da82410829000e389820b00060f149e281d302de03620e9c67303be1cc437b834b0d45035618082a927410276339871304161ae43fe80050006074ca6383c5278a0c0412a80d912061dbc0ef86f70ae21a8c9fe86e480ff01fc3f8408f8cee1c4c35c933f004101fe04781f506e60354a15954b04fe0144410961505c2008400580011bf200cc0dd807f03de42dc16792cf03c6090c00b87b9013a115c76a941b1dd901fe1d081eb11164bec00b807f1dd9035606a808e83eb07d43fd40d580a219dc06a41f58712023e3f88033048a059c047867903ea08cc3e684a12a864f7c1ec852707aa20ca122c1f5011e19e4400423380f64a9494f90f70756495a0fac08f06e600cc11981f5105108ce02886651bbe06bca0487b88403476c85e8c1b223d04de5bc805081af005c7af8f370cbe0b4c31e95d0811f097c028808f1bbe059c01980d723f6431c11991f081af097c1228051011e377c0b380332cba035c09b868d0942080209bc1371d8d035e03d91e101ae3c4a12fc26100a2023c12f942b1262209c00b8f5d175e4b52130c08f06e60984019882884c301446ef81f58d6e07d212fc0d500a105be180816e848b023c3ad4233a856080600b81ff8782167477041f5802e066a0e9c0030955073618082a7274105be35c8232811f005c0198ed5011e125c1b9826500a203540b791531ebe3c447ae8ac9126213bca4a8bb082df125c32f933302de066e32f93331dda1674a06875d27263d020b7cf1b0eba3b8206ad65d0c0d023e047800b006e007c003839b1e99023e00b816f06e609940198497011e454c7678e9b1ebe24c40a084ef01a9023e24b816f06e600cc0478ee11d8e16741e0408f80663b54776865f25f64ccca06808f0eba3d020b7c0510066206c3dc4137803242fa092c5b32741035e8ff91f9039a4802047c3a100ff141c57a406781ae3b2a028c12500fe00cc00f8051026e47948638c7715cd014603f805107121f72028c03302ce01fc09b812518ee019c04780510066059c30591e527be149caa0957e811f023c8ec406780fe01440098066826f059c03f91fa824b0144360807f0066049400f81fe824b049409b807f00a21aec012816f00024d042428a7282df01440128086826f04dc0288025100904de02880250026021a092c0510d82059c03f801f026d01fe03f894100a1035e7a08f35291e3d0a03fc051006601fc13f812501ae58541708025002e2ec476b40d780a20494012807f04fe035cb0a82e1002e2ec47bf40d786e6014409280d700fe09fc010961505c205bc00d80170d6a2ec401285f51d7505be0b982dd0335049603f827f0cee0144b0a82e102de04920c8c4f70c96065a0b7c7091119035e1c4807f86e60144019807f004a035c122816f0066005cabb8ecb1db211fc275847082df00cc02880d70026570cabb40d780a201fc012837301ae05bc00d80171e8a3b047bf86b10be905be00995c32a9d035e1b9805100fe035c0b781910f721ad42fa819b88fe005c00080251e7e3d0c10086751dca033c0bd853307a506460b786b506e6014400d80172872570c0b98ebd2b2e3a9a0b7c6b506e6014400995c30036005ca1c83670b3e3a9a06bc2dd00fd02be00f87f680ff1bd403f8373015e05bc00f801705923d3c7a8819101ae3b9a0b7c0131009049600f8017050101fe028816705921aec1ca819b00fe19542f58403090502be0288087ab860b22028c0870f8e021c019853b00a202bc092808711a213b4010800b0d66166c67788ff11ca103c3e04125810e0e92028c12500160144043803302ce0a5c3058aab003e47acaee847c82d33c5c57591e4824b0a5c0b380870066014430580af11a21acc2cd8cef11fe239420793471f7d01460438167015e480c8ff81251f7600cc00580510c664782092c03302ce1b148614087aa96021c13f8297006605a409281d30042585400582e10036007c00b95cf1d1a3a9476e82dd086205bc2cd8edb11d2149c47383d712da341476b41d382ce00cc1e841698d6e021c14b80af02d213b4010800b002e074c3648ea283a7141c13d4169810e21a4057808702d2008413f961505c21adc0b380172ab63a747b785b11dd20e145d88f6882d3059c41b40af852e1fea043c1d3010e05a400583732bba02bc01987cd19164cb400d90810b3e18ea0e9c0af02d2021c1b9829704be4974019816721be2b246f39138815f05a4005808706e600cc05795dd03a640440e9800b2bba00cc2b3901483a7002caee86b709da074c555953e83a713b49a38aab002e16746f38ef482d305a4406837302d2074c04388ad2c25074e0b48297100105a6043837300661adc057816903a600cc00b8ed883a713ac3648aab1f3905a6ad186b706da13b43649000815f0dcc14b80af024b00cc41e40af9ad622bc092408786e60a5c01981f5015e021c3e6816921d20984aa183dd1d9d05a61b9829703ea02bc01980870f9a0c3cac7927d1c92393494080432a9a4d1c0b495430c02156c2c384a503a5))))) (q (q (q (ReplayFast.packedGroup 6 0x24a2164c01719d50b0e00b8926855313b414fcbad05010a5e31e8281802e197a0b8c017125905be00b890a82630a240724117822e0a5c0988053053a0a7c0ec8673082a05bc483837f097e176c1ff416fa85218243c9413180a604c4164816e8263163414080130cf215dc132871513d2138c14f909700a604c400b81708263005c14080130cf215dc38a89e909c6099414f813085030a7c84b82810552583c13e82c315f6005c00c954309e23a92161ccb505010aa615482ab02dd0aa60298adc853f27c414bc00302dd0a161ee83df20bd09c614282711f190a1600b888520e6014c844839b128220ac83e94a3204509c600b9065110a41cc029908904e2005c442907320ca003c36d907d287241048118b6309e64152138ca7f0a4502ce41a8270801b0df42d3800d016505be029816e843b005c1a841f5802e3ac482c8b8720dd01de388839f002614a41be89e9000e14040fa8645050a1aa42238843098201dc0fb8297033a08749d1841c852f1c4400989e90a0207d422388430a523734324887d03a10876147837b299901de0098dd9023a337c03b81cd04390a16388801313d214040fa864506fa14a417d80410b860d741428dd90572337cb0d8139051e0d8c19987c8850b4e940ef82cb101e091c3e4428180a641c213dc05304f32c7475c4261906a05d2105c1d7041505660ac818883eb16a429c81f4849311ec5ed40c181f6040ca7382d7018103969d6961901b20a8c0724245a59e0792072d61900c2071a022c39f0b86469c1d7872f01ca01120ffc0190f5d006e49d8d7127a1005e0ff8019048a005c0ff86ab00360984ad4401b848a005c012801b0f76468c031824920e1097e3888340848b005c0ff86ab048a097c6178261922e0054452425f802e091412f87bb03fe00941304273804a1eec130d17100c6005481a425f802e31dc012851c80670c64019401783fe50ac00b8249158e033400c82c2802f005c12f86b722e9097e00b91ac84b3083ca53843880bf002c33b93c100be01fa12ac0192345092600a81fe802f005c0ff4245803207fa121cfe500a63fba119c1d728d5084e00e917e84174ce40d9420180a625720ffc003092e08040ff8025112a3d32100c4971e0a018c0ffc7ed1e2d073638981cd25fe394c193806083eb1c4420384dc83c7002c2ea41af8cf206ba0efd36f290a37620e9d4091dbd06f600c8f02835f1fcc6ec41ad8dc237320d4c3db0a5a4c6c32f93df12022364469801d09ca13441e6846b074d066e2b4941705810616602919c8307527c814417f803214da0b9c65f11a618da0b7cac1205105a6ad991a282cf52c48c541618a3622da0a2cfcf1f8e096474a41379cc65322092d31304c6040c67181850619046608989710a7e1dc2022c0350e0e218c0bd86c70a8a14e40f380bb06a9000e30380450006002c08c411b873a19dc172411980724f4a06bc6c311cd000e001954a80a319dc14281e10365000e02280510c0e005c00580030cee379c78b95ab1dd9035629385830321030616d81b280f7166c3fa40338cf2046a00dc32b0379000e0228941008a006c001800b003e477caee87d48007006c019853b0006006cabf4003808a002c00195dd08ed000e00d807b0066030400180450016482498d930b124e4bc4305826b04a20b8406a95dd02d103568ea8ac91ad20802060c05301ad01ee00d91f1003655fc02280d70036014c33c8399001600cc03d88bb0182430a03dc0d7008a002c1a4800300a6006c06a807b191650ac90285f724120b7c90540d58036011406b800b00a60e64a04801701a9000e001801b0fd5035e00d831081ab07fc78940bd83de3762057c665292d02761cf94968037552c04e866502ce1adc022800b00660144057801f017a556c00b8cd7003629fc2918212817b19e40b940af813a1994a4b8044813b011402886b70016006c181801f013a005c00595dd1e99027600b8eb11bce3a9a028c0450006006c828949707360142047c2ef010f1adc1b4405180061fba022c0450007014400186bd073a372402880030d7a1c4c0b38033010e02f404e860b01aa051404790bd219a432c86289371d8d023e02880030d7a035405e809d0066059c30580af011e035c08c8d2a81af4cb42c183e92afd035618880bd811e02f43588816817b027402880030d7a181c0578033017a005cabb8ecb1db2060c1f440bd815e181c04e8003002e3cf42fa87b8815f181c04e808f02ce00cc34f910102ce014400186bd002e556c79c8f6b1a2a13c45fa409d8006014433c937c810f0b74001809d010e06bc3ad409d800654cc028408f80060094303400380061fc203fc00b0775000e03f805100660dcc001808f2856027400b8607015e3b3c5738f36815f01fc028800304fe0274303856d0736005c33987130f72525c01088212c2a4f1400082e106021ed4af980d903be09e485b845703de141c62f409d8b2a181a001c05100fe000ca158373015e004c06b809d00fe0dcc0288003285600cc00b819b1da90276028807f000602740578001001607349e28673006650746ef830510360d7c14f81a301f205fc06c84150df612549ff8606815f0274028807f078a07349e2816f01b1027604e82dd1065027609b807f00a2000ca1583730ce61c4c0b38033015e004c005933f278a0354290844f02c2) (ReplayFast.packedGroup 6 0x3b7c2468ec489eb55cc00490b889d3167420344e7ab4642e2272c3991601084e029821282d3014c0b444c185be00541ec95c1205d12f638384fd0e8a15c426e415183ae0542250c281275e403a1bdc4eb08790d9e21888d325f6340c1e38366856f11fc06741e1a356014c250414983c20ada006c1490019006e01d801a86cb19dc1b241ab86f606aa12fc6bd04bd052e08b814a895f014c37944a1853e46e224ec4ed217107b617681ec89033c6c1be8f0c889709941e0444786064452222c265050d06760ce81c713ce0712082c219020a075408e443f87160e0c0fc8cde882f1da416443f39dc6121c79343ed88fe29742d243bd8eba49421cbd15321be3f54ac9926086cb0a2c391435b8c4a18821a7c1ef061d0c560f782b9039102662ce80988613167424042fda10600547b242979f8a0a5c7e742dba4463f14907921f0e5a127216bc1d50c19033e67083d30982033a165c4eb09050aee7af846f1d410ae61b981fb110e07a2143c29107810a0e25b83f30d41091e00785d4847f10c474c4239878a0b7c61486d0846f489c91484392445089691392290582488a0d5c37906b619420c0c03b041a06020bec03b0a5d05869a790b480a3014438482ff062a0082087c013021d05466ab86a0822300cc33c80130222043c99441118eea00cc388867900260df40018053073e45fc90f90d11e46489c2ed922328aa2124257800713d201dc914803b006a138c21c912f1f8a09940a08dcd01a2072c01482c0821f0a0497d88d91a3e4c042c1842d077a0f64a6d944c81870ae46e082cb048d02e600e889080e700748d1406980a656ba01bc00322fd002600481510576030a004c4170186002408780690c82186c30b87d3006e24fc9c881b919be08e41f6403780d2186c3e986150b7a030c16d8151006e07dc184844519c501a62c184170186000c16d800900d224fc0fb80730bd222dc2958ded05ae0994a04816102f60e5c170823915c6115c8d680b911ce4c2c0be40b9959e45d2039c069127e030c03980b9021e105c1b285c703ce20fc14182fd0ae60e5a034c0c300e602e4087841706ca00242f5939100d2171c0e78cdf0dbd01ce087841702a200dc00480730bd60444225410f8186054401b800901760d3c03940c386ca0b6c0a880370012043c06193cb00e607dc11b81ab0bd6191421f85c68357002401b8151018601cc16d810f279607dc11b85eb11461eb422540c3882e030c08782db094217ac25e88a30895030e087836505b624fc11f81f7046e030c32686450f5a171a0bec2512305043e004810f044a15ec2729385035606d2087c10f05061642088c009006e05440be89ab03ce044445b417d888e01cc260884282c308fc1b28151006e00243e9852f02fa191c06c864d0ca6043c143816089cb15ec25e893e89a3000c8d644cf8b060e9211fc151006e0024039823f127d128601b84a1046d13366b4902e8963014cafb447b89da11ea255c4eb08f512a627583c489430e0c1bc8009072e0a24317449f874646a224ec43105bd005e00b86ca8353005c0d4419b802e066a0b9c01702e5125e00b93088463005c1184295802e0a5209fc017027d123600b85b08917005c3774177802e05da243c01710a106fe00b81be890b005c2e44483802e2e1a240c017194111f600b8b6288f7005c3644479802e58fa16ac01705a911de00b889888e3005c5ae446f802e1b6a235c0170bfd119e00b871a88b3005c3114443802e569a21ec0172a8510ee00b856080ab005c02a4439802e15a2217c0170ec10b0600b82c08847005c9714421802e2aba1f1c01707c5107600b954c8823005c5b7440f802e528a206c01715650c0e00b8302880f005c9a34403802e229a1fec01725e50f7e00b951c87af005c68843d1802e2b221e2c01717ad0f0600b93188777005c99643ab802e4bda1d3c01727bd0e9600b92f8872b005c54a4385802e35d21bfc0171b090dd600b931a86e7005c495436d802e4b621b4c01726210d9e00b840c86bf005c2084355802e1e920f5c01703d507a600b81e886a3005c98641ed802e07b21a5c0531e0d06b6271956507b2099438e81ac8693005c966432b802e24c217cc0170bb90b4e00b82d285a3003c168417182e2517a16dc00b006e054413e81ab036e16440dc82db072e0bfc222825a830b014c0c242f185e22e945d1867d17290bc61788d070d02336a178c68319b1026600b8c22800b001404c42ad802e2c8a04cc35906b6026210bc0031e0107d633b9097210a07d414b867920c107d600b8677212e19cc33c865f11a607d465a905883eb13ac5d38afb03e906be3298793120d052e30e814b20e213cc4f8909716ea005c98d89012b7a523c178414b82960a740d782770bc906be15581af038e067c0a341af853a06e46ec81b3001e07540ec8e131ca6199c0d781c904b60854571821701b21b9417c84872a021cca0d7c01703b2072c2a381af04960a441568a850a464212156c017212e0ab402a905e835f187414e870904fe0cac19981af0e761fcc3a08e790be63042199cad51b7a0f52195c27f03b2529c32e88691b62585218cc2ab29c10c465b88e0f092a190c24f8d26861f005c96d430d854a098a142cafb050a3aba180c0170d0d0b96b0c805e85bf005ca1142ada0ce0ab482342dd84521eac61242cf802e)) (q (ReplayFast.packedGroup 6 0x5024ae1912523e215ac087920c822b34bc035c06b073e148ca4b836e80d7084c34581150a6201ac00e80dd022d01ae00f8213022a0a548c1806b06ba470a035d1bd22ea0e8c8e0832305aa045c0358184852b000c88b4213ab6a04541098295224a458c13587110d1e454a14ac043052a0ebc2914295850200741b3909900d64ad2109c11505020d9c109912523e20074035903c8427010c1778bab0846007400c829103f6070c0ea8eed00363ae20b9d24700a2460a08ac115042605cc00f91c30e2209ac34791ac822b05cc2cb81150e220a54176826b054d0a5608a826b052a0454388859702e60a9e3479230852b11c40b941158b2e05cc1098115089211c4924426b8b1e148a0b9c2132b3a007413d858f02e647c2109c0190426165c29442138d160bac19c95b4840300746e08116837b0a547f0419785fe0c32059d1f31e22328c860405180a202ca092c5072465037e00a8f55011e3d1a02dc2ab0249011e00f854b037a037c553850909f6065c028837d237e016c190858306562284100910f214a347c135804684030df48df8d1f003208044588ec4837b00b40288aa709c610840de40df80a252c202dc01f237a01461cf80df28120142016c01f0059011e2268200805b56cc02985db294e53840fd8291003a09ec9d382a705d2061c023821304be00b400c8ee52ac23cda016c6730baa037c0ec81dd003a09ec02993a705d2061c023802d00b61052109c24b01120e14697402d8baa002c43f801d04f60a9c02980df274e0774a53820705d2061c0078163062600040ec94e10cf6463c37f8ddd0136194c25f80f306c6241c3c9879b05160ca401641878baa002c00094e1294e151429c80f903ce14cc25b887f231e026a023c0470baa037c00081d90ce6529c0ee818709ba199c3838415231e37742134187803a09ec02394a70baa003c0008143012e061c16284e0830f092ca53801d04f617540078143012e022c0ee946509c60a9c023858f015a538415880df1012002c02993a7040e0ba40b1831303f6076433985db0cf6135c1a08419030e1e6c14581ef003200b41ec8212830f10545939590808f1754007801d04f60a9c005805301be4e9c0ee94a7040e0ba40b181fb03b219cca7085db0cf60b64079818706c6022c04b82e712ce1c44a3784e306821f0c0238415164e1bfa023c3130f360a2c0f7804707b20064109c2131e2d011e227802d805a00641e583c9160a295c61f8ccf008e2a72016c019064a0f1c66e8b971922296c54f8813068600b2192cb1119ce313c551804714c50ba62ed864b0c9a0ffc37f84b685cf259c2e684e10e0e2c9c29282e70aea241a16cc1950286192c3218966854f538415885d50016003c00081dd049601ac0bd83af09960a9c58381950c0a15fc48342a789b21afc1a0407f80c201fa13fc1991a06454a13ac1ef03d105960b2833518e1098620286450966062a12ac053011e4a5a106c2ed0709081e103820d01b108c693d831b229108068d6858f238505d6a7094a7052207ec342414d80a63c3c8f1848323a1027687084311f3101460ba85570165013e029839f1b4e1424ab284b9080a0c940a684fe805f00bc383839f009e51b43a3805101ca0764a5394e126fe1e6c0fd86d5052207bc19b84b705d20f64271809d04360804689888b03d2483210dd1cd0427220c0f4420180a61a1444880151e1e02e602980b8813b00bc1cf804f28da0144a708291294e07ec1be921723b21a149384051800605a2027c003005e014410d804f0016027413d8213000612c433b800300a60074223404f8436134410080032ae61c1c02783df2375086e1008051043619dc017870702ea039417d82e507060a2cb1c87450fe6140c0dc879b000208c413d8053003a0a6400a8f471d32573c773848d1ea908c61088cb3070e1d5c0f2420186fa014c0a4c50d1e79016e1be871700a612048e84051843619dc383837d00a61aa402880e505f60e0c14582612c721d1467987f327760edc0dc817d000204ec2c1805b00e60df40a4816780a6493a0a4c37d04624182039d2eb2495016e10d86a900a203941458707070619dc130963919e64eec3a282fb076e1fcc0dc80010276160c0be84e300a6016c21e865724f5016e029805b1d72120c847405b803a11e47ef405186fa000c02981670d52000c268886304360e7cab98201205e133c27b404f80a645c43478fae805f1c1c017842b04ea19dc4f8882104fe0a9c42084bd0292014439e85990be60cb402d81e701b21c1c410800300a6178427080f9009e01cc08b40518e0e00bc21589f1000646b413f884105c219dc25e837d10d22084153827500a60e7ca3691c300a213f4029825482932af42a286c680a3008443488210cee0b640a4805101b236c412086a307fe12cc3228d1b0dd514a60018f0489030064240421b8cee0bec10d4523803a09ea1b8cdf123c90d5e0298117209105be276816e85430a843c58356867f0dc419f451d833a1d0a28dc2a5028d0a8e15182b101b108f60e0862a8417007411e415182a2082a28bc0191da5145625f86fe8a1f075c99c81b08a1b006492744c78c8a4f82121c37311ca014c263839510aa3e944b58242835f054433981d9082a57340d794b48a17194c3c941518ce605446ab95cd120d141e792921105f2434a27ecefb1d22) (q (ReplayFast.packedGroup 6 0x99400680731966035c17d810f002627a427185d5039207ec0918127801a0bec1fa83390171048e029823706e6221c0888581252d043e00680d7111a01cc659802f073e586403494e1033a071c06081a30312001c9f3812f09be138c06c81058a46003417d805320e2037c0a640d98b2e014c08282da81af01cc0d281c680e7165c01780730cf219cc148826501ae0dd4985824f01b101ce2cb802f059a0a3c197800d05f601cc333810f0bb60474a5092cf0dcd043e0398667001a0bec08785d508da4b3c5cf812712ea046e30c82be821f165c00682fb052209940298d6103f608440879225022b014c08882790d0a0fea088c0530f7d043e1e081058b2e00bc06cd2170b2e3cac86c82f92489035e02983c1244e434490784f1046d01ce2cb802f001a0b341488265073e19b444680730016004c6b081a304221b5420a81050b06035c26e84e3021e03641ba83ab2616093c092410f80a60ecc0de847902cd035e2cb829100a6035a082c597001a223402984e101af149c08280d9050223641e6801d050901ce006888d0b2e00bc17d82cd051e0cbc5a2829104ca014c1cf85d5036a4b3c03984e109be149c4ba854501522c9c9f086eb08ae1244a4b80d705020dd446c930b079a093c00c8be681af165c006888d00a60412054c00d294202a437584b3151d01ce1cf8007001a223417d807313d23694a3a84d301fa01ac583847480e700342cb802f0baa0b34147832f036a4b3c1cf8007111a0bec1488b4504ca014c0348d1b01ae1bac9f0864d098601ccb1485cd27b20364082c3c105b503662cb802f06ea4c2c127812508ba414206bc597005e01a42ea8583073e003444682fb00a6115c039864d0b5e1244a4b80d706ea0eac9859153024a057c12840d780a6035a039c597005e01a42ea8583073e001c006888d05f6014cb1485cd0d2a04bc363852700e6035e1d982db01ae0d7a039c05305020eac46c80730cae0f32034c6430a8a2c62017c00d0e0e046c017404380c22dec06c400d80d20034425960f0a86010c00f8104805b00f4272400d808600640878069001a010c01694e11df101a608780690209043e00f8042820b56cc0214069801a014c2cb806900ba1c342ed85d5001e04144838307013615d426e41058e1a22043c48b188137241c08783fe80d3010c2918597001a07643398151294e07ec103879b03de0c3c0068043005a4732021c04300d25384006404380d20144034800d008601741be8069001a010c02e874700a6026c08294b52a0620946b0830a820b076433982828137014c034800d0136076c3ce409b801a01a4021805d020a026a087c1d90ce604a4483409b8c9a014c034800d0086076402e825d0e0e19cc3bf8c8d0366000400581ef2a0a529c0fc81fb06b236c410c8337030e39cc2708583013605f40a184b702d60f640f4888b1112216c46992fb12da043c12f811102460bb490f920f027e3f1204dc00d0c9a01a40c384e10b06529c0fd80530efe519c2618ce1013605ac0f4888b10b6044409182ed244904460299148821f014c14c81232296453c6829150820b0a2c151405d83b219cc0d782d70cba0b3420a805d0a161bfa070c617091d030e04f80a1006a58ba02ec4150a2a1a92021c59700d10036029804300ba0df400687150006004c33c857713d2099427180c323420d2c21c849e8187014c021805d001a163438a80130cf227a4271857704ca030c070843925290386029804300ba0df494940c380a64a2a019d2df03d10036029804323ca014c02195af0086014c912805d073e004c33c830322920034a04927b0066095202ec05d0086014c912859701c10176021805323ca010c02980e1073e030ca4b8281249e3f7c19c92970e22163c02e927a81c3010c03440c38086030c070805323ca0dcc443827b040607b43888053073e493c8a4831b105649ec3478fde81c3010c02992908187010c02980c323ce4a6419c80032349030e021877f0186014c32c90708187014c46f40778522100a019c0330cf2014403b40438086226a035c14309c2117c07f4043ab6a01ac0218715053a004c33c855913d215dca328277040e580c5c48060808701ac1cf80430026502408780c32b6a01ac6ec8265023a072c1be839f0cf2010c0099409021e01440708303089a45a48b5819b22b90386ada806b1bb2099408e81cb06fa19e400981bb247e05cc0cd9244818707bc023c449092d010e0358dc106fa010c38880e10222004c33c8775008e10fc4f480c30a02077c082946501f603fc1b184d30f91041603587112b6a038433c801313d21404021811109f616a4322837d03be1dd4061839f2812011c019810f05220ac440787c90b06134c0a1816b08ca347c8a940e18a8e56d2035c06b1979010e021801f2379010e08a867900260df41cf80e10086061438a858d0ab215dc4f4826504ee138c140884704264c7c10081972812041403096028427440c8848439221508068ad9167087245920c2d243021e045433c8013073e0c0c08bc01d212a50248af40e1822a19e4009810f073e045c0708fcd060600741c040e19b8203846e0867900260e7c18193e70e3d045e08a867900261c542bb89e904ca138c08b8ff31b82007484841178b1a0df41008fff08723ff208ac06b24d5043e08a801d0cf2004c1cf9207207a) (ReplayFast.packedGroup 6 0xe4a6880ad00da193459387e3013d01b6006805309223332034c0a90a8a013c33080fb0092198c26f85970cf20034b0c880b0a72020c03580e5070600bc0298069164e044c6668491287202943158291023501a60548545009e198407d81fb0cc614e4041839f00d6001c00680e500920a24a3c80690082054c07480f502720b8406b4069801a0f3c1dc806c809f0034072806b011e01a4144804f010101a6039806b001a039464380a90a72020c1c1839f000e044c0598069008102ce0548545010601aca1c823d021901ce006961901ca073c0398648811f165c017806b001a039464381cb0106014c0478be50a460892047c597010601ac02980b3017211c414c9439011d02ce04181268153020c035800d01ca0e0cb0c80490b2e138426d86670cc611b427180a903f6070408180ff11825194a3a8509037207bc059818903fa041406540b3801a19143128d188153199c00693ad0151020e00693ad0092084404184e10cce02a606f84c701f5020e1cf9497001a0844659937f01ca0124035802f0a8a25d407b80fb0cc2199c26f80db0152020c593828901d1020e2cb800d042201ac65989750a8a4dfc07d86610092199c26f80a909c614e407c852705220e7ca04949700c6014c06181e708ae141403981b903de020c059814d05320dfa059c597001a32cc148806b073e5024a4b806300a60064140835111a6022405a8be904fd020e5f282db050223641e6404981060124035800d073e001c05980bf00d2010410882d91182186c5cf950f0cce137205fc0b30106012403580bf01d6013c0358049010602cc05f80d901d700340e481c501ca0a241cf8007008203ac0ae88750b9a198430c8e7481d703a407880f309ae543c54686450185036605f806b009216e407d8661011d02fe2cb800d01ca0a24059839f00d6001c0418049005e2bf40fd8211008204cc095812f009e02fc19d810309c607bc1488697190e032c1a880b30092160c06c85230765036606c85a307f9036602985230215032e0298be50436485a059c597005e2bf4024808300d65344056839f292e00340729619053603f4a898195013f07dc144815b0675020e2cb802f15fa01ac006839f0c2a1364041800729a258a405685ef01ca07dc19d8289021d020e1cf806b000e012426983910c2a003407296191016020c05f85cd008219342f78cb3042239d4b1780f901ee198404f80eb08ae02cc12183b28167165c01780490b0601ac140832b0756216c46988271142454c092839706da02ca05fc04900d60e7c034812b051203c2041c00d01ca0e7c035800700924dfc0e38c87008203dc0bc80688093003406c84d9111a134c1c8802f1be617042d585b500c62bf40358053073e100405296190a724eb400387d1101606241dc80cb083602fc24d85230b2e02b4017800d0d82014c14c83510522071c0d281a10222048c0418049203a11f481a4083949e29444fd8a4914a6158c3a785df031a18441a386288093064c0418b65165a2d645aa88130c1e0124309412380a61cd4949411180a641c45a98c8f01062912052c0530802165c056800d00c601ac5f293ad0fa202fc291829906ae3c8c7e280a5148903662cb85c10b6a003403180d90cc619e426e84e32c32062408182910222046e22483508223165c0298be5087a485a036c06d0976062a06cc5b5001a1aec06c80fa821b003435d80fb801a096469440d980d603ec96780d881f70034104820f036a321c0db93eb086a01ca06cc5c10b6a003403181f080d7003406c806b00c61aec0e38259034e223407d85b50b8213640c4810281f7003406c86bb04b201ac0e38061033e003c03980130016000429e9405085211542fc833b05c2003403581c903f6036403180d7884602e2035c00d0b2e036435d825900c6003c009800b0002014c14880fb173e07ec06b94050852115417a80f9058e02e40358299070a489206bc5970016003406c80630b82004c00786bb04b203ec05685ab02c600bc57e8b9f03f601cc072833b03de035a07dc9750236202a06cc00b0002003406c937f196608440f288c11cea199c34a879881b3165c005801300a602e403582db0672237a035c0b90b2e0fd400e801906723ab2034c39f000e5024415800d275a01cc03481ef03f20de41c180d90cf23734a5080fb0c8a194c405811301ae07ec06f89e9015201aa07dc053075a114456d864b05ea10144f040df801a0724333834d08c62e7a06cc39f00d207bca0480d703f607140d0808f873e50242cb882b011e007400c81271d59023e029808f05b5035e195882703d202e605c811080d30e7c0039409005e00349d680731bb206c40dc850f0cc2198c12c806901ae202c9f08b9f02522c9c34b811309be04bc07d40d7801a01cc0dc866104b2198c28781b11bb20e7ca048007005e014c034880b173e04a437286970226124407d8b27025e137a039c00d00a601cc65980d705f6043c333961929c207240ce9339038e03040d188c1024650e4094811301fe135406c94a104c2559206cc00d00e6071c0d18cb301ae58640e49339033a03040919439073e4f9ca7082fb01b2049c047c0530222037c83b808f021904a600680530815048e0ac862a821f165c0178265001a01cc65980d705f6043c00989e909c617540e481fb0246014c1058597005e)))) (q (q (ReplayFast.packedGroup 6 0x46fc8d0806703fa42d2033c28111a60dd448080031dfa0e7406380b907a21cfca2f85832316149c6e08190803f030c3a580b30496032c06380ad06ea240406a8067003e1e8206ac0dd002a052a068c03f09c9032e059803f09ca030c06580d109e63b3424190ec8197032c06a84f321e10356059803f0196139427580d189e64372065c0b3007e13bc27684e524a1030e0018319234502fe06a83d08173000c0c140b38052452202dc02900061af407193c50e264454773914d0c3a4e8c1a0914f00c2451c14088d300b61184855405b89de1cfc21c84b5226d00a6003805b0cee000c014919f23c227c491082ed06060cac24b8351001e002c42e81ef052243ac05f8fda8053016c33b8029002602cc05c40299282493c059805b0cee00a47918f0f1d320bb4181832b092e0d4400795cf10ba07bc14880bf8282592c060402980b602cc1ce802923920cac140801510ba22844699333206a094c01e91eb269e517485f873f23c500a602d8677016600a400780152b860c0c8244029865643bc02d884909da0d241dd84830052167c06881411fca51747ee40b380b6000c4f891a280b702fc061805b000e4a1c00191bf1ea20a0446984f3055643c4a70873f2519016e061824b017e000c195828110924ccc06584eb1d02016c77e8f550c3a1c4c04c84610165016e20e8527080e160c140933309d63a0400a84a9085a016c0f08b93205d016e0a5803d172610a4333805a8197001c1d08003233e13cc15590eb29c205da061c007017e030c06591e11e1e13ac25483bb085a160c2cf801523d62e4c81a40cb818602fc00380cb24423c8c20380150b06167c25490490b6e48aa065c007250a0cac45082ed04a2099c134882703da0d441a283d70442000c065847d1df9032e161892509d6087c20385890b260a04469832b10ba00545d383e507c22194463818f023d030e00380bf073a000c8f491bf250e3d4491382ed0502005421188d3212e07ec01e94a7269e4a3439f90f0817f02b492740b9805a1efc18195b88167052c00a89411ca63a6476682651cbd02b601687a0813709dc0a34099863e3c1405980ad01323d1c791809b0026573c79a84ed078a002c11f409b80423d44140933301ba13cc773875d1d99026604d80b3015a02647b08f250172004c1c48f5f08760a44164814709de09f476740b99e4a3cdc24c80171ebe39dc7674099816602e404c82ad01ba3bca04cc0b30a5a026405980b9013602fc06180dd1a82350c0d48ee481870e64009838928123bc47778dfd087502fe29680bf002619e420b40bf8a5a0b24adf80dd13e213cc85440b98166026c7988d4b1a9e0c24771803b09ca3c843a681a8816b0e6424381d281370c7c78280b3015a01f405a8f231e623ca432785db03b653842ea94971e420a44007809b1d9102d614e80b51e1e3d1c7a5864f0bb61754a5394971e6a573c1038e9905264f147aa40b5816a0c643b28f72816b02d418c8f74816b02d49c180dd0556538477540b580fa3d6432785db03b60764a7094971e6e4cdc148809b1d9d02ce003831f015a3c047938f491eae02cc18c8f648167001c3b28f6913e2001c22d8f6b0756037415584f31dd23b442d0821d1ede3ce49d181cd0c5a2e62056c0b3015a001c7b6803d073a3d4c9a784431db502b605980ad000602e405a8f050ce614b401e839d00fa076c03194e1292e4d3c148809b1d923b5c9be89551db9026e0ec852d074213b4acf88fd11ae25443ac8777120e0c1c04d83d90fc215f42ba80a714ca2e8455284a3045e37da05cc0071e020c6479340b59dfa0c6479140b38006001c05a80ad007a0e740168efb1e6a3ce4790806329c219cc9a78f3f26fa0a4405982051e8902d60168f42815b02b405a8528803f001c05680b5007a007c0018efd01723c0200fcf53003e3c2205cc2812666234c46c8c4b07b614b421683cd08ae549205ac007007a570c00784e5016a3c9c7688f491e7208744f88f6a816b003c7a680b51e623d0c16989f11f0102d614080b3002e126476489f11db102ce9998f2113e2019a056d5c30026001c0078ed31e963dd47b280171e7502a6a968cab10fa0fda02ec05d29c102960ec81c507a6463c25b409f8016577427c408f873a55e2041c1d91955020618e813a800b525c10380050391010e107804280e70e0c0fc850e80db0a240a9932280d719dc168406985c220ba029c6790a320b42008c01104520fbc33c83f900a254ba008c011073250242094051802212540f389ab02aa04c4078404f935608ac6f640498cf2073c612824d00c21ca40d5854f0d39011613e851a807319e4017c013090d003617782f32221001e001816900a2165c00680070ce6076417d937f005e1db40e294e103f60a4408a402f8032001c00681d926fe2252003c597001a014c00382fb0cf200bc01c804517ca012416f826b0032168c7924045801a001c017803900a60b0c978804900323c5c23e801d04f6018c022827f1d1d012601c800d000e0bec33c8cbc807300340038053007201248ef82731e1d012600380390092165c029847d244901260298230807300bc006800705f619e438881670b460f14a7183a4805f00bc029839f292e1e72017c39f292e148a003c04900d6165c017800d073e0394b0c8007010602a42a2880b009e198c33c84df00d2) (q (ReplayFast.packedGroup 6 0x17548fc4037800e00bc01b920100fa011400f407d800e00bc00191730156475201bc0070cf600bc001917323aa00dc8ff80450152007a022c007005e19fa01bc0070586247c0178f13000645cc8ea82dd005100be01b801f005e34ba01bc007005e01148e989411e1a00dc33d8015206600f415b83ec808b00bc001916f0736011481993a7081e0a0488f83e30076160c9a7817b169604f4399404582ae00be33c8037005e011202dc0132c86225c9e0878e808b0114171801e805f00dc0098045003e01f40178019015900be0178399002601f4022801f0032025a022c05b0026000c0598045205d02ceae186e3235a103c887405b984a02040eb80b3239a016c15585e504b502ce33d80b90153309411480b310fa075c1f780a903a2590c030828b1bb21cac28e83b506b6153c07e40b989ca004c05c8f1b017e47cc0618487224d030e01d8794817f570c3ca40b9815602e49ff8457184a072c11483d900260f0c70e82c105860c0478e8e23123e1a243bd80bf01860eec06591f52b86410a065c601072a161425386988187004c27184c91bda119c1c691f4817f0dd44808457074e517c27190cd1bda08d4216839523e902e629380bf01720b0c1d381c9123e06b414340bf8a4e08a41f783f11e36153c0f3801307320e9c2718ded088247cc00a840f212e502489340b98a4e30940eb81cb04520fbc1f883d900260b041d38f1d09c613bc2a78ded219a079c2fc80f120860a2410340ab89ca004c05c402784520fbc0558027039102e611483ef07e20ad420980a92a5e154c081803b2872189402840b38092014a056ceab2b863c4204bceab28123b82042d49710564062040cc2503ae07540098ae3067e150c353403f84520fbc1f882350a9a013a01bc03f006e475a03dc01d003d00de1c7801307325024ae1912323de56dc01b405b855609dc12d403f807e016c001916e80b700fc2ca8370808b000caba403f8bb6476201cc375120200f423f95c107b20b7c2168ad92a8100de207801e8067048444983548053006400fc03f000e00dc01480031f5e00e47e980331fca004c33c8fdb003e1c647ec4039806e00a40018faf007213cc7c84039800e00a400180371f5e3a647ed84ed09060c647ee4037800e007c0228039006e016c93b922108623d2424583192505016e01b8045003e016c03d8081243d01ee02d8039086200fc03d84a9010901ee01b803f13e201ec01b803f007210c402d8097185243d420692e92155025e01f8039086200dc13e848b095258c4946407b806e00fc01c843100b6479403d88e911c24bc40428ccb13e243c494681d9266d0216ae780211ea1016e01f805b018e00dc4f88319000e00e4218823880b700e42768037008a007c7a3921f09060c6493c4037800e00e4022801f000646b48cf8037095646fc010800f08f642d201cc003234600fc02d80391e6a13cc003924d21ba0a0499980d5226e27c41de40398c3a0a7433c8013071200e40ec830b082a37341208317054a538201cc039029600cc1fd8007010a0e240b6842d108637b42ba840509e6147a042c00700721f7c0a54039800e4a1400383890732004ca048033003e450c01c914d07a213cc8554033a3ca4e8c9e28061023a07bc1b988870065016e0038045003e49dc90f924b0c3a0e6433c838924fe49f402d85d927464f14a9090e900c213bc08e8dcd035e099421c927880b7016c003801f071249f4009839924ee50248a183d1010313cc874405b803e1ec2022c24b007f00a400f927b1fbe00fc33c87b7249e21542458f4c807f001c912928500523f7c00f927b23ca00fc0228854807f001c9129285003e49ec8f2803f249e01161cc8013090a4524a0487a0807f001c94284a925260f1400392850052138c27682d121dd00c6332866b007e0a940184029800e01140148dc10fb500a600380450fb6001c022924d2b5e00a405793a708d210d402f90eb02ee4a1a022d5af0052007c0228f4724f207fc6e080af249611a49d3848300be10d43e64045ab5e002c02d808121de09f423080450cc61922040c05b21de56bc8f28009244a11f48a4405b80b63d34005802100524a2c94984ef09061e846e0924e80b73d34912802900b60b0c978928b0e7e493a02dc00b23ca4b742429148807f0a74324827700fd00a600181e32345007e8f28029003e56bc4f89224805302b400191a3007e102402d801f00520dd44228901011e493c276834927260e9c1e295a5094a156c30085d70672021201fc029007e3b9c855800f2b861e0201fc03f073a4d3c877405b800e4a1200fc007250a00a400f802d0e4a034400fc05b003e00a4204839d0f4200f40319497269e47940408c29078a10f41d383bb085a175c1ec84a50ab618042c18b93084a11cc9d380c50dfe12dc5f281990302132c04b81c905222eac72e80859cc2588a040c39d0f4200f49a79497005244dc92890dd017e05c2033c01504e1016e014839d0006445401f81610052000c88a803f003e00dc8df80c700b6470c2e293f1085a12a41b4918b05c209bc040405b800646fc00f9171072600da00fc00300b602cc00f80670ce60c648d480850e1e0404150895d205e0abc08c8c0680cf007c05995af0c3a4a6c03384f321e5019e30e928f1ea600fc03384e524a5019e2778482803f02cc00180c3003e) (ReplayFast.packedGroup 6 0xbc9178373110e07a40f78b0f246613ac2418f2480db00bc03181fb048e00941b9888703d207bc587806d1e4a48bc165923280db0b0c978806d08de3f2a036c007003e2f94681814480c7091c012806300ae0b0c5f292f1087a0dec271806b029e3f3a031c24700c6001c05781c5039237ac03081f5102207cc03d406991c6007a031cd97039e37ac03f4025804a00240318007005e11f48aa4063800e48e202bc007001e07140e481f303aa0a8c1448056804b001c123800f004a07140ea81c905460a2402e801f03e6015e25680ef01d219dc06d4025805e001c0fd824706e6221c007805d003e009402b846f24724a840f6943922a9015e003802f03f60dcc4438fc71d3a07b400a805680bb001c6c34057800e3fa474e8f871f4e120c10384e300d900961c580728037003400d84f3242e00bc02b8f3d004a0a0423882e105da006400f83e30b0644f46a380c880af001c2799213000e3ce40038075005e001c007847105da44ec37180288037001c93290e1001a3cf40148f3d019200bc1cd8057004a280c89e882b274e00ec0bd80cf00362d2c3998457038204f40558583085e49b202bd217000e499418c92690c3a49bc4f8926d06ea240415590e1005e523c277801f087222a423b4025800e0174034861d004a495c92f8375120213cc86f89f124ba015ca47801e804b01a430e926f00d2018c00f805d059e2544497802524d227c4936802f13e2116423b846b042a0b8493886bd0fb1018e03480190786187412580990111009602e8069010a3cfc0128063003e022600e814a810b001c00a80190296007c01e80dd07d901a690b806924b602240429270811319dc1118148810b0ce40174069a42e017492d8149005e1dcc23e926d24de49a4017894108b207ec23b8493227a01a4938406788fa00ba02ec1d90632019c0428cab00b902160528089010a51743c34089814a0c6401781d90baa07740e28001011202ac82d945d013d02ae103817b0f360cd41948134811300bc0ec81c7052207140fd838505da0224a2e9152814b001c017831903b2020c03392131e42484490d921928ba071490e894103f6006400a8675003e411c15b912c80cf0c640ec937f1956019c3b1802f0c9e51b40ec937f010a027e0ba9068810b00bc0ba825680cf091c00381d926fe019c3c14075802a4172033c1d926fe1d5403a801f0d5a01d400f81d926fe0b2427780671e8101d6360831929c21a4401282910806497202bc0070a42187414e833324be497492c90df09de11643bc82cf074e0854686892f12a21d4c3a88738809b05ec00384cb026a04b42f788b3032900869e08056801b000c8c9800d00ea000c8e184d10d7a01340108001001e05bc85c4021805e0dd49858373110e000c268804d0042021404f836c810b000ca1c9116804313440268003010a029427184ed09d646fc01091112162002403540a5800602940109182814b000c8df82c3124a087c1dd83a70c020dec254855b094a175c7039622810b000c0268085013f19dc8df84eb011f0b4c05640858006460c0038003238601342ec8021237e42cc2548003009a0eec2c191c30d7a10b41b5808f074e0a0446980850ab62e9a047c4331f65021602680030776160c8e1842d172640bc00a85930b120e9c16980031c0e0b0c492821f123a1d2414088d3010a0fac5d34085843e246434c942f0ef2089a03ac00d009a000c03a808505024ccc24e8c99222d021600190b909da110c1e2801f1bce55ca03ac00d009a000c0638075001213d425483c5237e138c0354075801a0214026800300ea46fc33b802f001e000c1b98375110e4c2c88b836d230501d60018074810b013400191c3010a003ca848021060a01d48df4085809a000c8e18085060a37e48df808f003e379cab984a8811f101c00e84cc810b000c03a91bf10d21274ab983fd0b3a445a03ac4e9222d01360268075010a001c00191ad08de027c7d84085800e085a03ac00700e9013600380032386013403acc65003d013600380031e021af40018015205e345421684c0801b00340264033800e006400f83e904920adc05885ca801b00cc268800300ea003c1409333001a3a040fe95c30cdd003601984d100ea003ca1c802f06e6221c00184eb237e2c3c0f7800f004200340f5407580ea02aa03bc3dd003d01d62768003217100ce001803309ce0136003804c8067001c019804d800646d2019c0c7000605b41b982810862215c9b19333009a445c017859b05e6402c019404d82da031c00184f4806f001c7b3402f85ee01d403b9439010a029401b802f016601341b9828106560a7c42b93330c7a228427180b7002a3c6c7858ee1011e094c78f40b780d6425a026c0a5006e00bc14f84ed009902ce0598077006e00bc01084f31c3e0a7a03ac085014a00bc390846f00e9021603b87d1073620ac05280370e42103c3de80848167000c77b800309f2029605280772b8647c2052c03700ee577437180a5081e3e7a052c46f005d01de03b800322e901de00790c700ee003c041920b0166007c05283d9006e0d2401740b3806e00bc00c80171d8d02b614f801e81570a7c04bc411003d01de007807680fb13b41a4829f07b6007a03bc02f006e0a048638349016e4ebc00f404580ee538201bc00723f500be003802f000645cc8ea8013006e))) (q (ReplayFast.packedGroup 6 0x2184062952b020e139404983f10a2612241518195051205744d59322801f00141e1803105220d44017801307320014a0485db05220bb400c80071de23ba4779843b1dd5001615580050bb602a400786cf000a176c15a800f184a072c148862700aa00547b8400f801e001461281d5039608a41ec85db00264f4c33c8081052202a415a82a3212e005c00d828910ea03a499180f701e60ec49ff8139046a010200dc403201a0b0480940178bb602a484b8403073220ac0248022801f001461281cb04520f642ed800f209e005c84b82c110d5005e2ed80a8801f00142ed8c25039608a41ec80a9056a0054006cf291e5e0b04798400988963732002c89b003d0006006801b0002003c00f8009003a007c00b8019000e001475a4017800e2bec1ee80831d6a3a9400b8ebe801f001c006801b000208b400780090941008e0a5900700ce400a007c0090552524a002c3491d490006006801b001e0024011802507ce0004002803908de0d2487d40058002008c01283e7000a002401c848b069202747c94001800e08cc00094e1000a00247f5802b000e11bc950402b800e00f420f83ec804b001c7b3800500120a7c01c84ed1d9e11bc7464023800e0004a7080231eca00241548ed280470004a7080050012008c012800129c2008c004846f00721f9401d402585523e5a011c0070002538495c400f801e017400f400f80360034004800129c2003c00f802307b60d246d94023803e008c2768516804710f416483dd1ee9003e00081c7039608cc159801f29c2003c33b828b0e060064167892f1ee20f6c344953b0879003e003800129c20064007843d08220f6c7b2400f800e002408440018002003c14593a70545003e0008233001e0a9413b83be801f001c011800104ca0a44002823300120a3c1938331004a00ac076800f000e03b40be80330906490486b913305a64c7c00f8849276500ce0038483246d00ae2228000804b001c09b83c11f92120c74a4023800e000411994a7040e0a2c13b8009000a09940ed8c630662148401294a703f607643398291056a05f420a887f0056008c1e0800701da00ec8984023800e00cc076802300764352011c141159a008c4f6402b800e529c0fd802b00663f1c00c829680670834017402b9f563e840228f8e804b099414883c1000e03b4007cf2f011e3c9a000c00103b2016432e400b83f60092000c009000a00cc00582ab000219dc148803502d6003c8ac8009000a00cc00582ab000219dc148803502d6003c856800700fa4552007c00f00ce4362007c02f000e003c161847d00964bc47e4873f1f8d003e003800f247e01f491c400f805e050402b82ed06ee227a000c02b039600cc15a82ab00160a440028009001e06e401a80f90002011c01b804b805e001c0258ee908fa3c9a025c02f00fa3bac23e8f28808f001c0178047007603b427684eb08fa42ba023c00705864bc400c801f07da0f5403583d91f8e017c2f18f94807710f414f8076806f00bc764847d1d85003e0e580050012069c00795c300d60a0400f801906ce00dc1698f5e805700bc0038233056a1e440048521274e00cc155800b000a4dfc0d981c50cc2198c0fd800f0dfa108c1b982e1110e07a40848449087a0f14a4483d9009617ec1788acd00563dc2019c02f000e0ac415a82ab001600141198009007605ec34a8245006a198433b93a7038a0a8c09e81fb0b062fac21182e102fa1c9c084804d077600cc7b34035836606e40e0800103c9002e0f78291000a00240058337006a0aac15a8047001e018c0178071003e006401b809905da01b2038c02f03de0dcc44381e903f600240e281cb033e570c035400f800e04dc14088d3001e007c14f8fea80d7033423784af0f9a0a7a031c497005d011e33b873d0e0a011c017405f800e04dc750881f1fe900d60058329014500c600c8098801700149d381f8800b02bc00284690c91001600595dd003e525c01886690baa02bc01a8941046600240ce81b500be018c14881c100d6018400281ab04b202ec0508c9302ca2dca035c26500160cc403c842d00320f7c1e08f2880c708cc004819d001602bc01a81c9040e0cc4038808b0181017e0ce800b00be00d42a181c9040e0cc4038808b0269017e057800b033a06d49d380351282070419f805f260e22e405d8061066201e4403813a80bf02bc0059497033a06d401a805f066201c4046813480bf525c334800b2bba250403080050356096405d80e1282901660f7802f0572529a02bd2ed005d00960f7830f005d003e00381371fe20ea2004c4f3048e0094004800f161e01ac0f784e30a22025c01780571a4e07ec293945703d1003e004802500c6003c161837500ce4bc44808059003e2e7402f943922c1017e15d801504e21b8c8b0405985a6345a004c02500c6002402c82c306ea019c978890100be007c036c2d30e6d017e5ce916080b300bc3d68025048e2c3c146805f05ca07bc23482b100da007c21b831103920164a0c81fb2646149c0f484e328ad01b602f84690cee0024031802f001e0c0c3664063848e009400780632b86250403681fb00ae2f9421e837b09c601ac3f480b680db00bc1b9888703d207bc5879245083a1a2c1bd852729da007a031c02f048e009403181fb00da00240398075069e2c3a03ac375120244d4805924480e7) (q (ReplayFast.packedGroup 5 0x121c005800100261b8c002829480170004002801f000600a40bf80070002001400484d1002619e400180b4800f001c0018001000a46d2004c001000a000c00995c3143d0016002811d001237641458061001a004c9e0800b03a10016017800506290036004801315421464587828d00a601bc0784009805e003433c80091b2e00140e481fb040e0cac1448dd9104e09d2006c00d001e00242798068801b003c33c80091b2e176c3cb84f3000a071c114801103960f64006801520a1003e01784e50cf200246cb8005001e007c0e381c9045202041f883ef009207ec24980670656209c0f481ef1bb20a24030820706c2005c0208235009e4ffc32081df04da1f248b14017805e19e40048d97000a003c00f81c903f60cac41381e903de37641448651040e08a41f783f10102004ca1c801700a226ac0f393ff072208ea00bc02f002650e400486791b2e003c00f8005039207ec195882703d207bc6ec82890ca208a402483f10102190400c8b1b002d006601780132872002433c8d97001e007c00281c903f60cac41381e903de376414486510092020430a80178272039c56d8dec8023012433c84e5000a00fc01380410a9a0042007c39900ce003c6e0882b0d99003e004832b104e003c03380130732045c00e806700260e6400c8017003600b4753401b800e0a0446c84e5000a01048a9946908b610b442183d9289a149c77480a702063bcc048876a802f502444d400f805e19e46cb8005039207ec02181e9051202f2004c00500120a74007800b0392004c002809b001e1bc4030400f800a004c0a3829d023a070c236806506a6098a004c005001213940078019003e071c0e481d701221cca007c007000a00240098399281200b42728679001e072404a93ff0a4e005c00d8ef11dd205c4761401b860600ba00bc007002619e41f98f24801f001c009839900125024016867903760a0497d9333001e3c9479381bf1dc5003e003802f003e0a04999884706063bc47748ec322a6100ca4780d328be021c19e855f057900262ed8009002a3dc4004801d003e08a41ec8005038e075c005801508a63de40e381cb05823dea004ceb90032007c11483d9000a004c33c8009087e071c00581cb212e176c22980ff0a4e003c0b8900e801f001c17e82c12115002600283991b82002441581c7039218ac005c87d28ca5592004c00503ae070c00986790016337a002c2b5000a176c00780a9003e00c401782b1002600141cc800f0bb6016ca048291002e00240ea806100420d946ec84c503de0dfa004c2910011005e00785db015200a2007c00f003e08a400285db184a07049d38399292e) (ReplayFast.packedGroup 0 0x1000a000c78280070002001400484d1002619e40018015205e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39971 : (runProg 6 (evenMask 217) (s39971,get4 s39971 0) p39971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h73 h75 h82 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s39971 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3251,Z7035,(R u65 Z20 65)⟩,⟨Z1161,Z4777,(R Z7671 u85 85),Z1161⟩,⟨(R Z1867 u68 68),Z5526,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u48 Z2402 48),Z6414,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z308,Z3514,Z7151,Z308⟩,⟨Z1343,Z4927,Z7775,Z1343⟩,⟨Z2017,Z5697,Z2017,Z2017⟩,⟨Z2647,(R (R Z6684 u54 54) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3703,(R (R Z7273 u54 54) u118 118),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1505,Z5147,Z1505,Z1505⟩,⟨Z2167,Z5835,Z2167,Z2167⟩,⟨(R Z2892 u118 118),(R Z6811 u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z764,Z3880,Z7580,Z764⟩,⟨(R u96 Z1647 96),Z5312,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2292,Z6092,Z2292,Z2292⟩,⟨Z3077,(R Z6881 u68 68),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),(R u112 (R u96 Z3310 96) 112),Z7078,(R u3 Z146 3)⟩,⟨(R u32 Z1203 32),Z4808,Z7698,(R u32 Z1203 32)⟩,⟨Z1912,Z5574,Z1912,Z1912⟩,⟨(R u112 Z2434 112),(R (R (R Z6476 u54 54) u85 85) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3561,Z7171,(R Z352 u67 67)⟩,⟨Z1390,Z5028,(R (R Z7798 u54 54) u118 118),Z1390⟩,⟨(R u48 Z2038 48),Z5723,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2676 u115 115),(R Z6728 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3762,(R Z7425 u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5189,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2186,Z5869,Z2186,Z2186⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6829 u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u82 Z922 82),Z4148,Z7599,(R u82 Z922 82)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨Z2315,Z6156,Z2315,Z2315⟩,⟨Z3115,Z6935,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3397,(R Z7115 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1242 96),Z4846,Z7720,(R u96 Z1242 96)⟩,⟨Z1955,Z5613,Z1955,Z1955⟩,⟨(R u112 Z2472 112),(R (R Z6550 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z403,Z3616,(R Z7230 u85 85),Z403⟩,⟨(R u32 Z1424 32),Z5068,(R (R Z7826 u54 54) u118 118),(R u32 Z1424 32)⟩,⟨(R u112 Z2074 112),Z5746,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2787,(R Z6747 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z676,Z3828,Z7452,Z676⟩,⟨(R u32 Z1575 32),Z5244,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2226,(R Z5969 u68 68),Z2226,Z2226⟩,⟨Z2994,(R Z6845 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z967,Z4528,(R (R Z7625 u54 54) u118 118),Z967⟩,⟨Z1763,Z5434,Z1763,Z1763⟩,⟨Z2339,Z6204,Z2339,Z2339⟩,⟨Z3150,(R Z6980 u85 85),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z285,Z3452,(R (R Z7132 u54 54) u118 118),Z285⟩,⟨(R (R Z1305 u73 73) u81 81),Z4875,Z7747,(R (R Z1305 u73 73) u81 81)⟩,⟨Z1993,Z5650,Z1993,Z1993⟩,⟨(R u113 Z2507 113),Z6599,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z501,Z3661,(R (R Z7252 u54 54) u118 118),Z501⟩,⟨Z1466,Z5114,Z1466,Z1466⟩,⟨(R Z2135 u73 73),Z5782,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2829,(R (R Z6781 u68 68) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z718,Z3862,(R (R Z7480 u54 54) u118 118),Z718⟩,⟨(R u96 Z1607 96),Z5265,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6012 u54 54) u68 68) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3031,(R Z6861 u68 68),Z3031,Z3031⟩⟩,⟨⟨(R u82 Z1030 82),Z4733,(R Z7653 u85 85),(R u82 Z1030 82)⟩,⟨Z1831,Z5464,Z1831,Z1831⟩,⟨(R u48 Z2361 48),Z6308,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3203,Z7006,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3259,Z7043,(R u65 Z66 65)⟩,⟨Z1181,Z4782,(R (R (R Z7679 u54 54) u85 85) u118 118),Z1181⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R u48 Z2406 48),(R (R Z6430 u54 54) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z328,Z3522,Z7155,Z328⟩,⟨(R u82 Z1350 82),Z4953,Z7781,(R u82 Z1350 82)⟩,⟨Z2021,Z5705,Z2021,Z2021⟩,⟨(R (R Z2652 u50 50) u51 51),Z6710,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z588 u11 11),Z3710,Z7287,(R Z588 u11 11)⟩,⟨(R Z1514 u85 85),Z5158,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2171,Z5848,Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R Z6816 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z774,Z3884,Z7587,Z774⟩,⟨(R u96 Z1651 96),Z5362,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2302,Z6112,Z2302,Z2302⟩,⟨Z3086,(R (R Z6896 u54 54) u118 118),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3331,Z7098,(R u3 Z150 3)⟩,⟨(R u32 Z1212 32),Z4812,Z7703,(R u32 Z1212 32)⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨(R u48 Z2456 48),Z6498,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z357,Z3568,Z7192,Z357⟩,⟨Z1399,Z5056,Z7802,Z1399⟩,⟨(R u48 Z2045 48),Z5731,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2680,(R Z6735 u68 68),Z2680,Z2680⟩⟩,⟨⟨Z652,Z3767,(R Z7432 u85 85),Z652⟩,⟨(R u96 Z1547 96),Z5208,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2192,Z5883,Z2192,Z2192⟩,⟨Z2975,(R Z6833 u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u82 Z926 82),Z4212,Z7603,(R u82 Z926 82)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5410,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2319,Z6165,Z2319,Z2319⟩,⟨Z3132,Z6942,Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z263,Z3420,Z7119,Z263⟩,⟨Z1250,Z4852,(R (R Z7726 u54 54) u118 118),Z1250⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨(R u112 Z2476 112),Z6569,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z471,Z3620,(R Z7234 u85 85),Z471⟩,⟨(R u32 Z1431 32),Z5072,(R (R Z7846 u54 54) u118 118),(R u32 Z1431 32)⟩,⟨Z2084,Z5750,Z2084,Z2084⟩,⟨Z2797,(R Z6753 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z692,Z3832,(R (R Z7456 u54 54) u118 118),Z692⟩,⟨(R u32 Z1579 32),Z5251,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u75 Z2230 75),(R (R Z5982 u68 68) u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2998,(R Z6849 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4564,(R Z7634 u85 85),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u3 Z1774 3),Z5438,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2343,Z6212,Z2343,Z2343⟩,⟨Z3154,Z6986,Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z289,Z3458,Z7136,Z289⟩,⟨Z1314,Z4887,(R (R Z7754 u54 54) u118 118),Z1314⟩,⟨Z1999,Z5671,Z1999,Z1999⟩,⟨(R u113 Z2516 113),(R (R Z6610 u54 54) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z506 u73 73),Z3668,Z7257,(R Z506 u73 73)⟩,⟨Z1481,Z5125,Z1481,Z1481⟩,⟨Z2142,Z5800,Z2142,Z2142⟩,⟨(R Z2836 u115 115),(R Z6786 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z723,Z3868,Z7487,Z723⟩,⟨(R u32 Z1629 32),Z5272,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2260 48),(R Z6024 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3038,(R Z6865 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4757,(R Z7657 u85 85),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1840,Z5470,Z1840,Z1840⟩,⟨(R u112 Z2375 112),Z6319,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3210 u118 118),Z7016,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3264,Z7050,(R u65 Z70 65)⟩,⟨Z1193,Z4789,Z7689,Z1193⟩,⟨(R (R Z1897 u5 5) u33 33),Z5547,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u48 Z2410 48),Z6438,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z340,Z3528,Z7159,Z340⟩,⟨Z1360,Z4989,(R (R Z7787 u54 54) u118 118),Z1360⟩,⟨Z2025,Z5711,Z2025,Z2025⟩,⟨Z2668,(R Z6718 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u75 Z595 75),Z3733,Z7412,(R u75 Z595 75)⟩,⟨(R Z1518 u85 85),Z5166,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2178,Z5858,Z2178,Z2178⟩,⟨(R u113 Z2936 113),(R (R Z6821 u68 68) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4080,Z7591,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5372,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2307,Z6134,Z2307,Z2307⟩,⟨Z3100,Z6908,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z160,Z3339,Z7106,Z160⟩,⟨(R u32 Z1219 32),Z4825,(R (R Z7707 u54 54) u118 118),(R u32 Z1219 32)⟩,⟨Z1931,Z5596,Z1931,Z1931⟩,⟨(R u48 Z2460 48),(R (R Z6516 u54 54) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z375,Z3578,Z7216,Z375⟩,⟨(R u75 Z1403 75),Z5060,(R (R Z7809 u54 54) u118 118),(R u75 Z1403 75)⟩,⟨(R u112 Z2058 112),Z5736,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2694 49),(R Z6739 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z660,Z3774,Z7437,Z660⟩,⟨(R u96 Z1557 96),Z5217,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2210,(R Z5954 u68 68),Z2210,Z2210⟩,⟨Z2985,(R Z6837 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4440,Z7610,(R u82 (R Z930 u81 81) 82)⟩,⟨Z1751,Z5416,Z1751,Z1751⟩,⟨Z2329,Z6184,Z2329,Z2329⟩,⟨Z3137,Z6964,Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3436,(R (R Z7123 u54 54) u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4857,Z7738,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z1974 u118 118),Z5628,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u112 Z2480 112),Z6578,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3637,Z7239,(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5089,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5760,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2815,(R Z6757 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z702,Z3852,Z7460,Z702⟩,⟨(R u96 Z1599 96),Z5257,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u75 Z2234 75),(R Z5990 u68 68),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3009,(R Z6853 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z1014,Z4652,(R Z7643 u85 85),Z1014⟩,⟨(R Z1812 u115 115),Z5442,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2347,Z6222,Z2347,Z2347⟩,⟨Z3158,Z6991,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z294,Z3464,(R (R Z7140 u54 54) u118 118),Z294⟩,⟨(R Z1333 u18 18),Z4903,(R (R Z7762 u54 54) u118 118),(R Z1333 u18 18)⟩,⟨Z2006,Z5682,Z2006,Z2006⟩,⟨(R u113 Z2551 113),(R (R Z6636 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z510 u73 73),Z3677,Z7262,(R Z510 u73 73)⟩,⟨Z1485,Z5139,Z1485,Z1485⟩,⟨Z2156,Z5814,Z2156,Z2156⟩,⟨(R Z2864 u54 54),(R Z6790 u68 68),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z740,Z3872,(R Z7569 u85 85),Z740⟩,⟨(R u32 Z1638 32),Z5287,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2274 112),Z6036,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3049 u115 115),(R (R (R Z6869 u54 54) u68 68) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z1116 u18 18),Z4767,(R (R (R Z7662 u54 54) u85 85) u118 118),(R Z1116 u18 18)⟩,⟨Z1846,Z5492,Z1846,Z1846⟩,⟨(R u112 Z2385 112),(R (R Z6330 u54 54) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3224,(R (R Z7022 u54 54) u118 118),Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R u48 (R u32 Z3284 32) 48),(R Z7070 u85 85),(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1198 u85 85),Z4802,Z7693,(R Z1198 u85 85)⟩,⟨Z1905,Z5563,Z1905,Z1905⟩,⟨(R u112 Z2430 112),(R Z6458 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3553,(R (R Z7166 u54 54) u118 118),(R Z347 u67 67)⟩,⟨(R Z1381 u11 11),Z5007,Z7793,(R Z1381 u11 11)⟩,⟨Z2029,Z5716,Z2029,Z2029⟩,⟨Z2672,(R Z6722 u68 68),Z2672,Z2672⟩⟩,⟨⟨Z622,Z3758,Z7419,Z622⟩,⟨(R u32 Z1522 32),Z5183,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2182,Z5865,Z2182,Z2182⟩,⟨Z2958,(R (R Z6825 u68 68) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4112,Z7595,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5388,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2311,Z6142,Z2311,Z2311⟩,⟨Z3105,(R (R Z6912 u54 54) u118 118),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3392,(R Z7111 u85 85),(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z4834,(R (R Z7713 u54 54) u118 118),(R u96 Z1235 96)⟩,⟨(R Z1948 u54 54),Z5605,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u48 Z2465 48),Z6541,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z382,Z3596,(R (R Z7222 u54 54) u118 118),Z382⟩,⟨(R u32 Z1414 32),Z5064,(R (R Z7818 u54 54) u118 118),(R u32 Z1414 32)⟩,⟨(R u112 Z2067 112),Z5742,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2718 113),(R (R (R Z6743 u54 54) u68 68) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z667 u73 73),Z3820,Z7445,(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),Z5236,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2219 75),(R Z5960 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2989,(R Z6841 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4464,Z7617,(R u82 (R Z934 u81 81) 82)⟩,⟨Z1759,Z5430,Z1759,Z1759⟩,⟨Z2334,Z6195,Z2334,Z2334⟩,⟨Z3143,(R Z6974 u85 85),Z3143,Z3143⟩⟩⟩,⟨⟨⟨Z281,Z3446,Z7128,Z281⟩,⟨Z1293,Z4861,Z7742,Z1293⟩,⟨Z1988,Z5641,Z1988,Z1988⟩,⟨(R u112 Z2484 112),Z6588,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z497,Z3649,(R (R Z7243 u54 54) u118 118),Z497⟩,⟨(R u96 Z1452 96),Z5100,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2121,Z5770,Z2121,Z2121⟩,⟨Z2822,(R Z6761 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z706,Z3858,(R (R Z7474 u54 54) u118 118),Z706⟩,⟨(R u96 Z1603 96),Z5261,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2243 48),(R Z5998 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6857 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u82 Z1019 82),Z4716,(R (R (R Z7647 u54 54) u85 85) u118 118),(R u82 Z1019 82)⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨(R u48 Z2351 48),Z6232,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3182 u54 54),Z7001,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z298,Z3501,Z7145,Z298⟩,⟨Z1339,Z4913,Z7770,Z1339⟩,⟨Z2013,Z5686,Z2013,Z2013⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z6676 u54 54) u118 118),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3688,Z7266,(R u75 Z557 75)⟩,⟨Z1498,Z5143,Z1498,Z1498⟩,⟨Z2162,Z5821,Z2162,Z2162⟩,⟨Z2876,(R Z6807 u68 68),Z2876,Z2876⟩⟩,⟨⟨(R Z749 u11 11),Z3876,(R Z7576 u85 85),(R Z749 u11 11)⟩,⟨(R u96 Z1643 96),Z5304,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2281 112),Z6063,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3054,(R (R (R Z6875 u54 54) u68 68) u118 118),Z3054,Z3054⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4772,(R Z7667 u85 85),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1856,Z5505,Z1856,Z1856⟩,⟨(R u112 Z2389 112),Z6348,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3235,(R (R Z7028 u54 54) u118 118),Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3252,Z7038,(R u65 Z23 65)⟩,⟨Z1164,Z4779,(R Z7672 u85 85),Z1164⟩,⟨(R Z1868 u68 68),Z5529,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u48 Z2403 48),Z6418,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z309,Z3517,Z7152,Z309⟩,⟨(R u82 Z1347 82),Z4930,Z7776,(R u82 Z1347 82)⟩,⟨Z2018,Z5702,Z2018,Z2018⟩,⟨Z2648,(R (R Z6685 u54 54) u118 118),Z2648,Z2648⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3704,Z7279,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1508,Z5148,Z1508,Z1508⟩,⟨Z2168,Z5836,Z2168,Z2168⟩,⟨(R u113 Z2921 113),(R Z6812 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z765,Z3881,(R (R Z7583 u54 54) u118 118),Z765⟩,⟨(R u96 Z1648 96),Z5314,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨Z3078,(R Z6882 u68 68),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3318,Z7079,(R u3 Z147 3)⟩,⟨(R u32 Z1206 32),Z4809,Z7699,(R u32 Z1206 32)⟩,⟨Z1918,Z5576,Z1918,Z1918⟩,⟨(R u112 Z2435 112),(R Z6487 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z353,Z3563,Z7172,Z353⟩,⟨(R u75 Z1394 75),Z5030,Z7799,(R u75 Z1394 75)⟩,⟨(R u48 Z2039 48),Z5727,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2677 u115 115),(R Z6730 u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3763,(R Z7428 u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5192,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2187,Z5870,Z2187,Z2187⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6830 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u82 Z923 82),Z4152,(R (R Z7600 u54 54) u118 118),(R u82 Z923 82)⟩,⟨Z1723,Z5399,Z1723,Z1723⟩,⟨Z2316,Z6158,Z2316,Z2316⟩,⟨Z3121,Z6936,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z247,Z3399,(R Z7116 u85 85),Z247⟩,⟨(R u96 Z1244 96),Z4848,(R (R Z7723 u54 54) u118 118),(R u96 Z1244 96)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R u112 Z2473 112),(R (R Z6552 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z404 u68 68),Z3617,(R Z7231 u85 85),(R Z404 u68 68)⟩,⟨(R u32 Z1425 32),Z5069,Z7831,(R u32 Z1425 32)⟩,⟨(R u112 Z2076 112),Z5747,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2789,(R Z6749 u68 68),Z2789,Z2789⟩⟩,⟨⟨Z677,Z3829,Z7453,Z677⟩,⟨(R u32 Z1576 32),Z5245,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2227,(R Z5971 u68 68),Z2227,Z2227⟩,⟨Z2995,(R Z6846 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4536,(R (R Z7626 u54 54) u118 118),(R (R Z984 u81 81) u115 115)⟩,⟨Z1765,Z5435,Z1765,Z1765⟩,⟨Z2340,Z6205,Z2340,Z2340⟩,⟨Z3151,(R Z6981 u85 85),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z286,Z3454,Z7133,Z286⟩,⟨(R (R Z1306 u73 73) u81 81),Z4877,Z7748,(R (R Z1306 u73 73) u81 81)⟩,⟨Z1995,Z5652,Z1995,Z1995⟩,⟨(R u113 Z2508 113),Z6602,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z502,Z3663,Z7254,Z502⟩,⟨Z1474,Z5116,Z1474,Z1474⟩,⟨Z2136,Z5785,Z2136,Z2136⟩,⟨Z2833,(R Z6782 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z719,Z3863,(R (R Z7482 u54 54) u118 118),Z719⟩,⟨(R u96 Z1608 96),Z5266,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2254 48),(R Z6018 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3032,(R Z6862 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R Z1040 u68 68),Z4741,(R Z7654 u85 85),(R Z1040 u68 68)⟩,⟨Z1832,Z5467,Z1832,Z1832⟩,⟨(R u48 Z2362 48),Z6314,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3205 u118 118),Z7007,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3260,Z7046,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1184,Z4783,(R (R (R Z7680 u54 54) u85 85) u118 118),Z1184⟩,⟨Z1873,Z5540,Z1873,Z1873⟩,⟨(R u48 Z2407 48),(R (R Z6432 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z334,Z3524,Z7156,Z334⟩,⟨(R u82 Z1351 82),Z4959,(R (R Z7782 u54 54) u118 118),(R u82 Z1351 82)⟩,⟨Z2022,Z5706,Z2022,Z2022⟩,⟨Z2665,(R Z6713 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R Z590 u11 11),Z3713,Z7288,(R Z590 u11 11)⟩,⟨Z1515,Z5160,Z1515,Z1515⟩,⟨Z2172,Z5849,Z2172,Z2172⟩,⟨(R u113 Z2930 113),(R (R Z6818 u68 68) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z777,Z3885,Z7588,Z777⟩,⟨(R u96 Z1652 96),Z5368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2304,Z6120,Z2304,Z2304⟩,⟨Z3087,Z6897,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3333,Z7099,(R u3 Z151 3)⟩,⟨(R u32 Z1215 32),Z4814,Z7704,(R u32 Z1215 32)⟩,⟨Z1923,Z5583,Z1923,Z1923⟩,⟨(R u48 Z2457 48),Z6502,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z359,Z3569,Z7193,Z359⟩,⟨(R u75 Z1400 75),Z5057,(R (R Z7803 u54 54) u118 118),(R u75 Z1400 75)⟩,⟨(R u48 Z2047 48),Z5733,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2681,(R (R Z6736 u68 68) u85 85),Z2681,Z2681⟩⟩,⟨⟨Z653,Z3769,(R Z7433 u85 85),Z653⟩,⟨(R u96 Z1548 96),Z5209,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2201,Z5887,Z2201,Z2201⟩,⟨Z2978,(R (R (R Z6834 u54 54) u68 68) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u82 Z927 82),Z4236,Z7604,(R u82 Z927 82)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5411,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2326,Z6166,Z2326,Z2326⟩,⟨Z3133,Z6943,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z267,Z3432,Z7120,Z267⟩,⟨Z1254,Z4854,Z7733,Z1254⟩,⟨(R Z1971 u118 118),Z5624,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u112 Z2477 112),Z6570,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z472,Z3632,(R Z7235 u85 85),Z472⟩,⟨(R u32 Z1432 32),Z5077,(R (R Z7847 u54 54) u118 118),(R u32 Z1432 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5751,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2807,(R Z6754 u68 68),Z2807,Z2807⟩⟩,⟨⟨Z694,Z3842,Z7457,Z694⟩,⟨(R u32 Z1580 32),Z5253,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u75 Z2231 75),(R Z5985 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2999,(R Z6850 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z989,Z4580,(R Z7635 u85 85),Z989⟩,⟨(R u3 Z1783 3),Z5439,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2344,(R (R Z6214 u54 54) u118 118),Z2344,Z2344⟩,⟨Z3155,(R (R Z6987 u54 54) u118 118),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z291,Z3460,Z7137,Z291⟩,⟨Z1317,Z4898,(R (R Z7759 u54 54) u118 118),Z1317⟩,⟨Z2001,Z5677,Z2001,Z2001⟩,⟨(R u113 Z2518 113),(R (R Z6612 u54 54) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z507 u73 73),Z3670,Z7258,(R Z507 u73 73)⟩,⟨Z1482,Z5127,Z1482,Z1482⟩,⟨Z2144,Z5801,Z2144,Z2144⟩,⟨(R Z2838 u115 115),(R Z6787 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z724,Z3869,Z7488,Z724⟩,⟨(R u32 Z1631 32),Z5274,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2261 48),(R Z6026 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3044,(R Z6866 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4758,(R Z7659 u85 85),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1843,Z5480,Z1843,Z1843⟩,⟨(R u112 Z2376 112),Z6320,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,(R (R Z7017 u54 54) u118 118),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u48 (R u32 Z3274 32) 48),Z7051,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1195 u85 85),Z4792,Z7690,(R Z1195 u85 85)⟩,⟨Z1899,Z5548,Z1899,Z1899⟩,⟨(R u48 Z2411 48),Z6440,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z341,Z3531,Z7162,Z341⟩,⟨Z1362,Z4992,(R (R Z7788 u54 54) u118 118),Z1362⟩,⟨Z2026,Z5712,Z2026,Z2026⟩,⟨Z2669,(R (R Z6719 u68 68) u85 85),Z2669,Z2669⟩⟩,⟨⟨(R Z617 u68 68),Z3735,Z7413,(R Z617 u68 68)⟩,⟨Z1519,Z5167,Z1519,Z1519⟩,⟨Z2179,Z5859,Z2179,Z2179⟩,⟨(R u113 Z2937 113),(R (R Z6822 u68 68) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4084,(R (R Z7592 u54 54) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5374,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2308,Z6136,Z2308,Z2308⟩,⟨Z3101,Z6909,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z161,Z3341,(R Z7108 u85 85),Z161⟩,⟨(R u32 Z1221 32),Z4826,Z7709,(R u32 Z1221 32)⟩,⟨Z1937,Z5597,Z1937,Z1937⟩,⟨(R u48 Z2461 48),Z6532,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z377,Z3579,Z7217,Z377⟩,⟨Z1404,Z5061,(R (R Z7810 u54 54) u118 118),Z1404⟩,⟨(R u112 Z2061 112),Z5737,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 Z2698 49),(R Z6740 u68 68),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z664,Z3793,Z7438,Z664⟩,⟨(R u96 Z1558 96),Z5224,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2212 u11 11),(R Z5955 u68 68),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2986,(R Z6838 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4444,Z7611,(R u82 (R Z931 u81 81) 82)⟩,⟨Z1753,Z5417,Z1753,Z1753⟩,⟨Z2331,Z6190,Z2331,Z2331⟩,⟨Z3139,(R (R Z6966 u54 54) u118 118),Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z275,Z3437,Z7124,Z275⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4858,Z7739,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z1975 u118 118),Z5629,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u112 Z2481 112),Z6580,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3639,Z7240,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5091,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2110,Z5764,Z2110,Z2110⟩,⟨Z2816,(R Z6758 u68 68),Z2816,Z2816⟩⟩,⟨⟨Z703,Z3854,(R (R Z7463 u54 54) u118 118),Z703⟩,⟨(R u96 Z1600 96),Z5258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u75 Z2235 75),(R Z5992 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3018,(R Z6854 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z1015 u18 18),Z4660,(R Z7644 u85 85),(R Z1015 u18 18)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5446,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2348,Z6224,Z2348,Z2348⟩,⟨Z3165,Z6992,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z295,Z3465,Z7142,Z295⟩,⟨(R u82 Z1335 82),Z4904,Z7765,(R u82 Z1335 82)⟩,⟨Z2007,Z5683,Z2007,Z2007⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6641,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨(R u75 Z544 75),Z3679,Z7263,(R u75 Z544 75)⟩,⟨Z1486,Z5140,Z1486,Z1486⟩,⟨Z2157,Z5815,Z2157,Z2157⟩,⟨Z2865,(R Z6791 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R Z746 u11 11),Z3873,(R Z7571 u85 85),(R Z746 u11 11)⟩,⟨(R u32 Z1639 32),Z5293,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2275 112),Z6050,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3050 u115 115),(R Z6870 u68 68),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z4768,(R Z7664 u85 85),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨(R u112 Z2386 112),(R (R Z6332 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3228,Z7023,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u112 (R u96 Z3300 96) 112),Z7072,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1199,Z4803,Z7695,Z1199⟩,⟨Z1906,Z5564,Z1906,Z1906⟩,⟨(R u112 Z2431 112),(R Z6470 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3557,Z7167,(R Z348 u67 67)⟩,⟨(R Z1385 u11 11),Z5008,Z7794,(R Z1385 u11 11)⟩,⟨Z2030,Z5720,Z2030,Z2030⟩,⟨Z2673,(R Z6723 u68 68),Z2673,Z2673⟩⟩,⟨⟨Z628,Z3759,Z7421,Z628⟩,⟨(R u32 Z1523 32),Z5184,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2183,Z5866,Z2183,Z2183⟩,⟨Z2959,(R (R Z6826 u68 68) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4124,Z7596,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5389,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2312,Z6148,Z2312,Z2312⟩,⟨Z3107,Z6914,Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3393,(R Z7112 u85 85),(R u65 Z231 65)⟩,⟨(R u96 Z1236 96),Z4835,Z7715,(R u96 Z1236 96)⟩,⟨(R Z1950 u54 54),Z5606,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u48 Z2466 48),Z6546,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z383,Z3613,Z7224,Z383⟩,⟨(R u32 Z1418 32),Z5065,(R (R Z7823 u54 54) u118 118),(R u32 Z1418 32)⟩,⟨(R u112 Z2070 112),Z5743,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2719 113),(R Z6744 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z669 u73 73),Z3821,Z7446,(R Z669 u73 73)⟩,⟨Z1570,Z5238,Z1570,Z1570⟩,⟨Z2223,(R Z5962 u68 68),Z2223,Z2223⟩,⟨Z2990,(R Z6842 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z936,Z4488,(R (R Z7618 u54 54) u118 118),Z936⟩,⟨Z1760,Z5431,Z1760,Z1760⟩,⟨Z2335,Z6198,Z2335,Z2335⟩,⟨Z3145,(R Z6975 u85 85),Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z282,Z3447,Z7129,Z282⟩,⟨(R (R Z1301 u73 73) u81 81),Z4862,(R (R Z7743 u54 54) u118 118),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1989,Z5647,Z1989,Z1989⟩,⟨(R u112 Z2485 112),Z6590,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z498,Z3654,Z7245,Z498⟩,⟨(R u96 Z1456 96),Z5101,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2131 u73 73),Z5771,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2823,(R Z6762 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z714,Z3859,Z7475,Z714⟩,⟨(R u96 Z1604 96),Z5262,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2247 48),(R Z6006 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6858 u54 54) u68 68) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z1022,Z4720,(R Z7649 u85 85),Z1022⟩,⟨Z1821,Z5459,Z1821,Z1821⟩,⟨(R u48 Z2352 48),Z6298,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3184 u54 54),Z7002,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z299,Z3503,(R (R Z7147 u54 54) u118 118),Z299⟩,⟨Z1340,Z4916,(R (R Z7771 u54 54) u118 118),Z1340⟩,⟨Z2014,Z5690,Z2014,Z2014⟩,⟨Z2628,(R (R Z6677 u54 54) u118 118),Z2628,Z2628⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3697,(R (R Z7267 u54 54) u118 118),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨Z2164,Z5832,Z2164,Z2164⟩,⟨Z2885,(R Z6808 u68 68),Z2885,Z2885⟩⟩,⟨⟨(R u75 Z761 75),Z3877,(R Z7577 u85 85),(R u75 Z761 75)⟩,⟨(R u96 Z1644 96),Z5305,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2285 112),Z6080,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3066,(R (R (R Z6876 u54 54) u68 68) u118 118),Z3066,Z3066⟩⟩,⟨⟨Z1148,Z4773,(R (R (R Z7668 u54 54) u85 85) u118 118),Z1148⟩,⟨Z1858,Z5506,Z1858,Z1858⟩,⟨(R u112 Z2390 112),(R Z6402 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3236,(R (R Z7030 u54 54) u118 118),Z3236,Z3236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3254,(R Z7041 u85 85),(R u65 Z30 65)⟩,⟨Z1173,Z4780,(R (R (R Z7673 u54 54) u85 85) u118 118),Z1173⟩,⟨(R Z1869 u68 68),Z5534,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u48 Z2404 48),Z6422,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z310,Z3519,(R (R Z7153 u54 54) u118 118),Z310⟩,⟨(R u82 Z1348 82),Z4932,(R (R Z7777 u54 54) u118 118),(R u82 Z1348 82)⟩,⟨Z2019,Z5703,Z2019,Z2019⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6686 u54 54) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z565,Z3706,Z7282,Z565⟩,⟨Z1511,Z5149,Z1511,Z1511⟩,⟨Z2169,Z5837,Z2169,Z2169⟩,⟨(R u113 Z2924 113),(R (R (R Z6813 u54 54) u68 68) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z767 75),Z3882,Z7584,(R u75 Z767 75)⟩,⟨(R u96 Z1649 96),Z5323,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2300,Z6104,Z2300,Z2300⟩,⟨Z3080,(R Z6889 u85 85),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3322,Z7096,(R u3 Z148 3)⟩,⟨(R u32 Z1209 32),Z4810,(R (R Z7700 u54 54) u118 118),(R u32 Z1209 32)⟩,⟨Z1919,Z5579,Z1919,Z1919⟩,⟨(R u112 Z2436 112),(R Z6492 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z354,Z3564,Z7189,Z354⟩,⟨Z1397,Z5036,Z7800,Z1397⟩,⟨(R u48 Z2041 48),Z5728,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2678 u115 115),(R Z6731 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z646,Z3764,(R (R (R Z7429 u54 54) u85 85) u118 118),Z646⟩,⟨(R u32 Z1535 32),Z5197,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2188,Z5871,Z2188,Z2188⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6831 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u82 Z924 82),Z4164,Z7601,(R u82 Z924 82)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5400,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2317,Z6160,Z2317,Z2317⟩,⟨(R Z3130 u57 57),Z6937,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨Z261,Z3417,(R Z7117 u85 85),Z261⟩,⟨(R u96 Z1245 96),Z4849,(R (R Z7724 u54 54) u118 118),(R u96 Z1245 96)⟩,⟨Z1959,Z5618,Z1959,Z1959⟩,⟨(R u112 Z2474 112),Z6557,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z405 u68 68),Z3618,(R Z7232 u85 85),(R Z405 u68 68)⟩,⟨(R u32 Z1426 32),Z5070,(R (R Z7843 u54 54) u118 118),(R u32 Z1426 32)⟩,⟨Z2079,Z5748,Z2079,Z2079⟩,⟨Z2795,(R Z6751 u68 68),Z2795,Z2795⟩⟩,⟨⟨Z678,Z3830,Z7454,Z678⟩,⟨(R u32 Z1577 32),Z5247,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u75 Z2228 75),(R Z5978 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2996,(R Z6847 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4540,Z7629,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1770,Z5436,Z1770,Z1770⟩,⟨Z2341,Z6208,Z2341,Z2341⟩,⟨Z3152,Z6983,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z287,Z3455,Z7134,Z287⟩,⟨Z1307,Z4883,(R (R Z7749 u54 54) u118 118),Z1307⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨(R u113 Z2509 113),Z6606,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z503,Z3665,Z7255,Z503⟩,⟨Z1475,Z5120,Z1475,Z1475⟩,⟨Z2138,Z5788,Z2138,Z2138⟩,⟨(R Z2834 u115 115),(R Z6783 u68 68),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z720,Z3864,Z7483,Z720⟩,⟨(R u32 Z1627 32),Z5267,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2255 48),(R Z6020 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3035,(R Z6863 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z1044,Z4751,(R (R (R Z7655 u54 54) u85 85) u118 118),Z1044⟩,⟨Z1833,Z5468,Z1833,Z1833⟩,⟨(R u48 Z2363 48),Z6315,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3206 u118 118),Z7008,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3261,Z7047,(R u65 Z68 65)⟩,⟨Z1191,Z4784,(R (R (R Z7681 u54 54) u85 85) u118 118),Z1191⟩,⟨(R (R Z1894 u5 5) u33 33),Z5541,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u48 Z2408 48),Z6434,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z335,Z3525,Z7157,Z335⟩,⟨(R u82 Z1353 82),Z4969,Z7784,(R u82 Z1353 82)⟩,⟨Z2023,Z5707,Z2023,Z2023⟩,⟨Z2666,(R Z6714 u68 68),Z2666,Z2666⟩⟩,⟨⟨Z591,Z3716,Z7289,Z591⟩,⟨(R Z1516 u85 85),Z5163,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2176,Z5851,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R (R Z6819 u68 68) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3886,Z7589,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5369,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2305,(R Z6122 u85 85),Z2305,Z2305⟩,⟨Z3092,Z6898,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z158,Z3335,Z7100,Z158⟩,⟨(R u32 Z1216 32),Z4816,Z7705,(R u32 Z1216 32)⟩,⟨Z1924,Z5585,Z1924,Z1924⟩,⟨(R u48 Z2458 48),Z6510,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z360,Z3572,(R (R Z7197 u54 54) u118 118),Z360⟩,⟨Z1401,Z5058,Z7807,Z1401⟩,⟨(R u48 Z2048 48),Z5734,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2692 49),(R Z6737 u68 68),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z658,Z3771,Z7434,Z658⟩,⟨(R u96 Z1549 96),Z5211,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2203,(R (R Z5934 u54 54) u118 118),Z2203,Z2203⟩,⟨Z2979,(R Z6835 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u82 Z928 82),Z4320,(R (R Z7607 u54 54) u118 118),(R u82 Z928 82)⟩,⟨Z1749,Z5412,Z1749,Z1749⟩,⟨Z2327,Z6175,Z2327,Z2327⟩,⟨Z3134,Z6945,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3433,Z7121,(R (R Z269 u2 2) u5 5)⟩,⟨Z1255,Z4855,Z7734,Z1255⟩,⟨Z1972,Z5625,Z1972,Z1972⟩,⟨(R u112 Z2478 112),Z6571,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z475,Z3633,(R Z7236 u85 85),Z475⟩,⟨(R u96 Z1440 96),Z5081,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5752,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2809 u51 51),(R Z6755 u68 68),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z695,Z3847,Z7458,Z695⟩,⟨(R u32 Z1581 32),Z5255,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2232,(R Z5986 u68 68),Z2232,Z2232⟩,⟨Z3005,(R (R (R Z6851 u54 54) u68 68) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z999,Z4620,(R (R (R Z7638 u54 54) u85 85) u118 118),Z999⟩,⟨(R (R Z1786 u33 33) u51 51),Z5440,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2345,(R (R Z6216 u54 54) u118 118),Z2345,Z2345⟩,⟨Z3156,Z6988,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z292,Z3462,Z7138,Z292⟩,⟨(R Z1328 u18 18),Z4900,(R (R Z7760 u54 54) u118 118),(R Z1328 u18 18)⟩,⟨Z2002,Z5678,Z2002,Z2002⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6632,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R Z508 u73 73),Z3672,Z7259,(R Z508 u73 73)⟩,⟨Z1483,Z5137,Z1483,Z1483⟩,⟨Z2145,Z5812,Z2145,Z2145⟩,⟨(R Z2839 u115 115),(R (R (R Z6788 u54 54) u68 68) u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z738,Z3870,(R Z7567 u85 85),Z738⟩,⟨(R u32 Z1633 32),Z5280,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2269 112),Z6030,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3046 u115 115),(R Z6867 u68 68),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4761,(R Z7660 u85 85),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1844,Z5483,Z1844,Z1844⟩,⟨(R u112 Z2377 112),Z6324,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3222,Z7019,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R u48 (R u32 Z3280 32) 48),Z7052,(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1196 u85 85),Z4796,Z7691,(R Z1196 u85 85)⟩,⟨Z1900,Z5550,Z1900,Z1900⟩,⟨(R u112 Z2428 112),Z6446,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z342,Z3533,(R (R Z7163 u54 54) u118 118),Z342⟩,⟨Z1371,Z5001,(R (R Z7789 u54 54) u118 118),Z1371⟩,⟨Z2027,Z5713,Z2027,Z2027⟩,⟨Z2670,(R Z6720 u68 68),Z2670,Z2670⟩⟩,⟨⟨Z618,Z3739,Z7414,Z618⟩,⟨(R u32 Z1520 32),Z5173,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2180,Z5862,Z2180,Z2180⟩,⟨(R u113 Z2939 113),(R (R Z6823 u68 68) u85 85),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4088,Z7593,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5375,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2309,Z6138,Z2309,Z2309⟩,⟨Z3103,Z6910,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3372,(R Z7109 u85 85),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z4828,Z7711,(R u96 Z1229 96)⟩,⟨(R Z1945 u54 54),Z5603,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u48 Z2462 48),Z6534,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z378,Z3589,Z7218,Z378⟩,⟨(R u75 Z1406 75),Z5062,(R (R Z7811 u54 54) u118 118),(R u75 Z1406 75)⟩,⟨(R u112 Z2064 112),Z5738,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2699 49),(R Z6741 u68 68),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z665 u73 73),Z3794,(R (R Z7439 u54 54) u118 118),(R Z665 u73 73)⟩,⟨(R u96 Z1559 96),Z5225,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2214 u11 11),(R Z5956 u68 68),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2987,(R Z6839 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4456,(R (R Z7613 u54 54) u118 118),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1756,Z5418,Z1756,Z1756⟩,⟨Z2332,Z6193,Z2332,Z2332⟩,⟨Z3140,(R Z6971 u85 85),Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z276,Z3439,Z7125,Z276⟩,⟨Z1281,Z4859,Z7740,Z1281⟩,⟨(R Z1976 u118 118),Z5630,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u112 Z2482 112),(R (R Z6582 u54 54) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3641,Z7241,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5092,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2112,Z5765,Z2112,Z2112⟩,⟨Z2817,(R (R (R Z6759 u54 54) u68 68) u118 118),Z2817,Z2817⟩⟩,⟨⟨Z704,Z3855,(R (R Z7469 u54 54) u118 118),Z704⟩,⟨(R u96 Z1601 96),Z5259,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2236,(R Z5994 u68 68),Z2236,Z2236⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6855 u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u82 Z1016 82),Z4664,(R Z7645 u85 85),(R u82 Z1016 82)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5451,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2349 48),Z6226,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3180 u54 54),Z6993,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z296,Z3467,Z7143,Z296⟩,⟨Z1337,Z4908,Z7768,Z1337⟩,⟨Z2009,Z5684,Z2009,Z2009⟩,⟨(R u113 Z2556 113),(R (R Z6656 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3680,Z7264,(R u75 Z545 75)⟩,⟨Z1489,Z5141,Z1489,Z1489⟩,⟨Z2158,Z5816,Z2158,Z2158⟩,⟨(R Z2866 u54 54),(R Z6792 u68 68),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z747 u11 11),Z3874,(R (R (R Z7573 u54 54) u85 85) u118 118),(R Z747 u11 11)⟩,⟨(R u32 Z1640 32),Z5298,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2279 112),Z6052,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3051 u115 115),(R Z6872 u68 68),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u82 Z1133 82),Z4769,(R Z7665 u85 85),(R u82 Z1133 82)⟩,⟨Z1850,Z5501,Z1850,Z1850⟩,⟨(R u112 Z2387 112),Z6338,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3233,Z7024,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u112 (R u96 Z3306 96) 112),Z7073,(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1200 u85 85),Z4806,Z7696,(R Z1200 u85 85)⟩,⟨Z1907,Z5565,Z1907,Z1907⟩,⟨(R u112 Z2432 112),(R (R (R Z6473 u54 54) u85 85) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3559,Z7169,(R Z349 u67 67)⟩,⟨Z1388,Z5013,Z7795,Z1388⟩,⟨(R u48 Z2032 48),Z5721,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2674,(R Z6724 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z634,Z3760,Z7422,Z634⟩,⟨(R u32 Z1531 32),Z5185,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2184,Z5867,Z2184,Z2184⟩,⟨Z2962,(R (R Z6827 u68 68) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R u82 Z920 82),Z4140,Z7597,(R u82 Z920 82)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5393,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2313,(R (R Z6150 u54 54) u118 118),Z2313,Z2313⟩,⟨Z3108,Z6916,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3394,(R (R (R Z7113 u54 54) u85 85) u118 118),(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),Z4836,Z7717,(R u96 Z1238 96)⟩,⟨Z1951,Z5607,Z1951,Z1951⟩,⟨(R u48 Z2467 48),Z6548,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z389,Z3614,(R Z7228 u85 85),Z389⟩,⟨(R u32 Z1419 32),Z5066,(R (R Z7824 u54 54) u118 118),(R u32 Z1419 32)⟩,⟨(R u112 Z2071 112),Z5744,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2724 113),(R Z6745 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z670 u73 73),Z3823,(R (R Z7448 u54 54) u118 118),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z5240,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u75 Z2224 75),(R Z5963 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2991,(R (R (R Z6843 u54 54) u68 68) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u3 Z953 3),Z4508,(R (R Z7623 u54 54) u118 118),(R u3 Z953 3)⟩,⟨Z1761,Z5432,Z1761,Z1761⟩,⟨Z2337,Z6200,Z2337,Z2337⟩,⟨Z3146,(R (R (R Z6977 u54 54) u85 85) u118 118),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z283,Z3449,Z7130,Z283⟩,⟨(R Z1302 u81 81),Z4865,Z7745,(R Z1302 u81 81)⟩,⟨Z1990,Z5648,Z1990,Z1990⟩,⟨(R u112 Z2487 112),Z6597,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z499,Z3656,Z7248,Z499⟩,⟨(R u96 Z1457 96),Z5104,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2133 u73 73),Z5778,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2827,(R Z6763 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z716,Z3860,Z7478,Z716⟩,⟨(R u96 Z1605 96),Z5263,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2248 48),(R Z6008 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3026,(R Z6859 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z1024,Z4724,(R Z7651 u85 85),Z1024⟩,⟨Z1822,Z5460,Z1822,Z1822⟩,⟨(R u48 Z2359 48),Z6300,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3191,Z7003,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z300,Z3510,Z7149,Z300⟩,⟨(R u82 Z1341 82),Z4924,Z7773,(R u82 Z1341 82)⟩,⟨Z2015,Z5691,Z2015,Z2015⟩,⟨Z2645,(R (R Z6680 u54 54) u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3699,Z7269,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1502,Z5145,Z1502,Z1502⟩,⟨Z2165,Z5833,Z2165,Z2165⟩,⟨(R Z2888 u118 118),(R Z6809 u68 68),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u75 Z762 75),Z3878,Z7578,(R u75 Z762 75)⟩,⟨(R u96 Z1645 96),Z5306,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2286 112),(R (R Z6084 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3073,(R Z6878 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z1149,Z4774,(R Z7669 u85 85),Z1149⟩,⟨Z1865,Z5507,Z1865,Z1865⟩,⟨Z2399,(R Z6404 u85 85),Z2399,Z2399⟩,⟨Z3248,Z7031,Z3248,Z3248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3258,Z7042,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1180,Z4781,(R (R (R Z7678 u54 54) u85 85) u118 118),Z1180⟩,⟨(R Z1870 u68 68),Z5537,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2405 48),(R (R Z6429 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z320,Z3521,Z7154,Z320⟩,⟨Z1349,Z4942,Z7779,Z1349⟩,⟨Z2020,Z5704,Z2020,Z2020⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6688 u54 54) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z587 u11 11),Z3708,(R (R Z7284 u54 54) u118 118),(R Z587 u11 11)⟩,⟨(R Z1513 u85 85),Z5152,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2170,Z5847,Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R Z6815 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z768 75),Z3883,Z7586,(R u75 Z768 75)⟩,⟨(R u96 Z1650 96),Z5337,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2301,Z6110,Z2301,Z2301⟩,⟨Z3081,Z6894,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3328,Z7097,(R u3 Z149 3)⟩,⟨(R u32 Z1210 32),Z4811,Z7702,(R u32 Z1210 32)⟩,⟨Z1920,Z5581,Z1920,Z1920⟩,⟨(R u112 Z2437 112),Z6494,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z356,Z3566,(R Z7190 u85 85),Z356⟩,⟨(R u75 Z1398 75),Z5053,Z7801,(R u75 Z1398 75)⟩,⟨(R u48 Z2044 48),Z5729,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2679 u115 115),(R Z6733 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z648,Z3765,(R Z7431 u85 85),Z648⟩,⟨(R u96 Z1546 96),Z5203,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨Z2973,(R Z6832 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R u82 Z925 82),Z4172,Z7602,(R u82 Z925 82)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5402,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2318,Z6164,Z2318,Z2318⟩,⟨(R Z3131 u57 57),Z6939,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨Z262,Z3418,Z7118,Z262⟩,⟨(R u96 Z1247 96),Z4851,(R (R Z7725 u54 54) u118 118),(R u96 Z1247 96)⟩,⟨Z1963,Z5622,Z1963,Z1963⟩,⟨(R u112 Z2475 112),Z6558,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z459,Z3619,(R (R (R Z7233 u54 54) u85 85) u118 118),Z459⟩,⟨(R u32 Z1430 32),Z5071,(R (R Z7845 u54 54) u118 118),(R u32 Z1430 32)⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨Z2796,(R (R Z6752 u68 68) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z679,Z3831,Z7455,Z679⟩,⟨(R u32 Z1578 32),Z5249,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2229,(R Z5980 u68 68),Z2229,Z2229⟩,⟨Z2997,(R Z6848 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4548,(R Z7633 u85 85),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u3 Z1772 3),Z5437,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2342,Z6210,Z2342,Z2342⟩,⟨Z3153,Z6985,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z288,Z3456,Z7135,Z288⟩,⟨Z1311,Z4886,Z7753,Z1311⟩,⟨Z1998,Z5659,Z1998,Z1998⟩,⟨(R u113 Z2515 113),Z6608,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z504,Z3666,Z7256,Z504⟩,⟨Z1476,Z5122,Z1476,Z1476⟩,⟨Z2139,Z5790,Z2139,Z2139⟩,⟨(R Z2835 u115 115),(R Z6784 u68 68),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z721,Z3866,Z7484,Z721⟩,⟨(R u32 Z1628 32),Z5269,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2259 48),(R Z6022 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3037,(R (R (R Z6864 u54 54) u68 68) u118 118),Z3037,Z3037⟩⟩,⟨⟨(R Z1064 u17 17),Z4755,(R Z7656 u85 85),(R Z1064 u17 17)⟩,⟨Z1834,Z5469,Z1834,Z1834⟩,⟨(R u48 Z2364 48),Z6316,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3208 u118 118),(R (R Z7011 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3262,(R (R Z7048 u54 54) u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1192,Z4786,Z7688,Z1192⟩,⟨(R (R Z1896 u5 5) u33 33),Z5543,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u48 Z2409 48),Z6436,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z336,Z3527,(R (R Z7158 u54 54) u118 118),Z336⟩,⟨Z1356,Z4986,Z7785,Z1356⟩,⟨Z2024,Z5709,Z2024,Z2024⟩,⟨Z2667,(R Z6716 u68 68),Z2667,Z2667⟩⟩,⟨⟨(R u75 Z594 75),Z3719,(R Z7411 u85 85),(R u75 Z594 75)⟩,⟨(R Z1517 u85 85),Z5164,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2177,Z5852,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z6820 u68 68) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4052,Z7590,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5371,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2306,Z6126,Z2306,Z2306⟩,⟨Z3099,Z6902,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z159,Z3337,(R (R Z7102 u54 54) u118 118),Z159⟩,⟨(R u32 Z1218 32),Z4824,Z7706,(R u32 Z1218 32)⟩,⟨Z1929,Z5586,Z1929,Z1929⟩,⟨(R u48 Z2459 48),(R (R Z6514 u54 54) u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z366,Z3575,Z7199,Z366⟩,⟨(R u75 Z1402 75),Z5059,(R (R Z7808 u54 54) u118 118),(R u75 Z1402 75)⟩,⟨(R u48 Z2050 48),Z5735,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2693 49),(R Z6738 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z659,Z3773,Z7435,Z659⟩,⟨(R u96 Z1556 96),Z5214,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2206,Z5951,Z2206,Z2206⟩,⟨Z2984,(R Z6836 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u82 Z929 82),Z4428,Z7608,(R u82 Z929 82)⟩,⟨Z1750,Z5414,Z1750,Z1750⟩,⟨Z2328,Z6182,Z2328,Z2328⟩,⟨Z3135,Z6962,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3434,Z7122,(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4856,(R (R Z7736 u54 54) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z1973 u118 118),Z5626,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u112 Z2479 112),Z6574,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z478,Z3635,Z7238,Z478⟩,⟨(R u96 Z1444 96),Z5083,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5753,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2813 u51 51),(R Z6756 u68 68),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z697,Z3848,Z7459,Z697⟩,⟨(R u32 Z1582 32),Z5256,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u75 Z2233 75),(R Z5987 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3006,(R Z6852 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R Z1010 u18 18),Z4624,(R Z7642 u85 85),(R Z1010 u18 18)⟩,⟨Z1796,Z5441,Z1796,Z1796⟩,⟨Z2346,Z6221,Z2346,Z2346⟩,⟨Z3157,Z6989,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z293,Z3463,Z7139,Z293⟩,⟨Z1330,Z4901,(R (R Z7761 u54 54) u118 118),Z1330⟩,⟨Z2004,Z5679,Z2004,Z2004⟩,⟨(R u113 Z2550 113),(R (R Z6634 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z509 u73 73),Z3675,(R (R Z7260 u54 54) u118 118),(R Z509 u73 73)⟩,⟨Z1484,Z5138,Z1484,Z1484⟩,⟨Z2146,Z5813,Z2146,Z2146⟩,⟨Z2840,(R Z6789 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z739,Z3871,(R Z7568 u85 85),Z739⟩,⟨(R u32 Z1636 32),Z5284,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2273 112),Z6035,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3047 u115 115),(R Z6868 u68 68),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z1095,Z4763,(R Z7661 u85 85),Z1095⟩,⟨Z1845,Z5491,Z1845,Z1845⟩,⟨(R u112 Z2378 112),Z6328,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3223,Z7021,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u48 (R u32 Z3283 32) 48),Z7069,(R u3 (R u1 Z91 1) 3)⟩,⟨(R Z1197 u85 85),Z4800,(R (R Z7692 u54 54) u118 118),(R Z1197 u85 85)⟩,⟨Z1901,Z5557,Z1901,Z1901⟩,⟨(R u112 Z2429 112),(R Z6452 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z346,Z3536,(R (R Z7164 u54 54) u118 118),Z346⟩,⟨Z1375,Z5005,(R (R Z7790 u54 54) u118 118),Z1375⟩,⟨Z2028,Z5714,Z2028,Z2028⟩,⟨Z2671,(R Z6721 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z621,Z3756,(R (R Z7418 u54 54) u118 118),Z621⟩,⟨(R u32 Z1521 32),Z5176,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2181,Z5864,Z2181,Z2181⟩,⟨Z2946,(R (R (R (R Z6824 u54 54) u68 68) u85 85) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4096,Z7594,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5376,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2310,Z6140,Z2310,Z2310⟩,⟨Z3104,Z6911,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3375,(R Z7110 u85 85),(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),Z4831,Z7712,(R u96 Z1232 96)⟩,⟨Z1946,Z5604,Z1946,Z1946⟩,⟨(R u48 Z2463 48),Z6536,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z379,Z3591,Z7220,Z379⟩,⟨Z1408,Z5063,Z7816,Z1408⟩,⟨(R u112 Z2065 112),Z5739,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2700 49),(R Z6742 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z666 u73 73),Z3799,Z7444,(R Z666 u73 73)⟩,⟨(R u96 Z1560 96),Z5230,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2217,(R Z5958 u68 68),Z2217,Z2217⟩,⟨Z2988,(R Z6840 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4460,Z7615,(R u82 (R Z933 u81 81) 82)⟩,⟨Z1758,Z5423,Z1758,Z1758⟩,⟨Z2333,Z6194,Z2333,Z2333⟩,⟨Z3141,(R Z6973 u85 85),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z277,Z3445,Z7126,Z277⟩,⟨Z1287,Z4860,Z7741,Z1287⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R u112 Z2483 112),(R (R Z6584 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z496,Z3644,Z7242,Z496⟩,⟨(R u96 Z1451 96),Z5097,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2115,Z5767,Z2115,Z2115⟩,⟨Z2821,(R Z6760 u68 68),Z2821,Z2821⟩⟩,⟨⟨Z705,Z3856,Z7473,Z705⟩,⟨(R u96 Z1602 96),Z5260,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2242,(R Z5996 u68 68),Z2242,Z2242⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6856 u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u82 Z1017 82),Z4668,(R Z7646 u85 85),(R u82 Z1017 82)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5453,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2350 48),Z6228,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3181,(R (R Z6996 u54 54) u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z297,Z3500,Z7144,Z297⟩,⟨(R u82 Z1338 82),Z4910,Z7769,(R u82 Z1338 82)⟩,⟨Z2010,Z5685,Z2010,Z2010⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6664,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3684,Z7265,(R u75 Z548 75)⟩,⟨Z1490,Z5142,Z1490,Z1490⟩,⟨Z2159,Z5820,Z2159,Z2159⟩,⟨Z2873,(R (R Z6806 u68 68) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z748,Z3875,(R Z7574 u85 85),Z748⟩,⟨(R u32 Z1642 32),Z5303,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2280 112),Z6058,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3052,(R (R (R Z6874 u54 54) u68 68) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u82 Z1138 82),Z4771,(R Z7666 u85 85),(R u82 Z1138 82)⟩,⟨Z1852,Z5503,Z1852,Z1852⟩,⟨(R u112 Z2388 112),Z6340,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3234,(R (R Z7027 u54 54) u118 118),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R u112 (R u96 Z3309 96) 112),(R (R Z7077 u54 54) u118 118),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1201,Z4807,Z7697,Z1201⟩,⟨Z1911,Z5571,Z1911,Z1911⟩,⟨(R u112 Z2433 112),(R (R (R Z6474 u54 54) u85 85) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3560,Z7170,(R Z351 u67 67)⟩,⟨(R u75 Z1389 75),Z5015,Z7797,(R u75 Z1389 75)⟩,⟨(R u48 Z2035 48),Z5722,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2675 u115 115),(R (R (R Z6726 u54 54) u68 68) u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3761,(R Z7424 u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5186,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2185,Z5868,Z2185,Z2185⟩,⟨Z2965,(R (R Z6828 u68 68) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u82 Z921 82),Z4144,Z7598,(R u82 Z921 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5394,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2314,(R (R Z6152 u54 54) u118 118),Z2314,Z2314⟩,⟨Z3109,(R Z6934 u85 85),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3395,(R Z7114 u85 85),(R u65 Z238 65)⟩,⟨(R u96 Z1241 96),Z4841,(R (R Z7718 u54 54) u118 118),(R u96 Z1241 96)⟩,⟨Z1954,Z5609,Z1954,Z1954⟩,⟨(R u48 Z2471 48),(R (R Z6549 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z400 u68 68),Z3615,(R Z7229 u85 85),(R Z400 u68 68)⟩,⟨(R u32 Z1420 32),Z5067,(R (R Z7825 u54 54) u118 118),(R u32 Z1420 32)⟩,⟨(R u112 Z2073 112),Z5745,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6746 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z671,Z3827,Z7450,Z671⟩,⟨(R u32 Z1574 32),Z5242,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u75 Z2225 75),(R Z5964 u68 68),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2993,(R Z6844 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4512,(R (R Z7624 u54 54) u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨Z1762,Z5433,Z1762,Z1762⟩,⟨Z2338,Z6202,Z2338,Z2338⟩,⟨Z3147,(R Z6979 u85 85),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z284,Z3451,Z7131,Z284⟩,⟨(R (R Z1304 u73 73) u81 81),Z4866,Z7746,(R (R Z1304 u73 73) u81 81)⟩,⟨Z1992,Z5649,Z1992,Z1992⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6598,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z500,Z3660,Z7249,Z500⟩,⟨(R u96 Z1458 96),Z5110,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2134 u73 73),Z5781,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2828,(R Z6780 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z717,Z3861,(R (R Z7479 u54 54) u118 118),Z717⟩,⟨(R u96 Z1606 96),Z5264,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6010 u54 54) u68 68) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3028,(R Z6860 u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u82 Z1028 82),Z4732,(R Z7652 u85 85),(R u82 Z1028 82)⟩,⟨Z1828,Z5461,Z1828,Z1828⟩,⟨(R u48 Z2360 48),(R Z6304 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3194,(R (R Z7004 u54 54) u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3512,Z7150,(R u3 Z305 3)⟩,⟨(R u82 Z1342 82),Z4926,Z7774,(R u82 Z1342 82)⟩,⟨Z2016,Z5692,Z2016,Z2016⟩,⟨Z2646,(R (R Z6682 u54 54) u118 118),Z2646,Z2646⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3701,Z7271,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1504,Z5146,Z1504,Z1504⟩,⟨Z2166,Z5834,Z2166,Z2166⟩,⟨(R Z2890 u118 118),(R Z6810 u68 68),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z763 75),Z3879,Z7579,(R u75 Z763 75)⟩,⟨(R u96 Z1646 96),Z5309,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2287 112),Z6090,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3075,(R Z6880 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z1160,Z4776,(R Z7670 u85 85),Z1160⟩,⟨(R Z1866 u68 68),Z5508,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨Z3249,Z7032,Z3249,Z3249⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39971 ok39971)
