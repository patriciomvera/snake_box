import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s42592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 8560181047596826542106) (lf 57349)) (node (lf 1315079681179164676) (lf 981883685752750132) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1026937276964839556) (lf 9298113870836938735660) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114587351) (lf 1062957271447273484) (lf 17114587351) (lf 17114587351))) (node (node (lf 10403045515) (lf 3440973) (lf 1044926379994791974) (lf 10403045515)) (node (lf 97318524477583) (lf 1144050655733727352) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710733) (lf 7785037857) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 747675611656667150) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645553156100) (lf 3506557) (lf 130850071887914) (lf 10182981059645553156100)) (node (lf 101717107859607) (lf 7600770210677578252312) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948553) (lf 747672307484622856) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 747678905359712276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407194837147) (lf 774708756708950046) (lf 8781695125257353756746) (lf 120407194837147)) (node (lf 12685107373) (lf 7822338307344378200092) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1071931486293049352) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 909809593067323414) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4630814725) (lf 3522857) (lf 1071947978161569828) (lf 4630814725)) (node (lf 22542605918217) (lf 900822190994817082) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 82472029306892) (lf 44535120453701) (lf 44535120453701)) (node (lf 729121) (lf 1071986461069115404) (lf 729121) (lf 729121))) (node (node (lf 43433863553039) (lf 3391835) (lf 8707773021182350671910) (lf 43433863553039)) (node (lf 7583703085) (lf 6862891436130552741904) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472298815690) (lf 747672307484426248) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1648386740367253582) (lf 1071934784022134798) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 47832447049751) (lf 819744752043212816) (lf 108859839004722) (lf 47832447049751)) (node (lf 8120639543) (lf 9150359763266782461976) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 8707610875103090622472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 1071938082557018132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280084) (lf 783718705078321192) (lf 135248118464628) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 1062930883167813644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 9076680872263355498518) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133315338247) (lf 3473723) (lf 7785037860) (lf 40133315338247)) (node (lf 1044936280432255142) (lf 1135017068199903304) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912455614601) (lf 891794094777704468) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 675618012786769934) (lf 15906676933) (lf 15906676933))) (node (node (lf 113811198828687) (lf 3178861) (lf 108856349179946) (lf 113811198828687)) (node (lf 3959857203) (lf 7822131135164449013776) (lf 3959857203) (lf 3959857203)) (node (lf 131405532717255) (lf 8707502788712033533960) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 8781695092272004923406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 783715955561054232) (lf 130850071887922) (lf 13745439023113)) (node (lf 16711622825) (lf 9372062965723380514840) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 891787497708077064) (lf 14564384967) (lf 14564384967)) (node (lf 68727731871803) (lf 1062930883705405460) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664234464075638292494) (lf 819749701120606252) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 8043591150937750011934) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 108856349065228) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 82471560314902) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261243017) (lf 3162439) (lf 127551134302244) (lf 110512261243017)) (node (lf 59926403964941) (lf 1080980469741125716) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033081294923) (lf 909811795781828634) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080992018976014504) (lf 747675606019506190) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 82209907429036952849055752) (lf 3539313) (lf 108859839004714) (lf 82209907429036952849055752)) (node (lf 12617973941) (lf 6641530511643681980440) (lf 12617973941) (lf 12617973941)) (node (lf 5436465225) (lf 675614714251886600) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464106941382832) (lf 675621316153491476) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969714099905612644488) (lf 774708756574732316) (lf 1071964471641882692) (lf 7969714099905612644488)) (node (lf 104466222637210) (lf 6862963500321660567580) (lf 104466222637210) (lf 104466222637210)) (node (lf 9076798002144061472918) (lf 9076689871766028861448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243728991) (lf 1044917583901655062) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8191210140627843072142) (lf 918829992434565166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 8043591158634331406380) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 107756703268876) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 1044919782924959770) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 1044919783730774042) (lf 1335435)) (node (lf 25841275035655) (lf 1144013272338382900) (lf 25841275035655) (lf 25841275035655)) (node (lf 47833655336967) (lf 8043618184630142189620) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587295) (lf 107760327360524) (lf 17114587295) (lf 17114587295))) (node (node (lf 15944059559947) (lf 3440975) (lf 1107976775717503014) (lf 15944059559947)) (node (lf 131404458745999) (lf 6198790635077291409424) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 10805526578) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 909805195020812302) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136316053) (lf 3408255) (lf 909834881834975282) (lf 117110136316053)) (node (lf 135802505322647) (lf 8855148807692109463576) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698602709) (lf 891787497707962376) (lf 14698602709) (lf 14698602709)) (node (lf 66528440148023) (lf 747678910191550484) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008776331) (lf 837759151492251678) (lf 9076870052035007725642) (lf 102815008776331)) (node (lf 12685058205) (lf 6420223629252828135454) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 78068144259084) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 1107967979624415254) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1006706695) (lf 3309867) (lf 108856349114404) (lf 1006706695)) (node (lf 57727112224777) (lf 963872585778118714) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 107756703195148) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827033) (lf 130849669234700) (lf 1827033) (lf 1827033))) (node (node (lf 43433863667727) (lf 3293535) (lf 1044926380800540710) (lf 43433863667727)) (node (lf 11879702701) (lf 7895909104260166680592) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 1044909887320064008) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735787) (lf 7453367389375915655182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256777044238889312262) (lf 927831143100301328) (lf 111058459639858) (lf 10256777044238889312262)) (node (lf 3825541145) (lf 7527055291976643887128) (lf 3825541145) (lf 3825541145)) (node (lf 14832803989) (lf 747672313121783816) (lf 14832803989) (lf 14832803989)) (node (lf 136905775456441) (lf 7453367392674450538516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230805) (lf 900812295390167080) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 8043555122140730982430) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 882787994900283404) (lf 121510733373595) (lf 121510733373595)) (node (lf 3358983) (lf 9076689879462610255894) (lf 3358983) (lf 3358983)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 1044942872669356068) (lf 40134926082057)) (node (lf 1044936280432255112) (lf 963882481382768716) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912455598217) (lf 82472029470742) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 8707538820807587446798) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927837191354318991) (lf 3342701) (lf 130849266090026) (lf 927837191354318991)) (node (lf 31339638579237) (lf 6641602564839673528336) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 666607514057605128) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 1062927585573175310) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84628054144109948558278664) (lf 900809545872900120) (lf 891820486546735172) (lf 84628054144109948558278664)) (node (lf 33539064487979) (lf 6641539521041959993372) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441649815) (lf 1071931485487251464) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255135803) (lf 1107966880381845524) (lf 8255135803) (lf 8255135803))) (node (node (lf 87421577519247) (lf 927836092177694764) (lf 87421577519247) (lf 87421577519247)) (node (lf 499745) (lf 6641602578033813061672) (lf 499745) (lf 499745)) (node (lf 14832853205) (lf 130849265975308) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 1062934181702828058) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294652502148) (lf 3293511) (lf 129750157590564) (lf 900812294652502148)) (node (lf 15839133869) (lf 981902377450422358) (lf 15839133869) (lf 15839133869)) (node (lf 1486237360290619402) (lf 107756703219745) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040943819) (lf 909805195020763150) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 3424633) (lf 1107996566926999594) (lf 114910844559497)) (node (lf 1499191) (lf 7600761203478323494936) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 8559964864919107715080) (lf 7583965261) (lf 7583965261)) (node (lf 958515) (lf 693635714260353044) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 837759151358033948) (lf 9076707920249398837318) (lf 1269787)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 8781559980984648679432) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186097745982) (lf 7231871356900223533078) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270361) (lf 981880387217866798) (lf 270361) (lf 270361)) (node (lf 42336097181701) (lf 9371756731943835041836) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054863) (lf 130849266024460) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 1107970178647670810) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1409359877) (lf 3211559) (lf 1062934182642941978) (lf 1409359877)) (node (lf 1324087980348203014) (lf 927841589735833654) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1468220762355195910) (lf 9298113888429124780108) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1056863) (lf 108859839004684) (lf 1056863) (lf 1056863))) (node (node (lf 42334217805837) (lf 3424597) (lf 8781532975879558823974) (lf 42334217805837)) (node (lf 1071961176731410574) (lf 6862873421732043227152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306155323595) (lf 1062958370958917665) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368015970476) (lf 78073110544398) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954848893111279748) (lf 3539327) (lf 107759924707378) (lf 954848893111279748)) (node (lf 1107989974287310998) (lf 6862945483724127797272) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1786068) (lf 74774575611912) (lf 1786068) (lf 1786068)) (node (lf 136905775308983) (lf 81371645427732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981871590655615114) (lf 954852741804097566) (lf 9076861061328427384936) (lf 981871590655615114)) (node (lf 16980091037) (lf 7600815249972386922526) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978123) (lf 78073512968204) (lf 67626206978123) (lf 67626206978123)) (node (lf 3227907) (lf 1062931982679687190) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3522863) (lf 7784972324) (lf 1543626759)) (node (lf 89464347790445215167578120) (lf 1135009371618508858) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135164195684672269221896) (lf 129749620105228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777873) (lf 666610812592488462) (lf 1777873) (lf 1777873))) (node (node (lf 87420906365067) (lf 3408225) (lf 1062940779310055462) (lf 87420906365067)) (node (lf 11879686313) (lf 9371648630159615164432) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 639585916293333000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191861423) (lf 882783600478027790) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118208171548823) (lf 1080953530431176720) (lf 127551134302258) (lf 118208171548823)) (node (lf 12416639157) (lf 7600869289869380583448) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573102740) (lf 909801896485928968) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153058410315055288) (lf 891794097865015316) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990879889489084564) (lf 963862690173468712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325179) (lf 7379481342685233922078) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 84664811470860) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 9076707893861119770646) (lf 3195149) (lf 3195149)))) (node (node (node (lf 84122371432581) (lf 3506497) (lf 1044943972181000228) (lf 84122371432581)) (node (lf 1342097980676988938) (lf 1135019267223158860) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 128107132035209) (lf 1062931982679547926) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 6125012664882062114830) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175854093) (lf 3309935) (lf 909834881834975274) (lf 26939175854093)) (node (lf 29140480991253) (lf 7895981161854204739600) (lf 29140480991253) (lf 29140480991253)) (node (lf 131406606491791) (lf 7305577260705321746440) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107185) (lf 1107963581578510350) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 963859940656201752) (lf 8707908145663846449220) (lf 84122774184073)) (node (lf 34638576115755) (lf 8855148809891132719132) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967038103) (lf 8560172030501967134728) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792886373586534460) (lf 7231817313704694988822) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606218076303) (lf 1080958479508570156) (lf 122606218076303) (lf 122606218076303)) (node (lf 401441) (lf 7600842279266732589100) (lf 401441) (lf 401441)) (node (lf 14832804045) (lf 882796790993436684) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 8781397861293667696666) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3457353) (lf 135248118464548) (lf 2885787659)) (node (lf 26941189316623) (lf 1144031964036055126) (lf 26941189316623) (lf 26941189316623)) (node (lf 981897982156300426) (lf 7784923169) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727060930605) (lf 747675606824828942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252850312) (lf 3539321) (lf 127551134302250) (lf 7674638256168252850312)) (node (lf 34638307680279) (lf 9297861658262689251352) (lf 34638307680279) (lf 34638307680279)) (node (lf 7583965201) (lf 9076473698983914684424) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 81367216193556) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673615371) (lf 954852741669879836) (lf 1044943972986585158) (lf 32437673615371)) (node (lf 8389107771) (lf 8855220867485170778140) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 1044909888126124040) (lf 5973385241) (lf 5973385241)) (node (lf 140204310257855) (lf 8707610882799672016918) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319065) (lf 1144009973803499566) (lf 1319065) (lf 1319065)) (node (lf 1459212463857246212) (lf 8855274919476792344620) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6375989279) (lf 107756703334412) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 909811792090644506) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 2483134469) (lf 3326247) (lf 84670583570458) (lf 2483134469)) (node (lf 100067236438178) (lf 1080963977066709046) (lf 100067236438178) (lf 100067236438178)) (node (lf 13826064583) (lf 78067540279308) (lf 13826064583) (lf 13826064583)) (node (lf 1056861) (lf 111058862293004) (lf 1056861) (lf 1056861))) (node (node (lf 1171471) (lf 3424599) (lf 8707755006783841157158) (lf 1171471)) (node (lf 3288719377) (lf 5829873768000938803216) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 17247977588) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574799) (lf 891790796242960398) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 756694357259911184) (lf 1044943972181000242) (lf 1237015)) (node (lf 1515577) (lf 7600833261072361553944) (lf 1515577) (lf 1515577)) (node (lf 64327672045637) (lf 7231871349203642138632) (lf 64327672045637) (lf 64327672045637)) (node (lf 136356019486902) (lf 891794094777843732) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1286173) (lf 1116982328389730334) (lf 1071986461471785068) (lf 1286173)) (node (lf 4228341807) (lf 6420241643651337650206) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 81367216062476) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293443) (lf 82471559774230) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 111055640870948) (lf 4764917767)) (node (lf 128104447402121) (lf 954873083104755784) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 78073983025166) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 5682272792713718054926) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3514795) (lf 1107976775718043686) (lf 113810124972175)) (node (lf 16174686377) (lf 6641539514444890226704) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 7231763262812585050120) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080995317913600174) (lf 8560199055398266290190) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117658348617879) (lf 734172511369134104) (lf 1108015258624950322) (lf 117658348617879)) (node (lf 12416622761) (lf 7527109335172172431384) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822150) (lf 74774575661064) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827377979483) (lf 9076707892761608142868) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1302559) (lf 1134999476013858856) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 6862999530218191224862) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 84670180179980) (lf 8389369947) (lf 8389369947)) (node (lf 3326221) (lf 1062931983217033238) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187370117) (lf 3195205) (lf 1062960569982205988) (lf 110511187370117)) (node (lf 26941055131685) (lf 1080977171206242382) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 882790198017556506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 7453178238191565750286) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82208726765350394861289480) (lf 3441009) (lf 1107993268392067114) (lf 82208726765350394861289480)) (node (lf 64324987297813) (lf 5829873772398985314328) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125265038) (lf 5682272789415183171592) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 6124994653782087483412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119307280507017) (lf 1134996726496591896) (lf 1044942873877610564) (lf 119307280507017)) (node (lf 67623924949035) (lf 7379454319987958022172) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804653068487) (lf 8560181037701221892104) (lf 135804653068487) (lf 135804653068487)) (node (lf 140754468700348) (lf 693636814174634006) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 7010483411371519295630) (lf 810743601377476654) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564857) (lf 7527082324569524437036) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 1071947978161569804) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 84665751126042) (lf 3326231) (lf 3326231)))) (node (node (node (lf 5033287691) (lf 3195211) (lf 91267250077734) (lf 5033287691)) (node (lf 61027123585067) (lf 1117024659922944112) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679437) (lf 3355787297) (lf 1679437) (lf 1679437)) (node (lf 1639371844329504812) (lf 8560036925811680657422) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46731190542357) (lf 3391869) (lf 129750157590570) (lf 46731190542357)) (node (lf 34638307581975) (lf 6641539518842936737816) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448465) (lf 693629112761401352) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 1062930883167944724) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404369013426366930954) (lf 1116982328255512604) (lf 1107994367904088134) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 7379535384781250838556) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1062924286635638792) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708313116862) (lf 747680009703178262) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 24741763391493) (lf 918833290969448500) (lf 24741763391493) (lf 24741763391493)) (node (lf 1026937276964864197) (lf 8855337969871575646252) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070927) (lf 130849266089996) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 84670180376602) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 141837671120900) (lf 3490079) (lf 9076689881661633511450) (lf 141837671120900)) (node (lf 1315079681447600132) (lf 1080962877555081268) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1630279) (lf 8855419034664868462636) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1071964470836232204) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624270987) (lf 3457357) (lf 1062940778772709414) (lf 13624270987)) (node (lf 131403519221903) (lf 1144052854756982908) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132458639373) (lf 10805477426) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 78068681359374) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339658901) (lf 3539325) (lf 135247850012714) (lf 99516339658901)) (node (lf 135802102669479) (lf 7822131139562495524888) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027399313) (lf 74769609555976) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 8560036929110215540756) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558603) (lf 783715955963707422) (lf 1044946172009840714) (lf 102814874558603)) (node (lf 12685107357) (lf 9298077833243826683932) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 74774978920456) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 1062931982679621654) (lf 1056881) (lf 1056881)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 1107976775717404708) (lf 10000343173)) (node (lf 57727112241189) (lf 918836589504331834) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 84664610144268) (lf 48933166964805) (lf 48933166964805)) (node (lf 663585) (lf 129750157590540) (lf 663585) (lf 663585))) (node (node (lf 25840603750411) (lf 3490139) (lf 8781559997477323096102) (lf 25840603750411)) (node (lf 3288670225) (lf 7379400270195359711248) (lf 3288670225) (lf 3288670225)) (node (lf 1062970472298815684) (lf 74770146230280) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648379043718479918) (lf 78073110609934) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10256632915856673923078) (lf 837759150552727568) (lf 1044946171204288562) (lf 10256632915856673923078)) (node (lf 3825639465) (lf 9371720692151699734552) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 8781397851398063046664) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445145505848) (lf 81371645493268) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 810740302842593320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 7600833264370896437278) (lf 8523341879) (lf 8523341879)) (node (lf 12765696388745191309338) (lf 81371645247500) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3482023) (lf 882787998524538902) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 135247849472036) (lf 22541666230281)) (node (lf 1044931881915957384) (lf 1144024267454660680) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119310502125705) (lf 81371645354004) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 7231799294908138962958) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908618) (lf 3195245) (lf 111055640870954) (lf 783713206245908618)) (node (lf 3959873587) (lf 8043492064049366286352) (lf 3959873587) (lf 3959873587)) (node (lf 113813078204559) (lf 8781289765007005958152) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184976) (lf 1044913186661007374) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 31337759301653) (lf 810737553325326360) (lf 135247850012722) (lf 31337759301653)) (node (lf 16711622809) (lf 6198817663272125448220) (lf 16711622809) (lf 16711622809)) (node (lf 16577667287) (lf 909801896485994504) (lf 16577667287) (lf 16577667287)) (node (lf 8523833435) (lf 9076870022348193775636) (lf 8523833435) (lf 8523833435))) (node (node (lf 86441664369572614550798358) (lf 837764099630121004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 7379535385880762466334) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 111055640756236) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 1107967979893473302) (lf 3375377) (lf 3375377)))) (node (node (node (lf 756688309946753156) (lf 3211591) (lf 1108013059601661988) (lf 756688309946753156)) (node (lf 59926403915789) (lf 1117009266760155220) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435877294091) (lf 1062934181702803482) (lf 43435877294091) (lf 43435877294091)) (node (lf 1117020815994978472) (lf 78068144439310) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 97316511015049) (lf 3252619) (lf 1062960569982205994) (lf 97316511015049)) (node (lf 12349513876) (lf 6862891440528599253016) (lf 12349513876) (lf 12349513876)) (node (lf 7583965263) (lf 7231799291609604079624) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 693635708891643924) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7969822190145161576596) (lf 783715955829489692) (lf 107760327753796) (lf 7969822190145161576596)) (node (lf 12752224443) (lf 7379472334386467536924) (lf 12752224443) (lf 12752224443)) (node (lf 1777753) (lf 891787501197901832) (lf 1777753) (lf 1777753)) (node (lf 69827243663455) (lf 1107967979624366102) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1318945) (lf 927837191689322542) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 8855247897879028072492) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 108856349114380) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 1062934181702877210) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 10872766596) (lf 3309861) (lf 9076843004048964386842) (lf 10872766596)) (node (lf 10846928735012546469894) (lf 837769597188259894) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 47834057990151) (lf 9297996781644673400884) (lf 47834057990151) (lf 47834057990151)) (node (lf 9371950412022486253726) (lf 1062958370958917644) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 24740957921293) (lf 3457359) (lf 91267652796454) (lf 24740957921293)) (node (lf 855780697969049742) (lf 6346364587667236257808) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100344827939109294114947084) (lf 17247977522) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 1044913185855193102) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525670533) (lf 3441023) (lf 1044942872669356082) (lf 117108525670533)) (node (lf 135801968320663) (lf 9150296712871999160344) (lf 135801968320663) (lf 135801968320663)) (node (lf 14631485652) (lf 909801896485879816) (lf 14631485652) (lf 14631485652)) (node (lf 69826975031351) (lf 81367216242708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194820747) (lf 900809546275553310) (lf 111058862637130) (lf 120407194820747)) (node (lf 16980091061) (lf 6641584558137745408030) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 1062927584632881164) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 82471559708694) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1543577607) (lf 3326251) (lf 111055640805412) (lf 1543577607)) (node (lf 57727649128457) (lf 981886984287633466) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 107760797122572) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827025) (lf 1108016358136594444) (lf 1827025) (lf 1827025))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 9076843010646034153510) (lf 81604190059559036492267526)) (node (lf 11879702697) (lf 8043483056850111528976) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556239) (lf 1062924286097981448) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090831) (lf 8707745986390446866446) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279848181766) (lf 954852740864573456) (lf 1107996566926999602) (lf 84023517546408279848181766)) (node (lf 8120639529) (lf 7822203197156533583896) (lf 8120639529) (lf 8120639529)) (node (lf 14295802005) (lf 74770146476040) (lf 14295802005) (lf 14295802005)) (node (lf 136905775325369) (lf 882786898610257940) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121508719730843) (lf 918826693899681832) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325111) (lf 8855211861385427648542) (lf 12819325111) (lf 12819325111)) (node (lf 14967070923) (lf 909809593067159564) (lf 14967070923) (lf 14967070923)) (node (lf 3178761) (lf 891795197779296278) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 1062957271447273508) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 981896879892283468) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 882787994900373526) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 8781325797102559870990) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837191354310794) (lf 3211631) (lf 7785037866) (lf 927837191354310794)) (node (lf 33538661834789) (lf 6862963493724590800912) (lf 33538661834789) (lf 33538661834789)) (node (lf 131406606491847) (lf 6124985639985762959368) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279994892218925104) (lf 1071934784425279502) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84628054252200188107210772) (lf 918823944382414872) (lf 8560199085085080240196) (lf 84628054252200188107210772)) (node (lf 33539064487963) (lf 7379409283991684235292) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415255) (lf 74774575726600) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732084845) (lf 6125012669280108625942) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 105014032031895) (lf 954857689941966892) (lf 105014032031895) (lf 105014032031895)) (node (lf 466993) (lf 8855211866882985787432) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 7784923148) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 84670180261914) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1138699) (lf 3342663) (lf 129750560243748) (lf 1138699)) (node (lf 129754989985965) (lf 1080981569252753494) (lf 129754989985965) (lf 129754989985965)) (node (lf 120410416455883) (lf 108856349065249) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723322570) (lf 1044913185855143950) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 792721505079378056) (lf 3449251) (lf 111058862293034) (lf 792721505079378056)) (node (lf 31339772796967) (lf 7895909108658213191704) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448785) (lf 8707538817509052563464) (lf 5436448785) (lf 5436448785)) (node (lf 1007735) (lf 693635714663006228) (lf 1007735) (lf 1007735))) (node (node (lf 32437673631771) (lf 900809546141335580) (lf 909835984567877702) (lf 32437673631771)) (node (lf 4094124085) (lf 7379481341585722294300) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 909801899304763400) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711701987074490430) (lf 7305658333195195957270) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270353) (lf 1080959579020197934) (lf 270353) (lf 270353)) (node (lf 46734143692805) (lf 7379535393577343860780) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604055) (lf 7784972300) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 84670582964250) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 2483101701) (lf 3227943) (lf 1071941381495046170) (lf 2483101701)) (node (lf 100617059377319) (lf 954863187500105782) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757849094) (lf 666607520298729480) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 778273) (lf 1044946171204288524) (lf 778273) (lf 778273))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 882796794214907942) (lf 80999653353768227677749252)) (node (lf 1071961176664227982) (lf 8043465042451602014224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121509793849541) (lf 1071965570347876385) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298226494919463764140) (lf 1107963581577904142) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519273109) (lf 734170311808974864) (lf 1107993268392067122) (lf 954862087519273109)) (node (lf 1107986675685179542) (lf 6641602569237720039448) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1786070) (lf 1107960283042971656) (lf 1786070) (lf 1786070)) (node (lf 140204310192311) (lf 1107966880112787476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981886983952629915) (lf 963859941058854942) (lf 9076870068527682142312) (lf 981886983952629915)) (node (lf 9298010295745849426076) (lf 7895963155152276619294) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 51133398212635) (lf 693635708220506124) (lf 51133398212635) (lf 51133398212635)) (node (lf 3252619) (lf 1071939182068645910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 135247849406500) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 1144016570873266234) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527523827993837576) (lf 693632416597884942) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9445732885817342951584) (lf 666610813532012558) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96216999387275) (lf 3440993) (lf 1071947978564812838) (lf 96216999387275)) (node (lf 11879686289) (lf 6198817656675055681552) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 6124958618387998687240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773255855) (lf 8560181040999756775438) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782161559) (lf 1116982327450206224) (lf 1108013059601662002) (lf 118209782161559)) (node (lf 12416639145) (lf 7896017195049270280216) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1044909887320309768) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 9076689878363098628116) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615939732) (lf 981877088682983464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292335) (lf 7527055295275178770462) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 84665214124044) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 909809596288811030) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 1062958370958917668) (lf 92918464454789)) (node (lf 1342104577746755594) (lf 1144026466477916236) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 128107668906121) (lf 84664811528218) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 693632410759413774) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898509) (lf 3342703) (lf 1062957271447273514) (lf 44531361898509)) (node (lf 64324987412517) (lf 8043555114444149587984) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 8559955857719852957704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 78073513803790) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094462613) (lf 981874339165716504) (lf 8781695121958818873412) (lf 101715094462613)) (node (lf 34638576050203) (lf 9150296715071022415900) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650887) (lf 8707745983091911983112) (lf 16577650887) (lf 16577650887)) (node (lf 139104127525053) (lf 7305604289999667413014) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592731) (lf 1116987276527599660) (lf 122608365592731) (lf 122608365592731)) (node (lf 1056817) (lf 6715425585324827770924) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 909818389160312844) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 747682208323780634) (lf 3211543) (lf 3211543)))) (node (node (node (lf 5033271307) (lf 3490121) (lf 91262820892710) (lf 5033271307)) (node (lf 34637770743847) (lf 1117012565295038554) (lf 34637770743847) (lf 34637770743847)) (node (lf 1053955576194228362) (lf 8187576353) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129722466349) (lf 7231871352502177021966) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 936845490254913672) (lf 3187075) (lf 1108013059601661994) (lf 936845490254913672)) (node (lf 30239992635415) (lf 6198817661073102192664) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448525) (lf 675614719083724808) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 891794094777729044) (lf 8121131061) (lf 8121131061))) (node (node (lf 50031738740763) (lf 963859940924637212) (lf 9076843028238220197958) (lf 50031738740763)) (node (lf 4094074925) (lf 9371729701549977747484) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 9076842994153359736840) (lf 8120901705) (lf 8120901705)) (node (lf 1153061708850118878) (lf 8781397859094644441110) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1319057) (lf 819754099167117364) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 7527172396562072010796) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 108856349179916) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 1044919782925025306) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 4630618117) (lf 3408169) (lf 1107970178916728858) (lf 4630618117)) (node (lf 1384489) (lf 1116992774085738550) (lf 1384489) (lf 1384489)) (node (lf 14362935495) (lf 81366075211788) (lf 14362935495) (lf 14362935495)) (node (lf 761889) (lf 1062977062656868364) (lf 761889) (lf 761889))) (node (node (lf 25839664226311) (lf 3473751) (lf 8781541983078813581350) (lf 25839664226311)) (node (lf 7583703087) (lf 6198808649475800924176) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 639585914816921608) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 909805195020877838) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 774708755769425936) (lf 1071965570347876402) (lf 30238650343447)) (node (lf 3825655861) (lf 7822194189957278826520) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 7305658325498614562824) (lf 64327135043605) (lf 64327135043605)) (node (lf 139654554370230) (lf 909808493555761172) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 15944730714125) (lf 1134996726899245086) (lf 129750560309356) (lf 15944730714125)) (node (lf 4228341791) (lf 6641602572536254922782) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185290) (lf 882786895388639244) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3227961) (lf 127550328553508) (lf 4765048839)) (node (lf 128104984289417) (lf 963880282359513160) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 882783596853862414) (lf 128106595147973) (lf 128106595147973)) (node (lf 15705342114) (lf 675618011847245838) (lf 15705342114) (lf 15705342114))) (node (node (lf 113811198713999) (lf 3539297) (lf 91267653337126) (lf 113811198713999)) (node (lf 16174686353) (lf 6862900443329807499280) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967751) (lf 7305550239107557474312) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788145326) (lf 8707773007988211138574) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117659959230615) (lf 734173610880778264) (lf 129750560243762) (lf 117659959230615)) (node (lf 12416622745) (lf 7600896311467144855576) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656798742) (lf 1107960283043020808) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827377979451) (lf 909808496777183252) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 17044242358287) (lf 1144006675268616232) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 7379508364282998194206) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 84670582833164) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 9076870023447705403414) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 111058459639844) (lf 92919001391241)) (node (lf 33538124898341) (lf 1135020366734786638) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 891797393312587802) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 8781343811501069385742) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907356971112272592904) (lf 3457393) (lf 107760327360554) (lf 82209907356971112272592904)) (node (lf 93091568025198314593337364) (lf 6198808653873847435288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092016033906830) (lf 675614713312362504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789224625) (lf 675621311321653268) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094446217) (lf 1144003925751349272) (lf 1062957271984472132) (lf 101715094446217)) (node (lf 67623924949019) (lf 7600815248872875294748) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976533143) (lf 8707754990291166740488) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060608667254972) (lf 747680004066017302) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8191075032088930599054) (lf 819750800632234030) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564849) (lf 7600869300864496861228) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 91267250044940) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 882790193923702810) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2885902347) (lf 3244363) (lf 882796790993535014) (lf 2885902347)) (node (lf 61026049810447) (lf 1135039058432458864) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 7784972321) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441399271468) (lf 8781397854696597929998) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46732801155093) (lf 3416479) (lf 129750560243754) (lf 46732801155093)) (node (lf 65425170161703) (lf 6862900447727854010392) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432137) (lf 7305604282303086018568) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 81371645378580) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10404369013426501148682) (lf 1134996726765027356) (lf 108859839381574) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 7600896313666168111132) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1062924287038291976) (lf 14564384969) (lf 14564384969)) (node (lf 9445881518900173848766) (lf 82466727870486) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 29139809902597) (lf 927840490224205876) (lf 29139809902597) (lf 29139809902597)) (node (lf 954875284611965060) (lf 9150485875051465343020) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587355) (lf 7785037836) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 1107970178647736346) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1138821) (lf 3522847) (lf 891797396802551834) (lf 1138821)) (node (lf 1368103) (lf 1116991674574110772) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9298276000423524368428) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 107759924707340) (lf 17114587343) (lf 17114587343))) (node (node (lf 13624369291) (lf 3539277) (lf 1071947978161668134) (lf 13624369291)) (node (lf 105015105872015) (lf 5756068777307456864272) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 17247928370) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 882783596853936142) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525703317) (lf 3359103) (lf 8188231722) (lf 117108525703317)) (node (lf 135802102669463) (lf 7895918115857467949080) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948497) (lf 74770146426888) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 747678909788897300) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407060603019) (lf 810737553727979550) (lf 1062960570519355466) (lf 120407060603019)) (node (lf 16980091067) (lf 9298113862040845713436) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 78067741605900) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 1071939182068580374) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 91267652698148) (lf 13221568645)) (node (lf 57727649128487) (lf 927843788759089210) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 2416189452) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 1108015258624950284) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789794827) (lf 3539291) (lf 8707908129171172032550) (lf 43432789794827)) (node (lf 7583703081) (lf 7526974222785304559632) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 882780298318807048) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541343790) (lf 1107963581577969678) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10256777031044749778950) (lf 900809545336029200) (lf 1062960569982206002) (lf 10256777031044749778950)) (node (lf 3825639449) (lf 6862972505321892069400) (lf 3825639449) (lf 3825639449)) (node (lf 14564368533) (lf 747672312719130632) (lf 14564368533) (lf 14564368533)) (node (lf 113643749955257345633878072) (lf 1107966880112853012) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736230924) (lf 819747502097350696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 7822194193255813709854) (lf 4228243487) (lf 4228243487)) (node (lf 14832853195) (lf 81372047900684) (lf 14832853195) (lf 14832853195)) (node (lf 3514795) (lf 8560181045397803286550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 3522875) (lf 8187691044) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 927853684363739212) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 81372518449172) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 7305586271203111387150) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394321764490) (lf 3244397) (lf 127550328553514) (lf 927828394321764490)) (node (lf 1378133375436881971) (lf 8855148803294062952464) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131406606491851) (lf 639585921662042120) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991999184944) (lf 8781713106670514438158) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 48932092846101) (lf 819744752580083736) (lf 8188231730) (lf 48932092846101)) (node (lf 9150418326558640242840) (lf 6346391615862070296604) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384919) (lf 1044909887320375304) (lf 14564384919) (lf 14564384919)) (node (lf 8523833403) (lf 1107966880113393684) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550798350) (lf 900814494413422636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516129) (lf 7527109338470707314718) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 127550328438796) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 84665214205978) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900803498022609028) (lf 3227975) (lf 127551536955428) (lf 900803498022609028)) (node (lf 12617908397) (lf 1135023665269669972) (lf 12617908397) (lf 12617908397)) (node (lf 1486230763086635018) (lf 91262015537185) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040960235) (lf 78068681310222) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 3375481) (lf 1071967769371164714) (lf 114908697059465)) (node (lf 12617949332) (lf 7379400274593406222360) (lf 12617949332) (lf 12617949332)) (node (lf 5436465169) (lf 7305586267904576503816) (lf 5436465169) (lf 5436465169)) (node (lf 974965) (lf 693635709294297108) (lf 974965) (lf 974965))) (node (node (lf 7969822190145161576584) (lf 810737553593761820) (lf 1107993268660912196) (lf 7969822190145161576584)) (node (lf 12617998490) (lf 7600833263271384809500) (lf 12617998490) (lf 12617998490)) (node (lf 5973401685) (lf 8560199052099731406856) (lf 5973401685) (lf 5973401685)) (node (lf 69826975227999) (lf 82471559659542) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270367) (lf 954858789453594670) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 9150395803058917769260) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 111055640805388) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 1071941381091835930) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1044919784133427226) (lf 1089541)) (node (lf 1324083581899038726) (lf 900819991971561526) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12027664488512367419398) (lf 8855355999663247949896) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778333) (lf 108859436351500) (lf 778333) (lf 778333))) (node (node (lf 42333143965709) (lf 3539279) (lf 7453367402570055188518) (lf 42333143965709)) (node (lf 1071961176731410598) (lf 6420151563962208682000) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100344827939109294114897932) (lf 909835981346619425) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167084) (lf 1062927584633110542) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136348821) (lf 3473791) (lf 1062957271447273522) (lf 117110136348821)) (node (lf 855785096552431766) (lf 9297870665461944008728) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14631485652) (lf 1044909887320260616) (lf 14631485652) (lf 14631485652)) (node (lf 140204444672215) (lf 909808493555695636) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073901723) (lf 918823944785068062) (lf 8781713156148537688168) (lf 120409073901723)) (node (lf 12684992669) (lf 6862945487022662680606) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 1071934784021839884) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3162371) (lf 891795194289471510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 127550328487972) (lf 2617319431)) (node (lf 89462576903014139050622984) (lf 1080966176089964602) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259986953) (lf 108856349040652) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 135247850012684) (lf 1810649) (lf 1810649))) (node (node (lf 81605370723237347941498886) (lf 3342687) (lf 1044926381203193894) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 8855139796094808195088) (lf 11879702673) (lf 11879702673)) (node (lf 61029271330887) (lf 74774575415304) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735759) (lf 8781532962685419290638) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256777044239291965446) (lf 963859940119330832) (lf 111058862293042) (lf 10256777044239291965446)) (node (lf 8120639513) (lf 6715425574329711493144) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 882780298319052808) (lf 119311307415701) (lf 119311307415701)) (node (lf 136904835801273) (lf 9076680871163843870740) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121508719730837) (lf 927833893154439208) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325103) (lf 9297933719155262193694) (lf 12819325103) (lf 12819325103)) (node (lf 14967070875) (lf 1062931982679457804) (lf 14967070875) (lf 14967070875)) (node (lf 3293449) (lf 8707773012386257649686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 107759924707364) (lf 79791760605864921497911300)) (node (lf 32438613270539) (lf 1080976071694614604) (lf 32438613270539) (lf 32438613270539)) (node (lf 119310502109321) (lf 882787998994300950) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621357445551554600) (lf 9076473702282449567758) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1187857) (lf 3244399) (lf 135247849472042) (lf 1187857)) (node (lf 33538661834773) (lf 7379472327789397770256) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609439662223) (lf 666607514997129224) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107241) (lf 9076870019049658892302) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210760) (lf 927831143637172248) (lf 909834884653596740) (lf 84628054252200188107210760)) (node (lf 67624059232307) (lf 7600770212876601507868) (lf 67624059232307) (lf 67624059232307)) (node (lf 14967038151) (lf 1107960283043086344) (lf 14967038151) (lf 14967038151)) (node (lf 114852675792889672658288700) (lf 693636808805924886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076311) (lf 963864889196724268) (lf 122606218076311) (lf 122606218076311)) (node (lf 466977) (lf 7896107275837910876200) (lf 466977) (lf 466977)) (node (lf 16980353243) (lf 135247849357324) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 84670582915098) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006739467) (lf 3408201) (lf 1108016358136594468) (lf 1006739467)) (node (lf 15839232173) (lf 1117010366271782998) (lf 15839232173) (lf 15839232173)) (node (lf 129206375243915) (lf 111055640756257) (lf 129206375243915) (lf 129206375243915)) (node (lf 1941613) (lf 1062927584633061390) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233928) (lf 3473785) (lf 1062977062656868394) (lf 936836693155233928)) (node (lf 65424767508519) (lf 8043483061248158040088) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 8781325793804024987656) (lf 7583965257) (lf 7583965257)) (node (lf 974899) (lf 747678904554389524) (lf 974899) (lf 974899))) (node (node (lf 50029859676187) (lf 918823944650850332) (lf 8707908146763358076998) (lf 50029859676187)) (node (lf 4094124077) (lf 7600842270470639566876) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 8707908112678497615880) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388959) (lf 7453232285785140805654) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319071) (lf 1116988376039227438) (lf 1319071) (lf 1319071)) (node (lf 1459208065542299652) (lf 7527109346167288709164) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054815) (lf 135247849406476) (lf 6376054815) (lf 6376054815)) (node (lf 3293467) (lf 882790193923768346) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 4630585349) (lf 3260711) (lf 9076870025646728658970) (lf 4630585349)) (node (lf 95668787273890) (lf 963870386754863158) (lf 95668787273890) (lf 95668787273890)) (node (lf 117661570236615) (lf 74769206878216) (lf 117661570236615) (lf 117661570236615)) (node (lf 761945) (lf 1062960569982205964) (lf 761945) (lf 761945))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 7453376409769309945894) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9297843639466133225488) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 111058459639841) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 78073513197582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087250813060) (lf 734172510832263184) (lf 107760327360562) (lf 954862087250813060)) (node (lf 9076653869361651826838) (lf 7379472332187444281368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 74774978265096) (lf 1744981) (lf 1744981)) (node (lf 139654621749462) (lf 81372048080916) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 981886983818403978) (lf 981874339568369694) (lf 127551537053800) (lf 981886983818403978)) (node (lf 1564735) (lf 8043537107742221467678) (lf 1564735) (lf 1564735)) (node (lf 67626341195851) (lf 81366276538380) (lf 67626341195851) (lf 67626341195851)) (node (lf 3260675) (lf 82471157121046) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 8187625508) (lf 4764852231)) (node (lf 89464347826477860678565896) (lf 918844286085726280) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 78067741761550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925349) (lf 8781316789903305113614) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431691) (lf 3473761) (lf 9076870032243798425638) (lf 113809185431691)) (node (lf 16174686381) (lf 6346391609265000529936) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 639585916695986184) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788374734) (lf 8781541969884674048014) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 118209782210711) (lf 1134996725959720976) (lf 127551536955442) (lf 118209782210711)) (node (lf 12416639129) (lf 7896026202248525037592) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254295) (lf 1062924286098227208) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058409375531192) (lf 891794098267668500) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 990895282853224602) (lf 1080956280485314600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292319) (lf 7822203200455068467230) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 84665750994956) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 1044917584707518486) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 108859436351524) (lf 110510650499205)) (node (lf 1342104577880973322) (lf 963883580894396494) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8560262142083443769540) (lf 84671052791834) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 693632411296284686) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175837705) (lf 3375473) (lf 1071964470836232234) (lf 26939175837705)) (node (lf 64324987412501) (lf 8855211853688846254096) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 666607519426314248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191877809) (lf 1107963581846962190) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280507029) (lf 1080953530968047640) (lf 1044942873474957380) (lf 119307280507029)) (node (lf 67624193450027) (lf 9371657643955939688476) (lf 67624193450027) (lf 67624193450027)) (node (lf 14430036119) (lf 8781532959386884407304) (lf 14430036119) (lf 14430036119)) (node (lf 140754468831452) (lf 7453178242589612261398) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 105014031999119) (lf 1135001675037114412) (lf 105014031999119) (lf 105014031999119)) (node (lf 96718788214909369626001440) (lf 6862999537914772619308) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1044926379994693644) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 9076545766473557393434) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1812062219) (lf 3539273) (lf 882796790993469478) (lf 1812062219)) (node (lf 25841409253391) (lf 1135026963804553306) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053962173263995018) (lf 882796790993436705) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 68726792233005) (lf 7305658328797149446158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3219847) (lf 127551536955434) (lf 1220629)) (node (lf 65424633258023) (lf 6346391613663047041048) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 6125012661583527231496) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 909808493555646484) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404224882845128286218) (lf 981874339434151964) (lf 1062958371496099910) (lf 10404224882845128286218)) (node (lf 4094074909) (lf 6862999529118679597084) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 1044909888528777224) (lf 5973286937) (lf 5973286937)) (node (lf 1153061708850118846) (lf 747680009300525078) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1368227) (lf 837768497676632116) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 7896107278036934131756) (lf 125908377247941) (lf 125908377247941)) (node (lf 105785658223678075989245982) (lf 111055640870924) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473693) (lf 1062934181702942746) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 2483200005) (lf 3424553) (lf 91262820859940) (lf 2483200005)) (node (lf 26940786663461) (lf 1135007172595253302) (lf 26940786663461) (lf 26940786663461)) (node (lf 14362984647) (lf 81372517662732) (lf 14362984647) (lf 14362984647)) (node (lf 729169) (lf 127551134302220) (lf 729169) (lf 729169))) (node (node (lf 25840603766799) (lf 3539287) (lf 9076689888258703278118) (lf 25840603766799)) (node (lf 3288703017) (lf 6346382602065745772560) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 666607512983797768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 1044913185855258638) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 783715955024183312) (lf 108859436351538) (lf 47830836387863)) (node (lf 3825655849) (lf 7895981166252251250712) (lf 3825655849) (lf 3825655849)) (node (lf 12544200349672429617172) (lf 7453232278088559411208) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2039929) (lf 1044916484390141972) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 1144003926154002462) (lf 130850071937134) (lf 85835946946058649289785356)) (node (lf 8523341883) (lf 6862963501421172195358) (lf 8523341883) (lf 8523341883)) (node (lf 12765570287955624935450) (lf 909808493555515404) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326211) (lf 7453367393773962166294) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79187223900077411688054791) (lf 3359035) (lf 129749620244516) (lf 79187223900077411688054791)) (node (lf 128105521160329) (lf 1080973872671359048) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 891790796242821134) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709733) (lf 6124994650483552600078) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911371) (lf 3178857) (lf 1107976775986495526) (lf 96217938911371)) (node (lf 32439284441139) (lf 7379409277394614468624) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858267791) (lf 7453124191697502322696) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696787118) (lf 8781559984283183562766) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117659959279767) (lf 756694357796782104) (lf 130849669234738) (lf 117659959279767)) (node (lf 16711622837) (lf 7822257240352062128152) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856315822102) (lf 74774978314248) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8389615707) (lf 1044916485195890708) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915343) (lf 783720904101576748) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 7600869293167915466782) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 3355738124) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1071939182874443798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187435657) (lf 3293509) (lf 1062977062656868388) (lf 110511187435657)) (node (lf 24741897609229) (lf 1144027565989544014) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 891797397272313882) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621449416) (lf 9076491716680959082510) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 1062958370958917674) (lf 82209907429036952849072140)) (node (lf 93091568025198314593222676) (lf 6346382606463792283672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 6124994647185017716744) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014896) (lf 675621315750838292) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119307280490633) (lf 734173611149213724) (lf 1062957272387125316) (lf 119307280490633)) (node (lf 67623924883483) (lf 7895963154052764991516) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804653068439) (lf 8781541966586139164680) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 82466727821334) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 837765199141748782) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 7822230229749414133804) (lf 1548473) (lf 1548473)) (node (lf 9298154428528259072156) (lf 1107976775717404684) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3408153) (lf 891797393312661530) (lf 3408153) (lf 3408153)))) (node (node (node (lf 5033385995) (lf 3293515) (lf 891803990382493734) (lf 5033385995)) (node (lf 61026049777679) (lf 1144046257687216240) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 8658042922) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 747675611254013966) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801187861) (lf 3441021) (lf 130849669234730) (lf 46732801187861)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948557) (lf 8559982879317617229832) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 1107966880112738324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87421711769739) (lf 1144003926019784732) (lf 1107994368172539974) (lf 87421711769739)) (node (lf 8389107741) (lf 7896044218846057807900) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 1071931485890396168) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 882787994900447254) (lf 1056895) (lf 1056895))) (node (node (lf 29140078338053) (lf 954862087988478004) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026932878649892996) (lf 8043708252224643252268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967070879) (lf 135247849472012) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 84670583029786) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1335429) (lf 3178789) (lf 909811795312066586) (lf 1335429)) (node (lf 30239724216359) (lf 1135006073083625524) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435608825863) (lf 7896026217641687826484) (lf 43435608825863) (lf 43435608825863)) (node (lf 14966972575) (lf 1107993268392067084) (lf 14966972575) (lf 14966972575))) (node (node (lf 111061010333835) (lf 3359055) (lf 91267250143270) (lf 111061010333835)) (node (lf 131403384938639) (lf 5829855753602429288464) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 8187691041) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 891790796242894862) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 3383707) (lf 891820483057057842) (lf 117108257235077)) (node (lf 135802505322663) (lf 8043492068447412797464) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855378520966094717072) (lf 882780298319003656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 9076545763175022510100) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 819744752982736926) (lf 1071967769774112842) (lf 120409073885339)) (node (lf 12685058221) (lf 6346436652957855711262) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 747675606019325964) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 82471157055510) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 3355787300) (lf 13221666949)) (node (lf 57727112241161) (lf 954865386523361338) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8657453068) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 129750560243724) (lf 1827037) (lf 1827037))) (node (node (lf 43433863536651) (lf 3162463) (lf 8781695105466144456742) (lf 43433863536651)) (node (lf 7583703057) (lf 7600761199080276983824) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 891787497707765768) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740299874350) (lf 78073513263118) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10256777044239291973655) (lf 918823943845543952) (lf 1071967769371164722) (lf 10256777044239291973655)) (node (lf 8120639541) (lf 7379481339386699038744) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 9076545756577952743432) (lf 14832804037) (lf 14832804037)) (node (lf 136905775456473) (lf 81372048146452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914386186389) (lf 837761900606865448) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 82466727706636) (lf 14832853147) (lf 14832853147)) (node (lf 3547567) (lf 8707754997987748134934) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 909834881834975268) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 954875282128011340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 82465788272662) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 7453160223793056235534) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837190414786698) (lf 3309933) (lf 129749620244522) (lf 927837190414786698)) (node (lf 1482805) (lf 9297870661063897497616) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 639585922064695304) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991998988336) (lf 1062927585170522126) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84626873552489231146975240) (lf 837759151089598488) (lf 135248118464562) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 6420178592157042720796) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1062924286098292744) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 81372048687124) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 918828892922937388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499761) (lf 7822257243650597011486) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 129749620129804) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 84665751076890) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294115631236) (lf 3260743) (lf 1071986461069115428) (lf 900812294115631236)) (node (lf 129754989985965) (lf 1144030864524427348) (lf 129754989985965) (lf 129754989985965)) (node (lf 1486237360156401674) (lf 3355738145) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15906726091) (lf 891790796242845710) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559503) (lf 3408249) (lf 111058459639850) (lf 114910844559503)) (node (lf 103366442524820) (lf 7526974227183351070744) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436448841) (lf 7453160220494521352200) (lf 5436448841) (lf 5436448841)) (node (lf 1007733) (lf 693635709831168020) (lf 1007733) (lf 1007733))) (node (node (lf 7969822190145161560200) (lf 819744752848519196) (lf 8560199086184591867974) (lf 7969822190145161560200)) (node (lf 12752216218) (lf 7895981168451274506268) (lf 12752216218) (lf 12752216218)) (node (lf 5973401673) (lf 8707773004689676255240) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711704186634616894) (lf 747680004871340054) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270365) (lf 963865988708352046) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 129749620178956) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 84670180311066) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 872488965) (lf 3162407) (lf 1062934182240288794) (lf 872488965)) (node (lf 1324087979945549830) (lf 918834390481076278) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1468216364308684806) (lf 9298077857433082495048) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778329) (lf 1107994367903711244) (lf 778329) (lf 778329))) (node (node (lf 42334217707533) (lf 3391829) (lf 8560172046994641551398) (lf 42334217707533)) (node (lf 1071953480082833550) (lf 6641512492847125954576) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912724082885) (lf 1044943972181000225) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 1071934784022069262) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733705035423876) (lf 3506559) (lf 1071964470836232242) (lf 810733705035423876)) (node (lf 1107989974287311014) (lf 9371657641756916432920) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1753300) (lf 1071931485487136776) (lf 1753300) (lf 1753300)) (node (lf 140204444672183) (lf 1044916484390076436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 837756402579759242) (lf 927831144039825438) (lf 1062977063193772136) (lf 837756402579759242)) (node (lf 16980091053) (lf 7379454321087469649950) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1107963581577674764) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 909809593067388950) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 130849266024484) (lf 4764803079)) (node (lf 89464347826477860678582308) (lf 1116994973108994106) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259970569) (lf 127550328414220) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 8188231692) (lf 1810641) (lf 1810641))) (node (node (lf 81605370723245044522893318) (lf 3375457) (lf 8781713119864653971494) (lf 81605370723245044522893318)) (node (lf 16174686383) (lf 9150287701274697891856) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 5534662808028219293704) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 9076680867865308987406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985504407) (lf 981874338628845584) (lf 1071984262045827122) (lf 100615985504407)) (node (lf 94300641405253634983526424) (lf 6862999526919656341528) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 121510330671253) (lf 891787497708011528) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315186392) (lf 882786899012911124) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 846764701413228692) (lf 954855490918711336) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819325087) (lf 6641611579735509680158) (lf 12819325087) (lf 12819325087)) (node (lf 14698504347) (lf 1107967979624251404) (lf 14698504347) (lf 14698504347)) (node (lf 3178765) (lf 909809595886157846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869319544422404) (lf 3473729) (lf 107760327360548) (lf 79791760605869319544422404)) (node (lf 10994520702001000833034) (lf 1117004868713644108) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128106595131529) (lf 909809593067249686) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598065704) (lf 675618017618608142) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 9346855575561) (lf 3285391) (lf 8187691050) (lf 9346855575561)) (node (lf 64325524299827) (lf 7527046280379342618640) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532684431) (lf 7231790284410349322248) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107217) (lf 1071934784827932686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054252200188107194376) (lf 954852741401444376) (lf 909834885056249924) (lf 84628054252200188107194376)) (node (lf 67624059232299) (lf 7895918118056491204636) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577716439) (lf 74774978379784) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792889672121417788) (lf 693636809342795798) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014032031887) (lf 981879287706239020) (lf 105014032031887) (lf 105014032031887)) (node (lf 1056825) (lf 6641611587432091074604) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 8187576332) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 747682203894595610) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1812045835) (lf 3424585) (lf 8188231716) (lf 1812045835)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 1053962173398221003) (lf 129749620129825) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930637) (lf 1071934784022020110) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936845490254913678) (lf 3506553) (lf 1071984262045827114) (lf 936845490254913678)) (node (lf 34638307680295) (lf 8855139800492854706200) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436416017) (lf 675614718681071624) (lf 5436416017) (lf 5436416017)) (node (lf 1007667) (lf 81366679322644) (lf 1007667) (lf 1007667))) (node (node (lf 50031738724379) (lf 927831143905607708) (lf 8781695123058330501190) (lf 50031738724379)) (node (lf 4094124061) (lf 7895990175650529263644) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 8781695088973470040072) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388927) (lf 8560036930209727168534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319069) (lf 1135002774548742190) (lf 1319069) (lf 1319069)) (node (lf 1459212463588810756) (lf 8043618180232095678508) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604047) (lf 8187625484) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 891797393312727066) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1409392645) (lf 3309863) (lf 1071941381897699354) (lf 1409392645)) (node (lf 100066833784994) (lf 981884785264377910) (lf 100066833784994) (lf 100066833784994)) (node (lf 117661570236615) (lf 74775448141832) (lf 117661570236615) (lf 117661570236615)) (node (lf 761937) (lf 111058459639820) (lf 761937) (lf 761937))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 8560181054193896308774) (lf 81000834017453136196747268)) (node (lf 3288719401) (lf 9371630615761105649680) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629963) (lf 10805526644) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 882783596854001678) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248516) (lf 734173610343907344) (lf 909835981346619442) (lf 954862087519248516)) (node (lf 1107989974220062870) (lf 7527046284777389129752) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972254741) (lf 747672308289945608) (lf 48933972254741) (lf 48933972254741)) (node (lf 139654621749430) (lf 882786895388885012) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 981886983952621706) (lf 1080953531370700830) (lf 1108013059870212200) (lf 981886983952621706)) (node (lf 4228341815) (lf 9297915704756752678942) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 747678904554258444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 1107967979624480790) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 108856349179940) (lf 2617434119)) (node (lf 97318121824393) (lf 927851485340483656) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 78068681285646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876131) (lf 666610817961197582) (lf 1876131) (lf 1876131))) (node (node (lf 96217938927759) (lf 3490145) (lf 1071947978967466022) (lf 96217938927759)) (node (lf 11879653521) (lf 6420178585559972954128) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967755) (lf 639585917232857096) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788374702) (lf 9076689875064563744782) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 100066162573463) (lf 1144003925214478352) (lf 129750157590578) (lf 100066162573463)) (node (lf 16711622839) (lf 7379535382582227583000) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 1071931485487185928) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523849851) (lf 909808496374530068) (lf 8523849851) (lf 8523849851))) (node (node (lf 990895282853224596) (lf 1116985077504344104) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325175) (lf 6715425577628246376478) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1062934181702746124) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 9076843001849941131286) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001325701) (lf 3178821) (lf 1107994367903711268) (lf 92919001325701)) (node (lf 1417261) (lf 981897979403911246) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 882790193923629082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 7305604285601620901902) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361882121) (lf 3408241) (lf 107759924707370) (lf 44531361882121)) (node (lf 64325524299813) (lf 9150359758868735950864) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781587041621250719886) (lf 666607519828967432) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856721) (lf 675621310382129172) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462601) (lf 1116982327987077144) (lf 9076843027138708570180) (lf 101715094462601)) (node (lf 32439015923739) (lf 6420223628153316507676) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577650839) (lf 882780301943144456) (lf 16577650839) (lf 16577650839)) (node (lf 140754468831420) (lf 9076491721079005593622) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 122606218043535) (lf 1144008874291871788) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1062940778772611084) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 747682208726433818) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2885804043) (lf 3162443) (lf 909818389160345638) (lf 2885804043)) (node (lf 61026049810471) (lf 1144034163059310682) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053962173398212746) (lf 891803990382395425) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1639378441600868396) (lf 7453232281387094294542) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 29139004497941) (lf 3375485) (lf 1071986461069115434) (lf 29139004497941)) (node (lf 65424633258007) (lf 6420178589958019465240) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948559) (lf 693629112224530440) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 1044916484390027284) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404368998033204142090) (lf 1080953531236483100) (lf 9076870049835984470086) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 8043591149838238384156) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 8781713103371979554824) (lf 8120901657) (lf 8120901657)) (node (lf 1153061708849987774) (lf 9076545764274534137878) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 29140078370853) (lf 900818892459933748) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 8043681230626878980140) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 129749620244492) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 1071941381091901466) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 4630683653) (lf 3457321) (lf 882796790993436708) (lf 4630683653)) (node (lf 31338833174565) (lf 1144014371850010678) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 82465586855948) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 1108013059601661964) (lf 1056857) (lf 1056857))) (node (node (lf 43432789811215) (lf 3359067) (lf 891803993872318502) (lf 43432789811215)) (node (lf 3288702993) (lf 6420169578360718196752) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989769924) (lf 74769206706184) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438094895) (lf 1062927584633176078) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447000599) (lf 810737552788455440) (lf 1107994367903711282) (lf 47832447000599)) (node (lf 3825655833) (lf 8043555118842196099096) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230484) (lf 8560036922513145774088) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955258445950943320) (lf 1062930883168059412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127537679366701088780) (lf 774711505823563816) (lf 1108016358405095534) (lf 85837127537679366701088780)) (node (lf 4228309039) (lf 7379472335485979164702) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770185242) (lf 1044916484389896204) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3350935) (lf 8560172038198548529174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3391803) (lf 130849266090020) (lf 1122313)) (node (lf 828759099802173576) (lf 1117002669690388552) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128107132035271) (lf 81366276644884) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 675618012249899022) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955787) (lf 3309929) (lf 107756703334442) (lf 113810124955787)) (node (lf 3691421747) (lf 7526983229984559317008) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 8559928836122088685576) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 8707908115977032499214) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 774708756306296856) (lf 1108016358136594482) (lf 1253401)) (node (lf 12416524441) (lf 7896044216647034552344) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215052822) (lf 882780298319118344) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 1044916485598543892) (lf 8389615675) (lf 8389615675))) (node (node (lf 86440483642843358226989070) (lf 810742501865848876) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9371806279240076607646) (lf 7896017198347805163550) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369941) (lf 107756703219724) (lf 8389369941) (lf 8389369941)) (node (lf 3260687) (lf 1107967979625021462) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110512261177481) (lf 3342661) (lf 1071984262045827108) (lf 110512261177481)) (node (lf 59926403964965) (lf 963886879429279828) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 909811792090505242) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449384) (lf 693632416128122894) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 82209907429036952849072136) (lf 3506545) (lf 1071965570347876394) (lf 82209907429036952849072136)) (node (lf 103366442524820) (lf 6420169582758764707864) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436465229) (lf 675614713715015688) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107209818288) (lf 9076473705580984451092) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6789122479188201341064) (lf 756694358065217564) (lf 1071964471239229508) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 6641602571436743295004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116066455) (lf 891787500795248648) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243729007) (lf 909809593067274262) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843104910) (lf 900815593925050414) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 7896017206044386557996) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 3355787276) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 909811792090578970) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033517067) (lf 3342667) (lf 909818389160411174) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 1135043456478969976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688525) (lf 108856349179937) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104127639757) (lf 9076545759876487626766) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981046451145187332) (lf 3473789) (lf 1108016358136594474) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 7526983234382605828120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432081) (lf 693629117593239560) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 81372048031764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008792731) (lf 756694358199435294) (lf 8707908148962381332554) (lf 102815008792731)) (node (lf 12685107381) (lf 8855274910680699322396) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 9076870015751124008968) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 891795194289405974) (lf 1056893) (lf 1056893))) (node (node (lf 1315075283132653572) (lf 963869287243235380) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1026937276696404100) (lf 9150539918246993887276) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14967038159) (lf 8187691020) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 882790197547794458) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p42592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141415d80f088b31164318845aa65b0e443ad47fb804606c21e3c1c50ff6241c3e187ef01ba0f1c0d1532b89f6172c31946c98f061b22994c1f102620782993c50301dd4c9614d86c6a647174c3ac41b783de06da990c37d0e9d4c7e95d87daa563009431f92b0a63b04cc19a92fca63719041fe53198c82100298bc6270c56128298ac57b0bfe13d431953138cca1af2988c6550cae019a987c3e709ce1232960c6252582071a986c1730e820af47fe530b8ada0f9c21852bf83ce0dbc0b781a0900b070c2cf92bf10094c262b5811d02954c1e0f5808d0b8a0692982c1e706f2022c0d253038efe16fc3808750a6030b4c16c8f18a5ff0cb42bb87c98c4a1f240a552fd8afe058a97dc273241d4be640c820ea5ef009c00552f587f60ffc32084a08f9b1f3442a8874a5e7237c3e5c8b90f954bc615384f101b912262db8488a593171c96492e90ea14bbe012843d07f94bb60f4832d0aee052c9698724a5d7171c1be875103424ba648087f791721fda3d3c7a710094b9e323832b102b205436552e586ba094a3eec1e70fb94b8e2b781e7065a03e43eec14f0fba0682970c02300154b7e19381e70aee03dc0a5481f91ba207a95bc1e9256d4b761ea814d109a1f7e47587dea5b721341ea527da4fa0f5296cc7df11d61f1a41cc90710714b5e92381a2a5ab0cb4390814f25a723bc3f1c8b90fc54b4614d86caa59f020c00552cd8a5648c2965c13324394b261be81a4a58f14cc287529d8dfa4a72962c62501ba1e8c45a52c38c4a0714960d2bb115d1f263ef88eb11651e8e3d187c8a57f1e9c45252bd91aa4aee48387faa573009c2005277804e49da95bc14f0fba069295ac15102754ace32e8240a563113c1fe52af87e24ab6949820091b71e9c3e647f187da4a4c0ff47dd8fe223ec3ee46958f46236a348c6950c6a1a42955c8ed10e3237443848218f4e2082954c3f309454a9e042800aa54b1044951c3ef2543215c430529f854e13c4365529d86ee1d4294dc37d0b8e1c943a8929991ce23e647d88f8a52f1bec2b785bf0e4a147c44788e6a52b4774107529390162176455885c8fcb1e9c3f2529180f21192947c081032d4a361b18196a51707240c8404f8006013c3d5878c959f11f412e80cf159d47e6026880f0f5723cc3d54819903247e420852898aaa1072943c081001546ee16c91baa50b1e143028632830b173c0c281b4a5070ebc0c481dea503195c39a527f87aa1c8c93ec7a1109949ee92381a4a4f3060c00552778c7e100291ec625247a1482939c77d0b6a1d1c31292730ecd49d6312921324e72414457526783de173c933527187660aac109828aa4df0614005526d83de0e0c1d583e2a4930ecc924526b8942127c934c64107fd469e1f083d9234d09ae154826aa4cf17e431952658b021002371c78b0a021b8a931c78b0dc549862e485cb0801212e42583d4a4bf17e4289525d8d821a8a92dc57b0a1d49661bf8362a4af15fc2c2850ea46f48dc1ea525583ea08fa3d2c7f706be1e944215253861a49460fa800aa49f0bcc7834b418efa1e045a0524d8ad2491a925c7a711754926109830c91d31a5c14847a18f4223a2923c6250fe223ec4585245a44a0672921c6690c7549060f785d9036948fe312851d247b22c4447c8fb111d22de3d288b70c4948ee31484d4a4730f5490992379092241648389048fa723d43e95235847e08660fa8218906b23ec41a47e991c61fa2919c35b217d48c631f83fe96172c3437e8b0aa45f0ac41c38264a45b0b743f9883791d620da915c63d0c7548a61c382e0a44f0e1c15883e282bf07c40af41d983da0762912c7f707aa1e944285079a0e61ba483c522387560d82910c33f0b0a487290fc6410c7505960f8858902c948760f88164a437204443c5219815e485e40987bd91c61ef23b5c77d0bd61daa41ec907107912262308488a42b1df42f7876aa4271df43b5521191f61fc2907c7830d9220561ea88db11ba213a3cbc2f30f2d19de3bf87830ced1f5e29585108f2f048c3eb8797102a083a44bc907112d221e4838886a41b208c460c8f31181474e8e991d8a417476c4125209902a481e46787d6a3ef47dc2074869915621a2902d1df08d1480e03d91ff236d1e463c88002a40301fc23491d304a947b603b827504a94776403880e9057005c8f6800323ba1fa23cfc79f105547fe414879b80061e663cd8798a393472420751fd8f3e20628fdc819082647e63cf886a8f7723d43dd51f790d222ac40b487b91c621ea413c0210f27209c0ff8793101120363cf880ca3eb080c8f9c807104547c6037819b002e025a8e0c0032382080a3e7c8f30f9d47be03791ed833605e28f5c03b041d47a613b8250a3cf00cc13e8210a3cb109420741018336005c080480791e6201a8f1c2d104051ebe47987aea3c3119c8efc00310f647764718790a3b7204410651d980fe119a8ebc02103fd475643e8468a3a720a443ec8ab10f9474603e8468a39f129c8e6c4692397104c8e4d1b510f1471e23383f110ee215e4798856a38b08048e1c0032383201c479878ca37f066c04b51bd88f60fc28ddc01d040546e610891ab04a946de03d8254a36b23d443151b391c6209a8d8c03b235946be2aa8512a35b08448d5c825102323d440851a9807608428d3c1f50515469627682a50c921b228d1c2130481) (ReplayFast.packedGroup 6 0x1cca9f4c2ad01dd4f9e0f588a9114e1e8c3ef80df0796053a9f2c1b1036a0e2408a53e38baa0e0c0da53e18b9216c29efc3b903bd4f76030833f02cd4f6e431840ea7b3107c33053d787664f5619a830ea7a7032c06293d1855a03ca9e7c02d006e33929e6c8f910954f2e28a93c98b1e14429e3d1ff04a54f160cd809727871ecc3c853c18336050456e53bf8142037a9dec5150a1d4eee28a850aa7730bf472053b7a3fe09429dac4fd24c537c6240847b1be14ece2c28162a7633a5c2138cb6a75f00dc10753ad884e33f29d5c4f708314ea60cc8096a74f098404a5379a6f221fa9d2c79f11a54dc62279370a747145428853a1897610e29cfd1c303fd4e7619b8730a73712ec9ccc43f08310c5e8d9825286270c5c1ec8312a72f05cc05748058bce20129afd35f07e14e562948510a593107c964539385ea33829c8c58f0a66144a9c7c0f7029d4e36330865d06821cc29c5c5010b0211529c4c22319514e1e403930ea70b09846de5383a6be0fb29c0c86908211f063e08828a6ff0fb404a937d8f72217a9bdc2ad05194de63cf8250a6ef0cb44294439887210629bac02707f54c3e110930ea6e709ec1285371804a48c2985c01326154dbe40183d4a6db163c23442fb84ea00cc10842ed85f60bb4429536b807610429b4c88b11514d9e2be8730a6cb05449b1c02300d14d8601080131a314d7e42b8002a6bb0c3c9adc33502714d6613a8250a6af4b8c3b44cfb885e33ea8e5c0350952472c232535582524d4e9038794a6a300a43cd533990fe119299ac58b02294cce2ed8391036d4cc647388f90e994cbe23d801507d94cb60678094a653097c990532780721042992c4f726494b269648418a64b0ae4931532184524c3e00981fea61700ac3cd53098f6e20a297fc28704294bb610c821704de086c3c98250a5d70944973c21b04de0852971c8b7121d4b5613f882f0f194b4613084810cf54b262528464a53b1e3c8da8410a537120423252978d2a22a21e3c1e7078d20160f28804a5030a94973527b83ce49ea922c1e7248949ce1ce9272a49307a497f522783ce4b22483c77f253523ee3c092d491e70ccc92448eb8b824b8a471c1e725d523763bf9296919f021499c48c58ae24cca45ec783264922ee3c092ec9173139c98548b583d24c22459c5bd261d22c63bf932091571e0494e48a38f064b423c4c7892501215619c92268e4b1e0439247238f021c8a38fc7810e3d068e0f381a28343079c0d0419d83ce06720cfc1e7033d06960f381a48ecf1df43b347698efa1da206cc1eb01b1036e0f580da8e431e0439040e183d6038206ec1eb01b91b163c186c48d871e0c36146cb8f061b2a0a7c1e9029d05260f48148829707a40a5414783d2051a0a6c1e902991d363bf874c8ea31dfc3a8474f8efe1d3a363c7830d8d211642a88449063215441847f990aa1fe2439c8b91145211e45c8872900722e4401479d908e1e723ecc8470fb11ee642387b88f5322ac3d447ed91561fb23dbc8ab0f6d1eb645587ac91172374445488391ba220a417c8dd105d22664758898912323ac448486f91d621ba450c8fb114120fe47d883e807b241c01e489f920e227a3f5c8cf0fd51f4646787d0915f238c46247b391c61eca456c8f31179189645d8624915322d431248a791661892428c8b10c49213e45786248beb22b42fa483b914e17d23d4c8a90be90f5642883d48f1b213c1ea432f90760cba01ec7a90079000e3c680028f3b1e74001478f8f1e000a0e0c1e50381070e0f281c2838b07940e241bf83ca06fa06fc1eb01bd071e0f281c6a64713b499847fb8c064ca20f7c1ef0ff51e1e3c39322a6071e1c99652fd83e64cba978c1f3264d07c60f892fc84d70e0413552bf86ee4c0a94fc1eb25e14a0e2dd92bea34b1e0c94f418583de06123c5c1ed250503ce0f980f281db07cc07640eb83e603aa078c1f301e106ce0f781b281df07cc07741b183de06c20d7c1ef035d06d60f781b483c307b40f041dd83da0772370c78b0dc11b7e3c586de8dbb1e2c36e47858f0646920b3c1f102cd05860f8816082c707c40b1421583ea085239ac7890e69085e0fa82168ef71e143bd47338f121cca398c7890e611cbe3c4872e83b707b40ed41df83da077a3bcc7850ef11dde3c287768eeb1e143ba47738f0a1dca3adc7870eb51d663c387588eaf1e1c3ab47558f0e1d5222dc1f308b54c760f8931ca4970e34920484d84660f54426881d91d62072429c3d50c4a492c429484990920f5297cc3d510aa214a64cc1c90189136e0e4928e89af020499a429389b618ac26b428f851e0f6c149482d920e20b2645c03b25f132166428c8b0dd23262642c6ef0dce32129a7c02111e9473601a91cc8f2b1e54001534da546103a9a5c02107dd486690c82108f8322ac3e052af80424aba44dc88b11ba226a9a4c02107e14d1e2099345a36a20929a1c03b23ee46a2466c8e311994d0603e859908d14cfe108879980061e6440b533d803207fa5f6c03b17d90b9e01182e6a67716bc28953398b5e11da47ac41310c7000c43188f50f1d4cde02f80c4a66b072406548cb91ea232a5f6d1fb04212d865f68b61011a2b2a8e9c42507d9303e8e98252981b005c04a4bf3981e2fcc3388c0ca667079c07c8329029d4cc63c182a50c921b2a997c2b301dd234643e88d088b7)) (q (ReplayFast.packedGroup 6 0x513e332944eaac709849fb556180760832458c5c711611e261a08788aa3f0ed4a8f41ed810607b2a7ac3bd29e9532e1de94caa8a70d0ca29539d8afa4e72a2fc50528bd516e1a1945aaabf0ec4a4a54638bae518a9eec58927b94c0e2ed9302aabb13e4077555b895e09f45f6555987b60f84186555789e203749799534aaab15cc3228722aaa717343ac555185520a2aaa7c5830f11553614d86c8aa970dac18d878caa931a743644eb99d663b042538eb8aa8f0f841ef82deaa8b0cb4391554386da0a7c97c455f8abe106a3e7c7470f9d4b762bb832d25b95506340863aaa7f084c1464815854e13c440a529789e24a5c8d247cf873a1d9a080c1010f9e000a5bbc16b16ed54f633286cd0d6d54ee2a98512a45719949155539899253caa9bc70717d954d615386c6aa6719f431d53778aee4ddaa1cd43901c12fae0228beaaa6347fc9fb45b98b721d042d04839865220e293fc32d0aee49faa97c0f5034153ae47c874ea88317cca205331a6621c9241cc043054653ac0a742ff909220e417f552d914e226429e54278f020cb42bb94270e4554ae32b9262aa5353141f14ed78b9e06ca136c26d1dad549e12e81fea6b301dc9ac4b4b83ce07ac0f28a9900ba2d2aa92c1e703d601c4049448d803200842465523830254862e781b4aa3f04d430181dcaa3b159c2f48624aa3701d43ce5519892a11d2a8bc07b0f39545601d879caa27106c27a841caa2347d4129550f8b0a142aa86c38705bd542e00081bb0245542697e84f90a0a1aeaa83c38f2a0b0aa41325291a5220952a81c47509e611daa80c02507f553fe3fd857f02620f640b154fd89ee1b82a4cc015293153ee43f8468a9f3145408b54f784d2271a945c005251553d63048776a463148c91854f38cd211daa78d3ed267b17e423a41f384c64cf20f6c1f303da53be26180c4a3bb47740ff47f1884e08843f854ed8e7e19eaa75c7df25b553a62f983a90389539e1be874ca9cb068ca1c80dca9c7215c40383ef01f60802a70c213047d52c627c94b0a9bf109ca1654dd8102072426d94db831e53662e781b69c63111420c426d9c6206ec771426984d20f7c13654d7806a12a447a537f88fa4dfaa6ac06900c615ec28183e2a3cb12bc8f254d3854e13c436452d9865a15dc0a692d901bd534627585bd114d533e19982ab0426091aa66c32d0e41532e30481e0a99300cc0148d1aa98f17f428954c58b0215e420d54c387161e1a9d5c083098611ca371c6e32756498aa60c8f9103552fea5086e10a0a019aa5ec669099211caa5dc50301e152e619a82169d333a64a5c84ab095e445aa5cd1270952446aa5bc3bd0c12077aa5ac5cd0eb552ce27c80f29d333a8474c84a71d3552c615680bb01dd52be157868ca95b0edc3bb54ab855e498aa54c419083a52462fb9490a94f180c9ef5403a8061d32a52c5d9036d528e2ea81b68f731ee446454a18a021b82a4fc2870431442e88c8427221552762e883e2a93718143bc5499884e0fb2a4bc5f90bfe144aa4ac5fb0eed524e11c8214a92315ec642548f895611a2a46c3370e69522e1da81350c060782a44c6070c121af2a43c0cd018d5216158838106cd520e28d83eea90301dc3ce547f86c6063a9c3d387101d51f6a3d84f70dc2134c14982bb0c0e030aa3dc4f70d620abc370444d8046190429592b907fe143c288844d0bee3212a3cc60303b51f6609684130fb221aaa3bc5ff07c54c9635b86bd264a0852a3ac3af0bfa06340ee53fd85e64ff2a39c6b501761ada9cec71127390a8633882a0a8e315f4399546f8aae143aa36c82125f20bbc117546b872e0c6c4255469825e058a150c2a10d8d067e046819ea8cb1804a32546781020772a32c3b70e261dda9f6c49527d9518e1c786890eb551862c5834302cd517e15d80f2a8bb15ec2c4813aa8b7162c0b15459804606daa2bc16302ce4ac429885570b92144aa2ac55f08394c2613093a726124fdaa29c58b0e69514631b865ea89f1b34a25944d87761ad2a25c6cd0d714cae2e585d10a214c56366868e990b3214995526d990a4c52933cc8524cd215664288548c67321493643e3990a18ca1b3cc8507c50d961ac835d1dcd0b961b283d706cd0b8e17283dd05c5512601a840ea88f11e4a22c4a508e5510e40381fea55b008495683eea8830ea43b44ba9968a2ea40b78b9ca87f027c04e8464a87b068ca1dd29f28731e8c3fa5437865a15dc39194358d9250ce34a88eca8630d7412a542f8d924bcc06f542d8a6e0bf46454c99810232623e6c7cd0869504600e9410a8570cac392542980420fb2a13c7a1114d303e03f8c0ea84b01dc0565423915e19e2a10c2211915507e04285af08e94a463e080aea39312a401a91c92521507605a800aa5af06dc0c7437983ce0de404892d6a837070c3d38624a833142438a521f8cca487aa0bc7a310015056111820ca82707d431d541185b20802a07c3ed10ae208a3f8c0210fe1119603f8464a6f3199431d4465a6f21192a06c1bb015d4ebe11193aea81709f4019820ca81301d43cd5407936a26ec34d89a0a80b27c434c89ea904f209c129540391f22142a00d1a525e64a7a9ffc07f08c94cb6036932ca7fb1e6410753fb8d2a24329fcc88b12194fde0388250a7eb00bc9ed53f3884a0fb49f8d2a1081d4fbe33286b4a7db199c23953eb866e) (q (ReplayFast.packedGroup 6 0x4f6601d91b51022103c9ec9560991710941118c8a81ff079c0f480fe860f15e438c4285860e0a1410c412383ca07a4091569389fa0ae436f569191f21d42b47c1d701894b9603d92e4ad1b199c33486dead1701e40368df4a3b7476c3c7568980f601fc80356878c021dcab42c25d1bf15a0e3668660a7b3086c9ec568186660c3ab3fc3bd0ef559f60348065056e0902b3dc79905f559e61ad90fa981f11f412e8c0eacef0d64900564d80660d6403b964caceb11f46d6527da4fa1c82a18c07b286159ce3008778a7774eec1f7565d85ee5972b38d6710f29573603b95cc82f701d401881bb02f61e52b0fd61f0e29579600d95e4ace3481c0964d1586b23452b37d213038e59b63d38910acd71bb4377919eacd31bbc76756678dde3d62b32c3591fad598e7fe96618dce3fe2b2fcea70dce3a8ab0ec7190e2a587420e55738cd255cab2ecf5705e63f52b2dc35706b640d2b2ccf0b0dda3c4a77ecef10dda3bf2b2bd6570dca1bac8a25657a28e1b9c8a15655a27e1bac8a05653a25a59463739128a67f00dc179933ea0ab0b5482a563b844600ccb1d55cd80665732b27c3bb0d66526ab26d1ff23d9592e17e8f24aa870c74aa150b1a1621ba484156498dd239f2b23cf010dd23c12955c723255610d2b22c25f04a1590e03e807b21853b1e87c863d21e13b0e763863d1d8559061ee8162ac7f09ec12a563d8ff22252b1dc799281558e626684bd07c558de2ac84cd083958d640592c990ba21f49649428ac670f6c13356318ab2132c20e562f8332044ab16c25f23ad58ae0388df4ab9b1e6cae65629a8460fc28e6c0372399589e3bc871682f71fac0bd44438886106aab4c3b3051507b60f69568ac4b489498351e785e6479ab11c35b21c1588612f95c2ac3f1c64b0ec3b7293555a69d584c3083255a420e561b844e0832a7dc07d0952546ca7d539f8e36523438a51cd84464e7a8aac4a92399220621b886f110141868aa863f0c82463a7dcd0690c7a41827dacfb90c7a3ed2ae1c07b2b855866a9a92d3029942a6858863d2151585e7a0863d1e7958568c1863d2309584e3db880aac233b8c0378d949f0f1ba47c3560f84c2025ab06c26104a54df69be8096ac170b44a8855c7803a571ab04d1370c7a44c2b03c01900e209748e04e1d8c7a3872b02c25d2b36580e8e088292c030b0412955ff8c0e07729d7d3af0446203c40395d8abfb098c8e0500f883e01a2804d0090c7a403aafdc48504c6025a9e2c06f278957e61119526a3bb088c8ee9414abef0b6489b55f584ba46ea080c2d900de0402af9c06325e201a2af8c6e91c4557be1688da2abdb1e1411995eb90422382af4c48523a5579e16982d11e215796037879aabc701b43cd55e18dd2435aaefcf2b003a4132aeec021003e3beaaedc6ef20c9576600e82d10401575e12f807b06ae54429f8c42727e156ce01795b2abab00bc9c155d384be202c41491d7a5d6475aae8c25f2381511623c9445081d573e299850aab9b20a49ac55cb895e23d2a04c035281145568ad863d22a9572686d8fff06ae4452ae3c2d923814ebe17993aeaa3700d4a8d55c580ea4f6aae1c35704a54fc69f89498ab83109468655bf842a08641998248ab7b1bbc69455bb9a8a56e63778d74a03b40ec113901cab6f1bbc68a55b58dce4112ad9c03919c1360e3778d82ab631b9c6a75175805e56c210bc30b042d45c68b8863d22e9520e0088427290556c6213840ea847508c42d55af86ba01ec9e355ad884e4d32ad5c2ad06cd4ede01b8277276d56a61dc81dcab4f17e49f055a580fe01f472955a388f63302ad0c2e107120442acfc25f00f64702acec33b0afe4872acdc0390f3556661bf82e0ab2f0cec0885595840619ec4578808981311440334bc187560d9a5bbc239042d2dd6220806496932dd45bb8b4902de2f025bbc17316ed2dd65ba8c0902da2ee2ac9c541298a143aa3fc1e128fd51de23b950328ed564631386290a61301e31786310a612ede1dc86bc965b301c5db811d1659563e2fe81daab13396472d84a71cad2cceac48bbf02362ccaac6ce411c7e0d5c71c558b866a058aac4c121023e2be2ac0c50f2b02144aac3c3b903c1561675082d31d95560e15680f0aaeb55d471b82d11d4556062e48530aaff217c1f8557d87761de2abdc7a711e155e62e68754aaef495c0b1557585a60b647195573898252a623b94a908e555c62e485d108e955be212936aaadb17241f152ad84461094956556b85a63a42ab4d49108ed559e2bf8414aacb0abc1455557915e216aa36c31d28d94dde0f49376a52f1e0c94b52dd83d24b7240ac1eb102949fe0f4927e907307ac41c537f80e64dfaa6bc07929ad4a4603b9290a7fb00dc9fe47d980721f62984c0712611515e2c2945686f317141bc52818f024a02939c5e524e5552e1cb954aaa8707acaa1542783d2509aa8ec4e12a3953460f594d0a9c70084a71546b86d651aa9d3c071274d472e03c91caa4931e04924522786fa489a47dc1e911f5553e1539556aa930a6caa455278032549aa78c49529e1479601a91e4a65b003c996419f8b8a067a471c77f11c5122626f8488aa8b0d04aa755358aee5512a8cc4f12a69539e2e394e6848b199ca8c4243848a0f8412154c9806a5322918c44b246153362bb94cca9df020ca77544b8cca512aa34c33528d1) (ReplayFast.packedGroup 6 0x39402e87eb02465a641eb830c82ef07ec0008c790baa176441b81ad0fd605da41bc5d52dd607ea3f5c1e500a201741fd87b10b361ef41f3898d00151ef64c8800a8b37262c00541fb800205d463c81e903d607945438af901c65b9457d824b15ee0ecca5881fb0f7a17542ec8b030b362bfa3dec00103ca07a449d96f28b3707940f48391161a1c04310861b0cea4afc47b88fd113e22442cd81b101ea147a2cdc1e503d20e445868b010c36184c2e78b0708c21d042cd41fb83ca07a458081e3248254840da836715fe11c458385db066e11845858c94800305d463c81e903c607ac0f2800103f62a1c07180b315ee092c57d838317824f8a0fdc00102ea020c0028c7903ca0cd40fd80e301ca02cc02e8633024607f43de81b10baa0fec16e87b107ce1f565e1824b17611ef60ba81fb01660cd402d81512dde0f5c0c2939503691ec6614825d18d10b765e3824b176907f65d9824b178907ee0008c7903d607940bb838307220e2456381fd157e17640d881fb0543097c1308c2483fb07940f5800102ee0e0c1c88ac7071219d463a81fb83ca07ac63c8abb04962adc55c83cd079203d40a8810511e62b045598701257e07dc0fcc8fd106e0b720bbc6210c360f341e481eb03ca06bc0da80f5020604142ec85db15722b0455f8ac70cea1c0495f88fd106e224416e852103ee0f9c55980611579000663c81e903d607940008a87156a0e34925937e800305d40718001024f0e34132400182ea02d407280e3010600140f481e515ea0cd402d805d0c660004091c5d90362127c08292f4800307945ce8b9f174607a457a8175010601ac0028c7905d22e840fe8357000207ec0998ba7082e101463f400183ca2e1c5d181e7024e00040fc81230faa1fa40bb846118d907f66118c5f08fa120462b931b18c507ee60f8c4f08fa1204625931b18a107e60f281e915ea07ec00c801d1736040c60d412798f600e40939525083230b2093c1e903ce07943d887b50fa61fac09381770a66118420b8c8c82eb31e40f282e905422c3c3de805100b60174a85815102060414b80806b02ea2e7c5d281f907f62e841f38c291876312c63480192de107e627f924107be03ba0bac1e502ea097460c8c1f03fa2e2c0fc96f083fb07f4b78417583ce07ac0f28c53186a311c018817502455c060f28b0f05421ef4028950b2dfa016c0818151066a31e40059251130a25fcaac81f70c66314c63383572dfd542ea8587bcadff262400556fd9302002aa85c1af03620f7c31780ee8f7b0a843de8c7583621754b7547bd83d607945878ab505420cd463c82e90046054408181050f7a49c455b824b15760e0c31981b518ea176455f47bd83ca07ac55c8ab503d2079c55981f718a630d4623807b00625bc4a8581758faa1ef43f480ab049605d263ac1eb03ca2b0423c8061046e2af41fd83e7187609d463a4b0f854231e40f581e504ae0e349258b0f26ff4dfc55f56fb83d6079448b800aa6ff07ac0f281af2a4206d407a8103020a2b0c2ed8ab915822b1c9bf922315754dfe38086210c360f341e4861303d61d043a688f711fa227c41b889105b614841ab83e718464dfc2dc42a183d207ac0f28a8705422c3e1c692fd0c5e06d2150c1eb03ca07a45438c790c460f441e683c50c26078c01f8af52dca2bec1258af724e20ecc156829105162bcc34b82052df60d9c1c88389161a2be40fb822d103a314c48588d906ba1da41508b0f0d5e2c22b7dc1e503d22bd463c833115f207dc629835718cd4f8e0d793e300460452b7cc1ef2def175428656f58302173cb79c1ef00154a6694c8724ade300c463d56ef842a0c32b76c7790e295b3628296ccadd74c740d896e98b9e1432af1c0332bc54d4e1c6836705624d4ab73c17f2dcb0e0c91153538566018a63dd353024531e663c86e918f52c2e0f481e516162be2b71c389036d5b860f481e703d6079456c805115312cce19a8b32a5970cd496556df874a07125e0c331178159ee019967a841b09dc10656dd821e04542ea81b4966715fc9654b2d96662cb2b6dc63f088e1982a94c5c90bf60f8a850c10902c54236a9484d89ba7428484684851ba53f4685b8fd10b32428ab62d5712d895b662e5846b0b615b5e7e881bb1ee557fe06195ff018d5b5628286e0ada70c8c42456d1820606cab67c83112215b3615d80eead970ecc1578366ad93161c39756978c7a5a5ab63c63d0d9a1e1e347868b071e1e1ab62c57928ed4fd621693f4ad8717242bc85f707c55b0627c8418ad6f5adc1ff467194a253dc3388a4cad7f01cc23e8466ad7b198c32e82b924a95aee1da830ead730b941b183af032141e60fa9078ad6f1004a488510ad6b17ec28956b3866608fab58c63706720cf433156af93ee27ec20289fea93b0ffc1fe857929395ab613189c4a71b18dc9c650d5831e17f40ca5075a1aa09f483a56ab93d626f433889eead53097c6f456a784ea09f486456a584ba5732b2ac35919fd50862139420a2ab01e48aa55e9803657a294bc1eb252d20563c18814a6ff006c9bf55dfacd65952aeed5dd2bbd489e3bf9226ab4b01e4ad2554989c65522a78c66729e15a8e13a8e6eaacf1624ab356a186760b82b4fc31313b55a761ac909e8983130420e530fa3864c3ab4dc5ff0e355a660fa92ce83db020c0f656978d9a1972b4ac4252265)))) (q (q (ReplayFast.packedGroup 6 0x48e0fd8001076a09345438123035e07241864123950e09343ea81fb00020ed463c81e903d60e0c1868135039202ac48987eb017a5bd4b7c800a81571f540fd800118f207a405b80b9016223c4003802500a607bc02a85d50bb2105c05596f508e2048a055c1e9015621b45924a878faa07ec00083b518f207a40f5948b150e0f7c1c183912ad21fac077862b03be05f40c08ab5ad9a03bc978955d09fe11c420b86910d12048a543c001291609343ea81fb076a31e40f481e32a4626440d7836702fa2a1c559c1a903560ab41558062951b0004a918a86849b1f540fd800118f20ba41f083dd066e0ccca91824d291657cc543d6f728b109360d78991039209320d7c1af00465b724c8c17f27c50936a91824d016e02e405887b183d21ec4478c1a9035706ac00547b183d20094011945900aa52942ea847111e21ec44368b3716720f9c59e48f1963e2c4c58c8b21162a2c5c58d84610dfe0f9c8a6486d83d21ec41258b29164e0f9c595424d83d207ac5478a8915162a4403181f7049a00346328c47006e31ea41bc1e10c4e18aca2c80ef00c51fae5468a8b04962a423eac1fb00020ed40f1838d0f7e4d4c0f18001076a07ec1c687bf2a4607a40f5836705662a4c30d83c90046516413481af0bb619b40b4817f152a2a443a0874f11ee227c4c847bf87c2099237cc233104223c20fdc00103f606040be83b5066a04bc0fe800b00464c74a87946883f700041da812f2a3e077431385fd03f606c2344c2a118de097461842dd816e5bba0fec1f5061907ee082850c835724fc12589408353251c005418388c21682091c1e9163e2c6458e8b17162a11842028c8c815707a41258b3716222cbc59f8b3b03ee07ea000c1e503d202ac49d800118f2048c0938af5030606a40d3838307122bec57c824b15ee06ac5868af283574a1c93841a998f2000405581e503d2048c0938af5030624ec93c8c79000202ac0f281e90246049c57a818303d62a1c49d81e315f6092c57b850b0666403c57e928725e1060e0f281e903d62a1c0298af300aa2bf4012800503c600fc15087b1030606ac1c1838915f6065c57c824b03ee2bdc29094b116122c0428281a916065b0c582841703f7101463541a983d607940f48a8707ce2bfc2d78174830707a40f281eb150e015457e802328b252940c1412383d607940f480ab150e31e41ef82b3055a2bd457b824b15f6048c012802300aa51643d894a515fa060e2ea8aff07ce2c0a091c00103ca07a4055893b24f102ae00081e3066a048c0d381510156016c285868918f2000409180ab034e05dc0fd81e3066a142c02e810502ba06a401181e50c661f540fe87eb032e13fc933812b819603ba055c123020607940f58ab902562b1c0828ac10e02245c0a88001034e008c07a818324f202ac55a81f9856209920c1cc790c360f341e481eb03ca2acc0c18ab5054207dc0fc875083070cd413283db05525bba095c12302a200040d3833503d6079416e812b156a060c030950704ca1a261ed96ee830707ac0f282dd02562ad40918105158200040d386230c4200fc55e826504d20ad4158866d0d122b145599323157e192446f83e7108e10da095c12305ba05440008023066a02ac1d5818324a502ae0f58123020a07940818ab9122e0544000802318f207a41748abb0496093455b88f3156607dc62396fb24de020461a803101561efc90395cf025514861e883cd0c924c8caf5823485bb048c0828001034e06a4011833518f2078c0f2805d02ee07ec28582dd030607f43ea42dd83c60cd4285805b02a2554c0cb83ab2ddd07f60f28183010a0b743d8817503f9142e1d995aa85bb540427f92f483f7017402d8105020606a407a86230c42186c0f2803f03f6021404096cd170e2e7c5d28b9b1756192416e843710da223c37c852085bb0f941f38ba102eb13fc24f4123a66605d402e80510002048c16e931d03ca17540db83df071a5bf45d38bad173e020407796cd2aba13fc5d586911746105c5d0866f080a324216ec12302ea0144000931d03ca0b740db838d130249bc28542dda63a5ba2091d31d05ba0e2409196e285bb05d402e805b00a24c740008c7903ca0b741c1883717762efc5dc824b175e52c45de841715850b760ba805d000231e40f281b7294a18bc2ea95010f621fac0c1808127d21f540fec1fd07ce0b7241bc1e5106e2c345cb48378706079441b8b8d161b07dc585cc3f161a319a41bc2a102d2186c1e483c5049620dc3a788f7107a0d7c58581f7187e2c3616a8c70961707945c78b89172652c420b8b9115871014616825d18d520de0f283590e82319c0fb897f24de2e520bad31d000231e40f581e5007e20dc55b817507be0e341c1839107122ad455d8ac715722b0c02b8ab303ee31cc1ac8c66958707940f58ab9156a0ecc48b861b07a20f341e4926f250e2b0c938828b0e822acc10281f705422c1e11694c10e9d264630d86130e82167a41bd31d18f207ac0f28175071a0e0c55a824b157505d60db8123a9b25bda000c001024605d40fd81eb03ca06bc1c68ab51302014400541fb83ca008cb7e96fb071a05de159826482eb048c0ba81e903d607945438af501c6049a091c00103d20794091838902ee24ec97081ae82ef0e2408181ae824700040ba8c7903f60cd40bb81ef036206d40a881052df6) (q (ReplayFast.packedGroup 6 0x7ac54c895d02fa03fc444890b0002079c0f28b47007a07ac54c805b168601545a5809918f2188c31083d1079a0f14309803f042a0764476872316a606bc43a8821046609dc90984b316aa1c3c0c441af886a06bc2028711169d076640f8871046610d40d78277080a484c5a7871316a903fe0f281e7000200fc01e80552dc22d2c0f58a9900b62d0c3118621079a1e8443781d9169a085407f81af16aa1c0c3878b530c961c8a0ecc1e703ca25740f5941d153103fe43787a10002079c0f28b47007a07ac54c805b168601545a58099066a188c31083cd078a184c01f82150d3e06bc3819213121a222c2598405169e03fc388872316a506be0c484350c86192c5a9858b27d506262028b4f02660c4a0bed41d1699015601e800118f2188c1e881e703d6079401f805515322d2c02d96cd16862d44324817d169a5574a5882b3168e2d140c4881d11b21e14365827b04c230620c4c3d1079a08cc11a827504ba30620bec64903d607940f38a990c4618841e883cd02fa2d541db81892a921e145a38697055a0a420c4c3b7066a237c4708847104210d41198405040a2d3c0998713062905f6324862307a20f14309869903c61b2446a89050dd6484a02ac03d066a000463c83d1079a0f1430981e703d600fc1da812f03c2532c0ec81fd0c5618a42fe860728d2008c0d7805503f62a8c5538ab1155601840058a9b03122a843a3820903c605f415782912ad21a5c10287690466208448841e38c460f441e286130d321b24071d3fb0ed1015601e812f076a07640f0862928d2008ca458607083a18ac19a81fd2996000463c81e703d6015402d96cd01de4bf40be82ad0d76078c0718b6d16ca002c125818916f5038e20280e283c72d9c5b7800b049606245be40e383ce30f464980e30d322dca02ac41f035e00f409783b503c218a4a3480232916181c20e800103ce07ac5548aa7080a323c0338c3d000231e40f381eb24e208e402a8a9e835f00f409783b503c218a4a3480232916181c20e85fd0c560cd40fe81d92996000463c81e703d6190c0d7805b00c249c45548aa715622aac5518a9f0016101434f8189010a324c6468aa10d76118412582b9154a2a743439262835f190c01e812f076a07640f0862928d2008ca458607083a18ac19a81fd000231e40f381eb03c607bc0fd8aa308aa08240d7817d055e52ac90f86e0835f190c32381ae84130cd4b7741fb80ba03bc97e82ad16c6002c5b5824b03122de20f7ca9b00ba2d620f1d48b007a04bc1da81e10c0e1074315800118f2079c0f581e315362d745ad80ef080a0ab461e80e316ad078e321803d025e0ed40ec81e10c5251a4011862b066a07f40008c7903ce07ac324864b02fa5b340d7d453155d05f655680ef25fa002c1568b6903122dc41258b7e8247190c3258b530b16523207fc6430c962d4c388947081c709bc13a821518ed02ae48488a10b3d015613a8c76807b31e4000803d03ce07a40f28ad929162bac02a83b5127207ac542800b01562b7415980ef2aba4bc431584ff15d2105c57281df15ce1014042818b191a118457640ab83d2079c000893903ca2b6463c803d29162bac02a800b03d62a14055850301de0f7c1568adf04962b8c0c49222815707a40f380011272079456c8c79007a522c5758055001607ac5428069056e49c456f824b15c61e2c31580ee80ab079c0f481eb150a188c310803f00a60154b668adb15ca2bbc32480ab15ba0a84344852104ba30bc31e866081575b345778649056609a4aae866d15d24c8c20288df108e10d201ec1e703d2000449c81eb150a079456c8c79007e026405b80b901622b7c57480ab023204d40e492e100162bac006805300aa2b6c5728417080a316c6168c4118d601ec12e8add2a4a05dc13487b50f660e3c1c3866d0fa21e445788ae101fe082401e88f7257d02ae0f381e9000207ac54281e515b202dc1da80e3016202aa071c1e703d200040f58a8503ca2b640718add016224e4198833315c22b6c0fb800b00462c2a071c0e307ba1efa071c1e703d200040f28ad9076a07ac54280b1016e02ae49c96ef00a6002a000c001076a02ac1c481e306620d9c09180e3035e05f428582b318f25b9c0fd81e905ce23c20d7c1df0c4e06d2091cc7900025b9c1da838903c60cc41b381fb03d207ac091935300c60aac3f5412387120cc417340ab83f6000463c861b07a20f341e481e903d600fc3ea8123040a07d40d78383072207bc11b80ab151e2a2c54887eb15122a5415080bd03ee5bd41168a9310361d04a7540ab846e07bc0d7838307ba00041da80b72dde04d40e480aa846f07bc0d7838302461f540fd800118f207a40f582130fd602c402988f083df06bc1c8838307be1f5409181f5040a07ec00083b518f207a40f581ef24e21fac07780530c5623c40be81de83df0004a4581fb18f2186c1e883cd079207a40f5803f2be60014b7a8ab5151e2a2c5488a9315122a5415081f70e822c1a0d7c7d5024607ec00083b518f207a40f18991035e05f40f7948b046e0d9c5468ab2846f0ed41f08333060220da0f7c1fb035e00044c895230faa048c1da8c7903d2078c0f581d1039207bc19b833306064bfcb3f8237016e2a3c5458a9115262a2454b81f70e8e31ca11bc1af02fa2644a9181e903d61fac05c87b083df0d9c11b82812ddd) (ReplayFast.packedGroup 6 0x2cbc51180911c4637dc6eb8b3b0e6251bc1868dad05e6282a597c62f0c4e2cfc0458091124e03cc597815102d205ac0ee898c967f389c6fb83591bcd257659e8b1705c6001c088833b05c20dfc1b483df07ae2cdc1c386370c7225844ba897b12d2172c930877f0d262c244ae8b2f8b4e2cba4aec16912b92cbe5958fc892bb25b40038111167e2cbc4b5895d1622389c1ad8df6967f45741ad910c92bb117c4b685b303ea18e4594895f053a2cfc4ae81e507362d0c0a8805d061a24544b384eb011e0c7424588830f192d0e4ae862f0c5a07d40798457122a53bc047828b1b1602744b14b3f8c5e18b431381dd03be05449d58456967b2c5c9e44b3b946228bc37d8a26967305bc80c8fe706b23fe259bcb17000e0e2c2ed82e32b2e0b82597c97107ce25b2595cb2b04c609747f14b2b9b6e097c6d94b2980c24952593c47b1b351efe045808d138d0e1e1c387bf24512c9631b863904d21a2c15a8264964300fc0a64b1f86c606a258ec5e309be00f258cc1f50d620a3258bc52905c52c5619e82e096232c3412e8b0fa1c611f48694b0da09611f482c4b0b84ba43ea584c97b0cea25b2570c00715c12b5e0fa8edd1e0a0bcc7914ad59a3e35cc17a8d4495a70cac3238722959b03c4565cacb017202ec5cc4acb974602dc5e845378ac618a431881e90a662b2c07b80f917c22f745eb8be30bc2160c3c18625114e2f943f287a110de0cb43229555159a053429b8434959718c4569803f159603cc5844acb807e158c31881e90bc22b5431287f901e64a0c5f58aca95ab00fc318878317f201240228bcb046e2b52569c56303d22b4c2f08ad70c4a1e0c1e78bf102de1f7256bc7f90fca4a0c0a7832517a92b4e2b1862903d22fbc5f08bf718060c943c187dd029e05a40b587e10fca2ea43d1951d03be2ff404c80b915a62b4615380de959b07a401f80f315a22b3458485bb0bc22b5c3c0885124222c2c07b8bd7008a2b22585d249023204740d0816903ba2ea256bcbfb008a2b5a584cbf7008a2b4a566cb0917f213c45664b09808a13b456a4ad197ea01145684b078676057a582c0270a560f32581d4650d792c0620e95130bf20f8a54cc139027a161454c4aff839204e257ec19107060d8a57cc03715f12bee01b82f315f30844904812c95ef054409c4af5a30a0b4c82c4af395e2341468882d519912bc65788d4b05b23332578c2d305a23352577cd711a1a0b4c6a24aed89e6111c1fe4aeb8bfe0ff42798ad895d3143cad385128f271e4c1294ae79f8a3f8c7ed847b255d22ee0198275252106ae0d581a9117628ba0d5cae50356092c45d89d295cb250445d89ec95c728440054ae188825b045ba43cd879a143a56fd1fb2ac12b7651a863a95b7001c31d43cd879a5ada285c3cd0a152b661e6949c862b0f3418a41ef879a07ba563c3cd2d952b161e696c495870f34a3b4ac1879a54a255fc3cd2d852af61e6908c95770f349a94ab9879a52a255bc3cd2c712ad61e6957295670f34a6a4ab1879a5242226c3cd08992abe1e69484955b0f346424aab879a49b2554c3cd250921561e6885487c70f341f14367879a0d9a553c3cd083a17e4a89850f2b2655b2552c5830e692a8e041953895431df41d192da953f020ca784a9d810207449e9461b806a186a54dc13915330cd40b34a97ac264cb254ac7590d192a4e320849527da00141fe4a91804a4b3a547c4950cce1a2a546c921040e2472545c79d26712a2610d9526950f16648f0417b8b3205ea542c0832979264613d886da3fe095241bd1f526b10f361e686e9106d218e0119250906f1bbc64b483184ea26f240dc829118e53b4129481984ba09423f5c0350f351f5698f81be8fa301cc94d47cd8a56143a3dac22123f2083a3d8d1a9007620623c5c03b0f32558237cc275235a47b2309c02d04ba0884309824e85f70bec8f646bb8c821a4a344c49526350fde1fb85108c47004c11091c48c434d6417dd1ab05f5186e43194488c272094408820a8a5b154c20e4521847e1982259c02923864c82232c27523b9105e016930e87a309d4ab043cd99061b9c64443c980fe477c9ff43c584ee129c23243158a5a14bc1f14303867e07c2180c63f0cc50b9e2c1933485b7020c06542a18b06143a140c5852141093622a845d004a4c6211bc2b701e508b673b8e7b094e39d2104c35d03f70d647e341ef8af2174c1f141e387b20f5c16f41af876a04ec0ed418987161d620bec5ef0efa0a9c34c923881ff04ec0ee40bf8e321dda05ec33b0206058a058c31b057a0b6a02cc10503e101562b980470c961f3406f403d88c216dc42888a10b41000601e833501fe0ed4097830d007a03fc097833503d6079c1e683d10c42000410283b506221c0c02c81fd0016081401e80ff025e0ed402a8099066a000431183d1078a184c0f381eb017a02fc04080b1153e5bbc553951f03ba2aa4030860915462ac4202869f096609fc418888c80b300fc011805700b20144a2d8a9b15462abc32586f90e4503fe02a800103ce07ac0f28a992dc2257407f80b30015048e202843481ff079c00081e5007a07ac54c805b168601544ae8b4b2dc231e4311862107a20f34309803f168e03fc4448123035e1c0c0f18215031205f20f1c95d013210d443a8821046609dc259817c83b3101425941af83ca079c00080552dc2))) (q (ReplayFast.packedGroup 6 0x247a10fc355058a17242e88639001255c45b186370abe087410f822303ee2d7434989d512c2271c4e781e710661b141ef89029067273c4ea89d70e720b9489d816905a20b4c47146c586ee1dfc31785b3076220cc34b86c513a21abc35689bd139209d413985e309be118497c888d09611b1634b837709d21b1490788d704e623e44de87510d660b4c4e48461224920ce0fa86df051a27444de84e904ee4bea2afc55f106629d6425895f8702240e00496b8909718dc31c86931bed20ce12e8b5d133d0d5616285c916c60e1c004819506aa268c4dc895f134e26cc0b787411ffa157e16882d316b50d5600485c9032a18e42e883870c6e087410f83550d26157c0fb89d512c2270c4e7883302de1d041688ffc8abf27d44df825d167d0d5610f821d0b920e1c2d9855f1206281c4b289f506fa212c1a883549207157c2e885c9043a087c4198a3112d228ac51183770dee079c3bf862f0b66001c0048751244e238c481808d02da4be449196ff04e64bf405b89dc906700242e481950b660dac1aa82d306ae0d6480c4355801206541aa88330efe212c4ba87410e9e321c9e6484b8efe079c42588f9242222c41ae81a0906725ec53a81e702de4a0c62a92248abf17442e4855f001206541c38833140e25ec5188a7505b22ce2419c21f043a00242e481950ba20e1c2d9877f1066079c1be8b6f13ea28040b7874111623ff4481835125f12dbe3bf8223043e08740fa82d105b21d4447b88ff1206221c34a92f904e60d545158a2313ba2dacaa882a90d2e02643628a2d163228942f18b6989be1184258435586a60d547fe48338b920e1c4b2896912ea0b4416c87412289157e1eb8b24888b0b641ae89f4858b0e1c162844514ca1bdc4fe4445888a0b141c38007022e157c28885a705ca3c9c1b28a310e0227d224dc0070c6e126c200455f8dd20b12222c2c5070e0b6450386f513f90b165b18387088a0b144d1895f01fa26ba162c387000e045c10e821f0446157c1628a0701fa2992162c1e7070e18b42d981f50efe0df43a888f711fe240c44b869525f20e541398b6f16d20b44177835113fa27cc16280f91066250c408931d066a51a4ac591a913fe0c3c4c281190bda1594381853e96d318dc0fa8639226e44c45b4828d16d652ba5b7c9d901fa27925b5c1f505520a325b4c6970d9a1b1450180fd14c1157e111821f043a0e1c31b81f50c7225944bd897103ee0ddc168877f257e258464091372262240c97c839504e6258c154828d26561b343454445870e001c08b8b6318863c8c6228b5b043a087c222896512f625c40fb82cb257e258448192f904e60d444b18b6912d111161c3822119aa088c79e93711e56087c10e8c451e46310c2d98445140e07dc16589d50abe06843fb83d504e60d444f78a3116d30aa45b2c38104c9157e0b4835714620e041b09223075a287410389ee888b311462188e3244e0df403d835704ba1d4448192f905de09cc127882510522044af291a9006e1bb47988edd1e8a11142af4b5b9372257c5ad922702d20d5c12e89a7133e0e041b083db04c92d8e1c38b6316ca0b64503896516d617245b48a0102d205bc17289f496d703d41c3862d13fa1bec07c8a051286516c1a1946f0e612da61c38a0703ea00242e885c914022da45b58b6d8ba22d725b4c63703ea18e434989bf04ba375a5b2cb6303ea2d945b485d10b922db4168908696db0e1c2d981f50012281c4b28a0106fa1d4448087f7034609744df8b2507022dae4fa81950e823f5a5b4c1f51fa64cac2d385dc96cb2d8c1c381f516ca0b444b2819b1bb52d960fa908696c70e1c5b18b6516cf001c0fa81171e092d965b181f50a523c125b1c387000e07d43748f01022e07d42948f0096bb0e045924b5b9372238c4af4b5984ea08844d04b579fd609747e64b5580120dfcb5c4b53a21a11f48924b4f969a37fc1ab8dba969b0d741ac8db496972d1c12f8de108f637925a3cdbf08f6370a59eca2314a61cec5858b4b04c6098481a4b0b967e2c2c8354b37abe237da58bc6970ed10e1e58b8387165f173c288495d9622388a1c3c95d167a2c5c171800702220cec170837f06d20f7c1eb80f5166e0e1c2d9863700122cbc93092b9093629d40ca89cf14561dfc5a6892f01164c1459f87f7169624045a34b2fa6562cba5a6c1e701ea18bc31385b303ea03cc0a8805b061a07744d98a17132a0a741cb831d02d62d161ea87f703412cbe4ae8b1705c6001c088833b05c20dfc1b480f5166e17745978b45169e2d34048826304c229445a8d0310e9640d25a6c5b3034a2d2c3fb890116992d3e518867514452d362d98b4714a22d3412f83591b792d366f08ddf08f60d6c6f285a91b652d1e3a58b469697373c12f8dee968f1d346f583591bf52d1659786390c6e0e1c59b8693000e257458b82e302220cec170837f06d20f7c07a862f0b66271c4ea89cb138619bc4e892630dbe190c5a281a50fe61e845a383e7138a2ca432a899f13a615bc37d942a968f38143a58e08968b271c04684850902246c0778a850e7e453a597c6390c6e0e1c59b8693000e257458b82e302220cec170837f07be18bc59789c71396270c59f808d123603cc02e89c507ce2d0e8ae90d306b24432597c6390c6e0e1c59b8693000e2c5c2ee895d05c6044419d82e106fe0f7c1eb862d03ea) (q (ReplayFast.packedGroup 6 0x24500819502de1d047fe48fd81b219b40038637265622ac6ef825f29ee37c4200852f1bf622c616c8d98915719b4131848129ed212e2cc884a862f272c07e8960835b4cac18b81ac90970d74515431785b2002431c91290b4a11d20d6c0d9070e001c31b80090c720c5c4258117035a17642e78b25080211d44558df1221212146fa48ab94a2291c4e3870104be432a425c31701b219b47858f2304be212c38082691395212e336826913a90c5e06c80090c721454ab885d10b9222ac2948f0b1e36212c03f825f08f61fb45288a4b10b61d0418b48ab8a520872425c5271e2d1fb601091bc81b31fb429480d90d0a579c06c88330d091fb606c86850fda579c419d0cb05b23c2a3f6c0d90d0a0e1c00386370c72045c0d685d90bb62c9434990c705a643e2342c387000e18dc00486390fda1a1408b81ad0bb2173c2ed8b2513f2100423a8693161e379a342c685070e1fb44fe80070c6e14441e685a705ca27d4419851b1dca3c541ad8f0a906742fc86d835b1fb51fb61c386370c7217442e985d50b9227e44b2878912be26fc34980911bcd1e265008965140e00244fa819502de1d047f54685a1f24cac37885110baa1a12378d0cb070e169c17291051fce0d6c4fa4685870e259431b80090c72174c2e486931402257c4fa81951671036606c85d5165d165e77482d11ff1122e41487ed02f1036606c8269070e122c2cb89fd000e045c06c89bf04ba4cac003863708023804711851b1b41165e06c868506aa0e1c24585d10b92165c4af89bf04ba57c442545979402281c00489f5032a05bc3a0901081b30d5431b86390b2e17442e4869312be0e1c245868506aa18e431b85970ba21a2c06c862d0f1228142e48a010012281c4fa81950de22ce22cbc355070e122c50380d90c5a18dc0fa8639093627f42cb82b104ca0f5c1ee824126561a2c4fc87890cb21b3450289f7051a1bec1f389d9212609dc8af47518ae20cb437d89068b2f0e1c24589fd0c6e1a141aa8a0701b218b431c868d137e165c3c4825d1286281407c86fb244d1b161588b648b2f0e1c24580d9000e045c9ee89f70c5a0cfc0b3805b123e13bc01f89fd0c6e1a141aa8a0706fa16cc31c868d137e1e2412e8259140a038437d96910f89122e2458355070e18bc31380090c721b145ad821f2ae2174418a859705a62bd48ad8e2304ba11f4a7b46c58c6e18e44ba45979bee09745a994f689171a141aa80d903ea0ae42458597067e2ca492a82411482016c3218657126a29fc2b986c505a20b6407e8a650ba229440468dfa8d8b0c9c49a83750b661b1439288e724224c1c9828a5113aa1a1c13446c5926a0b4c37f8a650ba2294404685291b31165e34283550916036415c81f512b20c9407b859724aa090401f86430cae29fc2bb814f0fc623bc391861d8dca1c922cbc68509160d544ac80f7064a001c1c3810f01b207d41998341143a29fc2bb86f31e463c1417982f525be4b4c390448b81b20ae43428355070e18bc003863703ea18e424586430482498c1ec83dd06820cfc087861d0d8a1bf4380859714c51b1691388e31e4609740b4835704ca0d844e1461d8c6e18e407b80fd129e165e2e88b628917036415c8387000e07d42458241067e043c246c48d05a20b64898448d9e7a0b4c78e448b8efe036415c868506ea0d541c385b30cae19643628a3f091a187447e88ff12021f7c44187f70916293c2e88b5b14c61a1c07e89d304ba0692245c7f706ea079c31785b309ce22dc3a8848b034622cc2cb8a630b9229ca3a8c08d126608dc01f805b12ae0c949c7461d86ea16cc0038637001218e495f88b10ea2298c16995710ba217241fe8a4f14e61d04517890307021a4c5a9884a891b1a141ba835501b2086c31785b30c3a159c2b6857514da298c4ab8abf0ba20cfc5398a4f24aa00fc02d8933011a123445887510e820b4c53a8a2e891b023447f89010f46220c3fb80db01c212340d18077053e05bc3c946c586ea16cc45586fd12ee24042b985770ade1fdc4a48a39067e174492a8a3500b62494046930705a237ea342c0d9070e16cc4b286c50d0a25ec41986430cae19644bc896b0ae625da419c0d90d8a1a145ae85d110660ae431786370c72498c5b1cb250d252d764bd82b9070e259431685b303ea25c43c492bf12f223f4193856f0fbe25dc321824104860cfc01f893901f6053a342c0d90d8a20cc00485cd0d0a258412e8903032a2d3c4b4483385720e1c4b285b3000e07d41ee82410c86195c32c897912d615cc4bb897b0ba61d4c4194977864e22ac37e92988d8b18dc31c83550d8a25d6995868a8d8b0e1c4b2835512f60ddc4bb80d90b6607d4004863916b655c42e885c912da1b144ba84e907ae0f7c1ee925504824ac43218b5d11ae23e43a787510e820b4c4b48b530702212a5aec1f50d86228c34b828d12c52d6e0038833822e087a362c38712ca0d544bd80070d8a045c2e48975120625a43a0913b05a6466a362c387043e259206cc35501b11a161c786850abf0ad413343558ba60b162e68510843f087c16895f6843f3c7c1698f40843b3c9c1698f4681b30e1c2d98637001218e45b182c52ae217442e48355068e087c5038965134627e4500837d043a0884172890302d206441c081b90d2626fc12e8e15034611843fa88bb13f61e8c06c8d8b0172) (ReplayFast.packedGroup 6 0x46e41a3874702e62dce0cb901a96db15444ba49d393a63ea25b1c00905ca0eb457e4879964e07d4004863910f22d8c2fb86030c022dcc14786b5055e55a414583ad032e2db45bc8b7b1096400c2ad8f5696f745f42ad8fc296f300240cb8b7505e6261c37781bb20352dd6593914710963fea5b9cb630c0221e459381f50c721af45ba8eb71d4a3b342ad827716e52dd631c8b630c021af443c8b2703ea09d44f184ab22ee44fc2ad8b7392ea0c4c5b8c2f313b52d8e5938879083a3adc13a803320ae01fc4838e0e90f32d8c43c81f5051e002431c85330bee180c30086b5055e0a2c1d6819716da12a48aa898f14ba28943a3817320352db65938ed51096397243cc1f516c60a3c34b8b6d10f2144a5b7d5650d6921e6254826f0076177c593807f03ea163c2fd85fd240211a452e8a65131e0e6c43c887f0efa484c18987bb10221e7c4888a11015a5584aa1935896db3a943748ed096c72c9c31c8b6d04ea09dc5b14b6d8c72278c25484a716c73b3435e8b5d8c025ad25adc43f07c52d46292850e968f036420d8549156d2c1e69d9033219a3c4c168907903ea0c4c7c482f3028227cc583894483c7551c0fa81e305192ce623e8adc965f0b8cb574b27a19a1ba48814b0f942a10145064a7f85560a2a53ac58124b529ce25d83e294cb07d409c93d70279274e0fa8f7700763e247b18009019609bc4838dae92eb3e5c4afc6e91f7d24e628785f70a2115362a6925f083924ce11080130f15241e12e80192a61240e0fa803f008a010c4fb89a311fb196c121478983ea1964121474f89d6170c06e874f11f21f1237bc27504ee553a343c1050a1d177607e80fb12710c5e18b89be8bb329fc53286ff140d14be0038009145605b4b7f45298c6e13ec27e865c893711641aa85291a0e3424212849a8a5307d41aa8227203e10bc24dca3f0c8e28f21aac9b5136e19144d442c5856249520d7c1af03bd06b61c2836281b318dc004863901b20b142e885d32ae2126c1aa8693035a14a452889d50122371c2ec8b46835b18e416285d30c6e174424d83550d2600242ea9571035a03644b68961161240f46e38b0d0a5e41a416a8ef88a530b140d680d90bba409c81882d50a523bba2eec5dd0c720b142e986370ba2126c1aa8693035a036434386f720d11a1e24d83550c72002416295710ba206b406c82610f12271c29784810d0d1e2624d83550c72002416295710ba2036413089c7090a120482345dd81b2372c37b81ac8bb30b1406c852f0bb1126e16285c901b2126c2ee878910961664813965b14551e2616285290c720024ab881ad01b21a1e81c8ef505aa416a2eec2c50a5206b406c90451dfe0b5483745a994661a7c4ee449b858a172429480090baa06540d680d91f8e3f2c16a8ee2870f53d41de855703b90d5616285d316d90b1616281ad070e001c597811701b21e2477d849b01fa0d5428885a705ca1bc44b4449b81b21e24532849b0b5241a433a89028b53126c12b86370c724cac349449b91fa0e1c0038b2f022e03643c48efb12e2272c483906909361a1c82685dd148e372c0cd847d1f9616a482d4907920e272a47eca6514c223f43378903a656291a47ec0d90c6e1e2431c897520d11e261aa81ad01b214442d382e50de228c43808a268d0b0b5481e45d99b9606b406c8d9505aa36f21aac387035a0364003902720620b547778b2f022d06b61aa81ad0d0a0e1c50380d916a106b60d68b2f035a176417285a70a2117661c380d913ea17642d386f18412176e822965b1f9917661c389f512ca281c06c8009140206540b787411f9906b606c8387001217242ea81ad13ea240c0ca835706b23f320d6c3870baa17442e48a070c6e18e40d6895f0d2506b61c385d512ca17444fc80d904d226fc33a80911b8d03661c380d90cda06b42ed85d904be24ca2edc1ad01b219b41c380070c6e002431c85d70b9a174c4fc8475080209a44df8263169517660d683870bb24cac4fc45d9870e06b450380d90cda18bc00386370cde19d450189bf056a498c133838d07021e242e4926113fa17641f389f70caa281437d86f08bb3435c3a590da835b06b406c82d30bb623f42ec88ab1bd5240697481a091fb176c0d682d3070e001c00486390bb2439cab884750b9e23f22ecc5db035a0e1c00385d90ba223f608b95e68bb74cac06c825f035a0b44169866d070e001c31b80090c7209a4a7b85db13aa19bc4e888fd120210045398485229a274c7954a73870e001c00486391c2e368c4e9c4750b9e045a480c66d29ee002431c95711202121470b49018cda09a42ea89610c720024ab8862f1c2e1efc48d82bb28be498c958914c91fb0364336826904be53dc0d682d10bb6275433789d105960b4c2d988ab08f623f42e485d5139e258423081a513921fdc48094e706b21ce44e189d7076225e6356949a91fb001c31b84011c09176e06c8387000e18dc00486390b9a174c2ed84750802045c47e88ab164d23f66ce84851e5106b606c866d070e001c004863911fa25e40d685d70b9a174c2ed8475022e09a48618f1b04be0c5a4bcd32b11fa03643368387001218e44bc85cd08ea09a4861825f137d25e61c389f901b219b45038675126709a44df48fd81b20e1c47e8933265627e42408dde926723f406c838704be26fc483c66d04d1240e4fa8965140e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc5fd89ad171a18ac23f8c1915660a343bd89a113761a7c5dacd0f184635225c6c34117f626b44dc8bb30e5e0bfc1a1893d03d20cf44d18337134a0364004863906320f841f185df176a19544da878309c6306c09d89b1171a15ac5fc814d0e161f6c3ef89bb2576229c2fd860908ee26cc4bf8c290b260e840e14c1b936a26b449e89a503ea18e4300860313761ad409b897f0d32046c7c98f7305ea2fe25dac5df127a2694003806913522bcc5da857501ea1804301814f137625fc60f87db0746046c07792bb0132071a5fdcbb313720cf41a089a30c6e0cdc1a18b7b17f52ece17f833d0682268c0038337068615f42c3806917692dee31884f509ee198439749b985fe0cf41a089a30686001c19b83dd07c21cac4dc8bfb09f213dc279806304ca2fba4dcc72b067a0d044d18337134a0364003800906860f741ec8c1b176601a428183e316f617ec304875906c626cc4bf89b9134e065c9864b7b8e56036460d8343000e0d045d980690a060f8c4d68729067a268c49e8337134a002431c89bb0e3615642ae86030bee11544bf84771366046c614846113562dec1f989b9022a26bc39c80fb1dc130a67d78f5f05a63e3a5d9cc1b0e561ca417f833d0682268c06c833706862ed43868bb3184b153c1f14bb393762bbc4d680070c6e18e428284ff0a0626d435a83fd083226a434c8bad1766308e1698d7c98370d044d6872b0e520bfc19e89a301b2001c31b80090c720cdc1a183e107b2018c5798aef022a2ed43868c1b183e180c1f184fd0a0211cc4d583fd083226a45d68bb30a120b4c4d984611ad5307e48c800700c626b449e89a5001204dc4bf80c50236300e04f8cae976b24f409d8b8d171f336c67082d319dd0bfe1a08343127a07a419e89a3066e269418c83dd07c20f646018bf7171e1c0c3948bb50a06140448c89b5054e1e0c60d870d171a0d8c4d382bd072e0dac17f4c1b936a24644d681f5001218e44dd86b50d320a344d080c7014256147374bb5927a2fdc4d280070c6e10644d48045123213fc1fe8ba1057a0d8c4d34b8f86820d0c49e8c0317ee26b43158b8f067a268c19b89a50c6e07d41f083d90e5e3064146877b134226ec34f8c1b0cc226a42828bb4983726844d681f5001218e428184fb087e2464063847301423a6473d82f51d99306623f86430c5624f40f489a50c720f741ec869727361b4c35c8561136a4e348d381370f06140c0e4891906c20a9ca6989a70d2a552a23fc643135a18ac26e893d03d2269431c83d9027626c45c685e90ad62fe438589bb0ef61a5c36986b9136a4e348d387830a0613ec04c891913560a9ca6988d511be221c3e588b7096211fc06e4c03971e0cf41a089a3068624f419b89a501b20f8c6018c19027626c45c68bf90e165ad44dd4c19971e300c397834106860cdc19e89a317f626b406c83e30bbe24f44d281f50c720f841ec86030c0217dc09b897f137626cc08d83a1183226a432a89b50d6a1a647dd8f9305ea3dca60cc77d12fe26b401f81e90c6e07d4004841f0aea011427086611232116c04c80cb038e0a3440092bb10061a5c445884f121e51042c884b098070d0c19b8341067a268c5c78bfb01b20f8c2ef803f127a26940fa800907c20f64381872918061564386860308ba26ec4bf89a90746046c022891901e2026406581c7051a200c34b890f2425300e06c83e32d6a1c6a5fdc0d907c62aa4b4d8bfa971f00fc1a08343127a001c31b833d066e15f42c385830e5a0b9c09d8b8d1352106c1ff8b8f17fb109c2168f9e97f724f44d280d907c62aa430385ff137604dc5c489b10e162fe67cb8f6305a63efa5fbc4f909ea2fd648c8bf1808a26a25f7c9ab136a246431b8639133e1a3c047867319552fae5d38a0d143219246868bd183ee09944e04bcb85ee0bcc6934bc783ea33a466d822319b92f161148f6e978728dc281892897834074110822921012efe0238948977b3bb41138ef6967b271c59e8a509777285c50082bd14552ee61118d0a8b7311842dc4bb5808a24625d9cd3f084a350256ac1f515a92ec61118d19084a346a5d7c22319952eb668495c11a0d2e7e5cf8d0497570d6c1ab8d3c975326b44d4840513612e9e021804912492e966798ce719be212c66c40b186d602c251cc5710aea28e25d1c1f520f20d646944b9f83ea2e7a5d0d10b085a10bc8834b9f9a2e088c6a24b9d9a0634546824b998a9a0f8a5cbc9a103ee26f25cac2f305ea3b7a5c9c9a5009228325c8c01323b92e3e0fa8b87171a012468d8d4119a234249d78d58971b269408f89b09717272420289cc97132e2450a811b13252e2608e811f130d2e1e7cd8fa5085e33924b5c96b12e610144b74b7f81f603dc4b84b7d927a081c4a04b7b87ba175c3ac4b79857203640fa857f067e0f8c369824096eb07d4b404b738bda17cc53843278dfe0c9c3904b6d82060b7a4e9d49716da531c5b6841d10f22c9c03f8009019629944e981f516da002443c80cb14ca0c4c1378b750132177c593807f006e0bcc4c391b907360d1c1ab8359038a200c4878767143e17ec5b94b7596da107443c8b2700fe410c88f8b750076241c6fe4b75801218e413782770196522489f4b6d90f200242fb86030c02032c1378b6d16f22d8c004819716e92de60fa8119062600dc593807f00120bcc50b8987143e) (q (ReplayFast.packedGroup 6 0x18e435c890313d6081c50c4b7d9422081c4f14903920627cc4ed869d1769240e60a8207176a1a644f886010c1204ec5c48c0313051cbe5be8944844b051c17f80d906820cdc1a1803f15420f8c112872f128a253448980471292117432a895517f6469c5be890297f707d4004863907c20f6406380c5051a182435a490383ea18e48d386b917861a740508e7a8e5f051c06c8aa107c60894481803f05fe07d431c83370686010c5d3892112521174394865512621cbc300860305e21ad449b8137122e469c34c811b1786081c7b9472f8086248409d892d023e2fe438596b5126d1176397845d0ab21072550c57d054108961f08147007e03c411286bf05e2531c35f82f103ea002431c83e107b2032c1b0c28d2d6a1ad2117c36b06ee28c2112c62907c2051c01f80f10132240c17f800703ea00241a0833706860f741ec822f0e5e2f04112870317f6306c0248b93147a0af493186e118462884989869714860d8405b83a3242a05a4550859a98370264003800907ba0f841ec894512aa0af43708c2303521a5c4ad8c2d06c20e8c90a893b02d22a86487880329d108be2ef83e1028e00fc078809912060bfc06c81f500120cdc1a1831907ba0f643218c1b128a25344aa8c2312b61df41d18c2d019624ec14681e50d2e1b343ad826712b224fc1bb81f7053a2a84424881d120a4aec117921505fa071a60dc72907c2051c01f80f112060bfc1a08337068607a40248c1b0caa2e4c614811f023628ec301898a9853308c52183a30efa177c0048c29019630b630194c69853026406c800703ea002418c83dd07c20f6414680b70d9a166c3ad8267038e29044e292bb06ee0a744244c2383ea00241f083d90c12032c357828c98372864178813b14d6047c5fc870b2d6a29f2481c03f028e0bfc06c833d066e0d0c1f089431206012448f89f701e2161c1f182250c86306c32a8a029837177c4fd894313e607d431c83e107b21afc15284e305e204ec4ff811f1836276435c82070d3a3dca60dc09903ea0a3405b8697130a1b241d08c19a57a071a178c1f5001218e41f083d90c02180c35a828d019508962c3872f2c6e11720a3c2ff067a0d0c0a382251286240c024891f0a0627da0a3c34306821dec17f80070c6e002431c833d028e27ec60c841913ee0bc428284ff1406198423983fd13f219246a88d591aca0f9cb57846113fa142450042f186860cf41a0877b028e250c60c89f70aea27ec19b89f30c62137417f81f506320f841ec891f182a0a8c8d3828d01321a5c5d980df0e5e2e7c3e187c70f961c0c48287df11be05343c282f1140648543578a0898330d0c19e83410ef6051c4a1833713e618c426e82ff03ea18e41f083d90a06140448f8a03054630541468b1f0d6a190c397870d027627fc08f8bc6982b247c4fd81f5001227640638207014232ca58fc1f507c20f648d3828d01321a5ca17477b800e018c2818068844b002431c82250ef6469c58f85030a02031435a8c150e5253d260ac50306860cdc1a082ff1372001c0fa800907ba0f645e082bd06c6248c02181a8963f08941a1833706820bfc4dc81f507ba0f645d98bc1057a2c7a5d9c6370da6198258fcb1f00920d8c5104b1f800e002458f477b844a0d0c19b834105fe26e400381f5001218e41ee83d9109a1ae45e085050a020af45d38b1e844b0d0c19b834105fe26e40fa83e107b20a34112877b16722ecc5fd8c151282252434e804712aa14144894c1580922e9c4ef85050d3a28f25fdc94d009228da5d9d07903ea2ce45e080090a06031c5d98bc39282010c48e4bb384f6592259cd0a7045240823bdc34306820bfc1f083d903ea0a3419b89b9044a18ac00486390e521dec5d9841f0a0613ec21f80c708e62ce45e18937123a3a6434f86e921652ce60fa8043129a2ce44a04bb38c6e07d400486390cc2106428284fd174e031c239894d1282244c59cc0a1045926e64a28b930086140c490422596fa081c024804313be140c48e41478c560bfc0fa833706860f841ec86e3044a04ec59c828d176a2ecc394877b1372081c0a34bb383ea1b8c5778b9f178e088c1798d0304ee276a59cc343066e089409d81f50dc60bfc1ee83d916722bbc5cf8bc704460bcc1b18b9d14152ce631583d90e521ddc23f422595e62ce45d9814785fe07d419b834307c20f640a3822513e211fc1464bb3867a0d0c00386310c560cdc1ee83d90e1a1cbc3bd939b109a15848d3813703925b725c6ca192802248259cc1f50dc618c431582ff07b209bc10389b90e1a1cbc426877a93730cdc0a38a1e909b18e436986b88dc726e468b4225943e07d41ee83d9173e26e415e820705e628cc4f88bc706c2469c0e48136828f2bcc07a82ff000e18dc0fa80090c720cdc1a1831907c20f644268aef173e26e41118225182a344468182cf028e2ed435a86cf09fa1404371847307fa342c5d68d071672327a0a3c1f50d2e0a3413b894113b60bcc55087df028d26e669282d31a0121363be8af301ea0bfc0fa833706860c641f083d90c8611fc1468bb51372278c508894d073e0a5c10381e91a2e3494167884c93731df417f80d9066e0d0c1ee869f0d3225044ed89eb0746141432a86d7123a277c3ad857513de0ddc41c447f8c721b4c35a42ff81b2001c0fa8341067a0cdc1a183e107b2268c17f89b91766) (ReplayFast.packedGroup 6 0x1b7a625c38f070a0e2c5ea839b07222d7c0b5878103ce0f7c2b48c5325761e9c62c951d109e2f5c27284e309be2b245f18bd901e6312c34185d7255131661ef838b071e0e445af838517aa05ac1cd8c530ffe22642b483d70b822f7462886290b0a16045898bd7023a101429f8c578e061c143bb8be898a30e3c1c5839116be16ec5f085b318a20f8a622c1e7121e200c45b81c509ca02646224c51871e0e141c58bd507360e445af816b07be17dc2fd8bdf17d215a43828c51242a243c4018c53838a026404f8c4498a30e3c1c2838b17aa0e445af816b0f02079c1b483df0d2e1a645f186df0dc21a0c3218bd90b8a137c4278851284e4aec9088b132a5e214a621c5df0c0a17e42ff8be917c22f7c3a387050ecd2df608c838f070a0e2c5ea839b03861ff490887a7257613741c88b5f03ce0da42e281a3011a2b24282850309f22f8c5eb8bdb0f0654744278bdf0ae615d45f28b130aae2faa195c16b02de2e6c5f083178bfa077a028c3690f4e4aec1c7838b01fa145458d8391062e03d41ee83df0656059c02e805117ae15b462786250f062f8c28296cd250e310c2eb868316fa128a627c38f07160f7c26e84e709da2f645f18c4b8bae1a0c9da937109450cae318858b0b1215fc0798be517ae2f7c02d8781179254741958bdb109252c414b8bce90a72f541cd816b07ba0f7c0e181c5023202640b1945b03e218c42b1858917ca2f7c5eb812117a631143c08bd5073605ac0f28369013a13bc5e788512422068c0688853065623cc5e44c4789ce214490881a3011a31160778ac898872c6c07e8bd9257603cc02e950117ae139c1f3856d18b2213a58dcb1b162603e45ee4b1b81fa03dc58d4b2b965636c47e282611f91310604e829901bd30fe08d831f02990c9e2b7832698770794272809f187530f62f0952c987717c49604c358686162c90e48b9a9a221bc45c43af875e0782618c12f185f18240ee4c29a5164a1a1e0c3c307825392611c5d1183713ec1f14beb8b160d0c3984bd18e161d9a0ecc5e903b12efe0f48577116d2e9e386936695a313c45684b8f974e2e3c86e82631bc52e9e8298dc104c240a25c7c25f04ba382a5bec515083e009496792f496f715fc1f14b1f823a0532348c4790cea0f9c34883fb1c012a3608281669207153c28948d989e6499a410c27d04ee3a5240fc37f075a0d9a396c6cd27dd1cae29183e28dc70984968874104a51176253827724010d0600a801b193d0b9e31e9682825704aca4b82e6867b1c2c4f3433783ea0cdc11a86e3165a337219bc94513e62e245c742e7825603641a08337068611744a282ff17260b9a17fc58709ea0f8a173c33d066e11744f98343128a04ac17f80d9000e18dc1a083dd07c201a457982e707c613e427b866117d5117609582ff01b218dc1a0833d066e0d0c55083e309ba13e427a84f716f61dec330823308ba247c501872b0c9227da395c2a303ea347c58f820713b111765cf81f50dc60bcc5e382f18aae04ea119cba7177e244a112c2f7249d051e0fa8bcb173d04ae17f80d903ea0cdc1a18147044a04ac11982f1173e11741f1872b0afa2f2c09d8bc688bb089409582ff05e22e7c119814703ea0cf419b83430c52300c22e8bc708320bcc3718d1b12865abc08d860313090bc6095814701b2001c1a0833706860f8403180690b0e5b241f182f10dc21db42a7871a85e30f8417880ee8e531ca48594233825608940a382ff01b2001c0fa8341067a0cdc1a183e107b225144f98a1103d208cc371806300d2161cb6483e30e5a286440f828d13b61a7485990210e530b4c842423386860cdc4a281e914220cf44f9812b044a051c17f80d9000e07d41a0831907ba0f841ec872900c601a42c396c907c61cb450c881f051a276c119822305e21a74b51902e85e30f841ec81f5103e0a3400482f10196182438d481f8c721db435a472d8e06284418c83dd07c2498c37086970eda4c4c50f91a7016e1df44c382650752270490a8373053a48da394c337067a27cc095822505fe2bbc5cf82232b6d04ae0a3800706820d0c1f0881f0256195403480f2846b240c9c98cf08257051c19b833d06820bfc112872d025603641f186430c720c641ee83e107b208d45ae86b4846b03640fa828d16fa08cc10389eb054a138c3948235103a2364365866d0eb6099cb554729840e27641328b96846727cc50c89db054a5524470882117a208d2095c643044a0bfc00381f506820cf419b834306320f841ec812b13e6284437180690caa286415284e30466207446c86c92a921a5c14689da8257207c0a380d90e5a0f8c3948225000e0d0419b834307c20f6454680690caa04ac17880ee982b278c52c869b14b90d8674c82bd0b5104ae06c83e303ea18e41b080d907c630b4004812a91e3001c00488f0980704dc301813a951b07d40788d17179633740eb8136903f051c06c872d07c61ca411282ff000e07d40048341067a0cdc1a18063103e345c37189f3182a2f2c8d3968f19b9207e0a380d90e5a0f8c004881f185a0312481c1f517960bf46a6481f85fe0cdc8d38a8d066e0bfc8d38b7d06860d04397800700c6051c06c872d07c6190c112833d06320f741f089030caa207c4f989db0142331465882d3196d207e1518c15040e2bcc4ef80f50aea053c3f0881f04ca2e5c11a490396fa))) (q (ReplayFast.packedGroup 6 0x2aa42ff8be917be1df42b38624816b2f545af82dd0c52177c01f8045162648740b3811901ea06843f7832b120a4aec44f843d17360e6c0e1406187220e3c1c58b5f070a2f541ee836900c202d456480d507c60b7412381a1034603d40468bd901a600fc0b38b1b07e65642069c36907160e3c1c28bd507222d7c0f38061016a2b2406a83e305ba091c0d1808d17b2034c2ef83df08ae2fa43048aa917362f6c1cd81c509ca20043d18ad118822f8c5e786af18a5115e1b4838b071e0e145ea839116be079c03080b5159203541f182dd048e068c0468bd901a6177c3be84570bfa17e45588b9b17b62f7ca748c3b09ca200495d8be5109e1e8c2b58ad116262f8c32a945288af0da41c5838f070a2f541c88b5f03ce018405a8ac901aa0f8c16e8247034602345ec80d30bbe2f843a3859f071e0e141c58bd5073a0f7c452887311b6243c568876917c61a5c62940d387c6177c0698457173617f43048be117d20e743a3859f114a21cc26fc845121e0d7c376876688af0f8c2ef839b013e2f6c5558aa90bf22f7c5f48be10efa1d1c2cf88a5113e21cc3d3884f121e070c29a8766848f2f545af83e305ba177c3f78905113e0cac21e8b9b013e2f6c55485f9048d10f62ef85fd0c12181c5f08be917b60e742d0432b8fde227c95d8bd516be0b742ef8595173617f4304824797c22fa43a3859e81ab0e2c1c780b5159201841c88b5f070a2f541b483df07ae18a42b185870af616245be8be517be2c4c19681a50132035495b814f011a1f845ec87a315a22f8c34192630896128a0d2c0d703421fcc3ef814b116a04640f08b9a81af05a419540d587160e3c2c48b130b0e2f9419687810af62f7c1c88b5f16fa158c31481e7070a2f541ee836907be0f5c04c81a5011a035406b8bd9048e0684941816902d62f845cd81dd023249242f496d917b5091e3f987f724221f7c1ea8851116a0e642f48b9b179e03045ed41a58b122c4c0218bc9007e161c5f2832d0af62f7c5be8563034a1fbc3f987f5105a1f7c3d1814b253e047c5f18bd30cb2533c12394a1179e081434b8399053209fa05ac391071e0e2c5af838517aa0da41ef83d708ae2c4c05a86290ac6161c5be8be5087a00fc079443d865a1e043ee816902d60cac5cd80f3016e077402f8bcf02322f241cc829725b902d61c5838f08ae2c4c030839116be0e141b483df07c64bc40798099007e017c5e48329087a03d405a8b1a887b2f545af82dd0fba06842b587ef17be4aec3fe42dd82d605bc5cd85fd17c102d61c7838b07be03cc02f803f25e201841f1845716260e141c883dd07ae14c41f992b1087a2f6439a8be50f0215dc3aa8a9f05ba137c2748bdb17c602d4268947c85bb2f2419480990bbe2d7c0f3884f0c4a4aec3f287fd029a2f7c08c811f023a2f4c16e8b9a8ffb177c5ea86030bee2e6c5a485958736071222bc3df0b2901861c8838f07162d7c1c28bd507ba0da41ef83d70c4e18b42eb85d30b9a2f645f0816f09421fcc3fa92110fbe1e8c03084570b2b0174079445796be2f7458980f3007e017c4628bc880c32d7c5ec87fd17aa2f840b78bdd03ce2b2404684eb00c2044c5898d931b4a30742b8874710a22fa42ca87791b3a19a4a0f406180c205940b38117004e115c2aa850c80c300fc03080e105462f223fec0f51636059c9ee803f00ba2f24564808d09d60a8c07044a18346068404680f516362b2402e816680a318541c7838b01a230ec5ed838517aa0e6c1c88b5f02d6079c1b487fd1006484448781a30342310c2508bd716fa0f8c2eb85d317b22f74046805115912df62c085891635128630a838f07160e445af87a701a230ec5ed878103ce0f7c2b9862509de139c2768ac917b22f8c07785d70d061b7c26484a08c2b0e3c1c580d118762f6c1c28bd507360e445af816b07be16cc30a85c10b762f745f085f9157e0f8c5ef85850b022c4c5eb811d065a070c3ff87df163e187601f804501e62b22068c38f070a0e2c5ea839b07222d7c0b583d70c5618c406885c50b762f645f08aad09fe13f42798bd715922f8c5ed8645013e071440086950287534c34b86990ef22fa2068c4dd071e0e141c58bd507222d7c0b5878103ce0f741b480d10ffa4aec908884f034215cc2b4857701ea2f5c5ef8b1309f607c45be8bd881a313743178bd5073605ac3c081e7038a034490888510ae615a45eb8bdf1556140c5ed809f159103465ea839b02d607140e184dd0f020da40d181a101ea214c58993770aee050c5df80d111de2b24282850317c62f5c322861d2aa931165ea816b0f02079c1b48bdd0ade214431292110f4e068407a8853163530ee1c7838507162f541cd839116be05ac3c081e706d20f7c6258bdf188a30ec3f79211120a4aec44f81c50132027c56480f1007e31445ee856f11d6214458984e100ba2f5a628c38f070a0e2c5ea839b07222d7c0b58abf03de2f843008be90b431d1c3b484ab0b4131161c5838f18962f7c1c88b5f0b8231442bc8bdc98770e2c1c78c4b17be0e145ea839b07222d7c0b5878103ce0f741b481a101ea31145ee8b1b0ade07c4429811900a230ec5644c4587160e3c6258bdf0f020f7455f81ef17c218045f48c450aee2c4c2a881f0988b0e3c1c2838b17aa1d1c1cd839116be05ac0f383df188a2c743b48bd90d2e1a645f18c538d06) (q (ReplayFast.packedGroup 6 0x237c3fc8ac90d86228c0d080ef0d3205ac565441581a60e3c1c5803d082a2fa43aa832b807a091c1c7838b00c22f5c1c88b5f070a2f541b483df0bae174c2e68bd917ba2f842b6832a846f0e3c1c5806117ae15cc01e824707222d7c1c28bd506d20f7c21a83e30bae17345ec832b17c103561c7838b00c22f5c0288be309da00f42e981ef07c62f7c2c285eb0e0a509c58940d3871e0e2c030805117c600f412380d30b9a0f8c06a85630d2e190c1c7838b17ae13b41c88b5f03ce0f5c33696970d861c9c2be88df0eee2f7c45b85eb17d10356abc80d381aa129434b864300a200f41238061071e0e2c1c2839106d20f7c1eb8be1087a034c21a82370b165a5a21ec697071e0e2c0308bd700a22f8c276803d048e0e445af838517aa0f741b483df07c6175c2e98bd917ba0f9c2b6832b17d21acc5e7954d11be1fdc4239283086e03d458d803f02cd10d63168754846f2f742b18bd516be2f840b78bd717c613b40f38b13163614dc9418bdf0fea48442be869510a22f94a69954d0bce23ac564803f1599034e1c7838b00c22f5c0288be309da00f41c88b5f070a0da41ef83d703de034a06ac6970c860e3c1c5806117ae01445f184ed007a091c4df839116be0e145ea836907be0f5c5ed922b2af22f8405a85d303de0f8c069cbdf0b0a14dc58940b597ba15b427681e70bc622dc31288df0ff21e14a69928317922b2458d805b046d014601e8247071e0e2c0308bd707222d7c0f3838517aa0f741ef805117ca15cc05a8be9082a1a5c35486af0d5a2f3c5ed84e101aa10f4931864301a62f7cabc8be10bc631143128b9b0ff24a0c07a8b1b03e304c40f840d389c210142f488a7109e21bc443843503b200fc04c80a101a510f61c7838b137e550206ac38f071601845eb80b517d200f420a86a900a22f9412389bf07be174c0f783e317be1614589832d01aa5504931441587ae1de206ac391071e0e2c5af81e7137e0e145ea83690d521abc3568bcf17b60e64a8e92f90c760a5c3298bc8816b0e3c1c580b517b21a0c06a875481a7116c56440b5807a03541f180d3071e0e2c0288be500c22f5c1c88b5f06d20f7c23c84150be617bc2f58b9b17b62f7c0f7857f17ba2c4c58d811307ce10f45e987071e5a0fe431f80b4887b522ca8f80b902d22b2402288ea882b10541c7838507161d145ea441587220e3c1c58b5f03ce00f4123806117ae01445f2857309ce213c482847901aa0f8c1c28bd5073a0f7c3b387690e0a1a5c5ef86df03de15fc3408bdd1636044c1fc83e71e5d0cae27381e702de1d1c58e85e5188e2f6c31280990ff21e9c2ca81a31736023405c8ac881ab0e3c1c2838b17aa0e740308bd700a22f942b9803d048e0e445af81e707be175c3a985cd17b21b7c5f084e70d2e1d1c2f2935681a70e3c1c5806117ae01445f28573007a0e445af81e7070a2f5438180d307c6175c2e985cd0829034e028806101a603541c7838b137e0f7c36f81838d0254ca06ac62d2d2e1d52069c38f071626fc1ef86e124c61a049bc4051871e0e2c4df83df01a603541ef80d3007a091c1c7838b00c22f5c4df8657179201445f4863b0cfa1b7c34b86ab17b60cac2f7838f070a0e2c5ea839d007a0e445af87030e4e48541f195791212175c5f088a117b205bc3a38182882b2f645ee8be109ce49ca195c38f070a0e2c5ea839d07222d7c0f383dd06d24d9c3988beb17be158c2c18b13163617ac02483291072053c56487df28be313c453405187ae0b74028424787160e3c4df83d70f061df43c08be317d22f94028824705bb1c9c3bb424787be064e06980d58dc24de493140d38ca202d6340926280a30f741eb87790e6a1aa4328863a807b0e3c1c5806117ae0e445af838517aa0da41ef86270c520b740288bd9016a00f43c1877d17c62fa43048aa90bf62f6c5f0819308c23184b46846e816b18a41c7838b07ba15cc2b38be517be153c398403d89ce0b742ef81e7188e189404c87a70b2a2e6c2fe86090c0e2f845f48bdb0e8e00f2028c38b071e0e145ea839116be0b7431485df0c4e01845eb81e706d20f7c0288ac9016a2e6c1cd80d312220354123862509c213b45ed8be3155217e43418be917c21b7c3a38b16848f0e2c1c7838517aa0e445af82dd0c52189c5eb877d17d22aa42fd860117b6064c5ef8405082a317206ac6290bbe0e3c1c2838b17aa0f742b9856717ca2f7c39885f70c021c0c5f08be90e8e1d9a069c3df0f4e165404c80ee816b0b742ef81e70bfa1824303860317c22fa45ed8bdf0e8e1df41ce84e12a3a159c06a405187160e3c1c28bd507222d7c16e85df00c22f5c0f383dd06d213bc05a8051162615d40698b9b0bfa1824303860317c22fa45ed8bdf0e8e1df41ce951d01ab22dc26f40d38c52177c313839b01a6027c5ed8aa90bfe2fa45ef877d023a506a069c1c510024aec3d1884f07a6037a028c36907220e3c1c58b5f070a2f5416e806117ae034c0d080f507ba02d427785df03ce0f7c1238b9b10a6035440080510f462f9456880df17c60a8c341952b1791091e31485df0bfa1824301946917c22fa45ef8bd30e8e1df41ce856725c62f4206ac4ef0c52177c31381e7013e214c5ed92bb155217fc5f48bdf0efa159c42740d389de2f545af82dd0c52177c31381e70fde1fe41958905113e10f45cd809f17b6) (ReplayFast.packedGroup 6 0x1845f184fd17b217142828ac9011a13dc5ed850117ae18c426e838517aa0f741b483d701a202d444280db10ea0f942188489080a035606a8be081b7301c01e40b58ff2236c0d180db0157026406b4061807a18c426e8391071e0e2c5af81e7070a2f541ee878300c22f842dd80ab09fe13ec2798ac917ae2f6c2f180b517be54742b384050ff2229c941886f01ea034421883e5180d034601f804502ce2c4a05ac38f071601845f0803d015613cc5ed85e309f62f5c27f8ac907222d7c2dd87830c5613740f383d7016a2f942b98645116e237c0a140b5871e0e141c58bd507222d7c0308be1016a4a0c07a803d015613cc5ed85e309fe2b242dd87830c6213740f383dd06d21cc45d3870317d2155c1ce86992aee05f493a8145162502d61c7838b00c22f8401e80ab09e62f6c2f184fb17ae0e445af85bb0f0618c426e81e7070a2f541ee87ef24222414428857317ca1cc45d387030f9e2fa2055c38f070a0e2c5ea839116be01845f0816f0b7600f426e836907ae2f6405585e10bc6179c5ef8bdb173613e427a8ac917ae023415381a3287a1fd404c87a30ff603840228b1281570e3c1c58bd9070a2f541c88b5f00c22f840b785bb0f0600f431584dd03ce0da41eb80ab17ca03445cd80b5034a2b240468149034649345ef41a587160e3c1c28bd507222d7c01e84dd0f0601845f0816f0b76079c28184f917ae2f6c2b98461109e227c2ce41498f06079c04681a3287a484404c885129fe15dc58940b58b76079c4df80f52506484442885690aee2f7c5898131020e1feca33800a81570e3c1c58bd901562fa403083dd174e144a055c38f070a0e2c5ea839116be01845f0816f0b7600f431883dd073a1d1c2f280b517ca1cc438180ab0ecd02d62f2838f070a0e2c5ea8747073a0e445af85bb0f0600f426e81e707ba0da41eb80d1173602d407a8149121e22dc5df8569162607c45ef41498ece1da438287070d321a6c5ef8bd317b62f3c060948a816b17943a3839d0b7613740f39283016a48443b388510e061c1c2bb8bd3162604bc18840d58a122f7a05ac5c509ba079c484890f242222dc98385731592140c5eb4061871e0e2c0308be5007a18ac26e862f07ae02d427f84fb09e62b245eb8bdb054e15cc32287550cda1b2c46a8509112e2f7c20285e918ae14e205ac391071e0e2c5af8bd90b8a01845f287830d7e00f431584dd0c5e079c1c28bd507ba0da41ef83d70eaa19b405a877717d20e749408bc901aa1a3c332850917be15a438285eb01a249d45cd86990d362f6c5e780c1052103565af85c509ba18f43208249180e008c07a8509021e2f7c02d85690bd62b24069c08d24f502d63368bd90b8a2f9435f862b09ba1c0c05a87870c7a190460380f50a122f7c38c87150ad21de434b80d3034205a406b8a8527c1034e3f987f50f421a5456988bd1792468c5e740b58c5619943bc941880c31e0c35f803d0c6218ac26e862f07160e3c4df839116be0e145ea83dd06d20f7c1eb87310e6a1c0c3aa863d00c21a3c33286670ef216c45f4850902d20e745ef871b0bd602d490986990d362f6c5e784f5051a084c33040b597b217140f38909121e484445b81a10ad603d4a2b8b1280c319fc31d403d87160e3c1c88b5f070a2f541ee803d0b66183430b85c10b8a16ec5ee8bd917c202d45f4839d01aa2f942c183e30e621cd42fc87030c862f6c0698be30d32484c030890c81ab0e3c1c2838b016a2fa41c88b5f007a16ec5f085c117ba2afc2e28bd90c3218342d9836907be0f5c30a8b9b0bfa0f8c2c08585162603541968bd717be1c145ea839d0c8a555493f88e5054e0a6c4828ac9179e484c05b88e8816b0e3c1c5839116be00f42dd8be10b8a2f642e08bdd158216042c1858517ae2f9458980b501ab2f8c069c6832af102d619683d7071e0e2c1c88b5f0b762f842fd87790eee1c0c34b86170c8a555447680618d2a1b0c028c66d2af100f61c8838f07162d7c1c28bd507ba0f5c0308bd7007a091c0288be301a603545f4814907c6174c2e687790e6a2f8434b8be50c8a10f405a8bda82930e3c1c580d517d2034c0308bd700a22f8c01e839116be0e145ea83dd06d20f7c1eb8563029208dc2be858b17be2c4c58d87790eee1a5c3878bd3023e0c7c0a581a50fc2527c34a82410f0a2f2211bc38f071601845eb805117c62f94322814901aa2fa4069803d07222d7c1c28bd506d20f5c9638bdf0afe2c4c58d81130eee3cfc381953511ce3c74908835b034105261c7838b01aa2fa40308bd700a22f8c276803d07ae07bc2c1858517be2f9458986450ef21ddc34b8703286e509c14d85e9179e1acc5ed40d5871e0e2c0288be3007a01845eb832b07c605242c18be50c8a03520a4c03d06560f8c2b180d3071e0e2c0308bd700a22f8c276824707222d7c1c28bd506d20f7c1eb814917ca191411b866d082a17ac5ef857f16262c6c0898f3f0ec21d8ca9a94330d85105633681e707be0f5c45b8c45252e237c56486c311461a5c34c8bcf15960a420a4c56303ce15f42c58bdf16262c6c2f588a70c4a1f7c3fc81a102d205ac5cd81dd023218740a440d3871e0e2c0308bd700a22f8c276803d048e0e445af838517aa0da41ef83d70c86034c20a866d0c7a1d4c3bc83e317d219742c1856303ce15f42c58bdf163617ac45b8625252e)))) (q (q (ReplayFast.packedGroup 6 0x32b200fc4ff0d1d0046008801f0036005464e40118022333c0078d9a8023005c0088ca4908f12048e548458c6248ea059c239016520e603c948e8aa717f49ef44378aa610da2e4c41d2a2617e42e494c507c51ff621395d48ff70dac15e946b107e0d7a3fbc29d06e60f523fac0dd282e16523f9c5890b0a18c4316926a8fdf05b40d047cf853e171c195443580ba10d23e4c5f909e60f8a3c2c7730bf6180428647638bfe2b62183c583060d02ce10a844f004a4ac403384ff24a202cc9f4475387ae0f7c1454713890a098433d46e380ee58fa36fc5110a1e1694365c54307c51aae2d7848f09260214295852307c61aa4301933a8d53065c0c8838329491a069b984af268a512233fc485293119f605d95828ca70aac11f83d90515194613b93f68c5f2264485462782560c1438c4315804e0ff41ff84f30629187630e861f884a4eb230eccfb2001186617a94208c2f11440324615a52a0802308c151004614442878115022215441c485cf05c20ce4559460fab420452306c38905c1178624282632b2916ce23d96748b4306441d781948b3f1bbc374918a8b3b1bbc37491a08adf163c8e343ef8a664ef41f7455587be0f84170453b88f64722221c549088514e6434885d081e14dea2383ec88cf16bc23385128a6b1bbc37491628a3b155421b44df8dde1bb48b244a1a7ca0442244d59d0221119e31a85af010a2b1428844578afe044221ec0e5018910de5538512886b0ab4a5d4431877a30ba20ac12f03c10f4eaa981890722045a195d305011650e2188c05d02c9076627081d8849307a42e080f90f91091e90996cf04fd08de19f823e844b552405483a51831084e1d085f1038d07ee022831f0aea05320f8cb95044a3b620d2c3bb0eed068e16882d51f9505266d98b4d1b75051634595070d1d050ea7492bd29a5044e293851081b7527c14387132649035e13080730406202c404887d236622bc371846681ab15ec1f140d183f63f1205ac08d01ee3272055d4d325e62b42030c77d0d3613a493a40518ada0f9c91e403d871e0e2c1c2839107ba0da45ea8b5f03ce00f426e863100c22f742e080d500a22b24282850309f213fc5f18bd717b62f643c183e7015603d458d816302ce051401f805b11522f244388649086d02ae1c7838b007a0144564850317ae01845ee84ff17b20f9c2828be30f060da41ee838517aa0e445af80d50b8213740f3923f071e0e2c01e8051159213e45ed850317ae14145f1839116be01845ee85c10c5613740f3838517aa0f741b483d70bde17a42f88be917be2e6c5d394650ef21ddc5f28bd30d2e1c0c1908645072e555490788e7053648445e781a1016e035a028c061007a0e2c1c7839116be0e145ea83dd06d20f5c05a80ab0c2201445eb84fb09ea14045ec8bdb17c6023498385ef0bd20a9c3fa8be917be1e8c5d3929f28ca2f9404c8bd30642035c1cb924480a30f5c1b483dd07220e2c1c7838517aa00f403080b501562d7c06a8bdd0b82034406b81a10fe61e84448805117c6036c5ed84f317b20f9c28e40db807a18ac1c5838f07ba0f5c2f785e90be22fa45ef8b9b174e522c3bb8be517a61c0c190955480a30da41c8838f07162d7c0308bdd0b820e1401e80b507ae2f5406880d703421fd444183dd015613dc27e8bdb17b2178c0468be100a222ca068c3d706d20f741c8838b071e0e145ea803d00c202d405586110c5613743178b5f03ce02640688bdb0bde17a42f18be917be2f845d394650ef22f945e9869706420e5c06d8be309fa1abc5ec8a85179e02342d8829902d2491206dc2a70c8a483a068c4f309ee2f645f1808d28764c1a055cb5f01aa2f742e0862b09ba079c055811301a22f8c3c186250ff206840b4816b1736036c0ee40d196be2f742e084dd0a0213f45eb8bd907ce023493d9375185502ae5af80d517ba170431880ab02ce2c4c068878318262f8c022850117ad034631884dd03ce49ec312808d0ff22f640d084fb01ae2f5c04c80d127cd02ae5af8bdd0b8213740f3803f02862f8c3c188a90c4a1e8c3fc8ad1015606820a1cbdd16be140427e8bd72a022f641f3808d1b3502d61eb836907ba2f545af80d517ba170431884dd03ce03d458d816302ce00fc0a18be30a0213dc27e8bd72a022f6c5ec83e7028a023461580b50c49050e58d83dd0c6203d40b3803f02c604641b48bd501aa2f742e084dd03ce1e0c0a1808d17b213ec2798bd717b6051442792bb112e214c5cd813117be101429d41458bd217c45ef81311735050e1538bdd0b82137407087c52422068c0b58b9b01b704c428740d597ba1704318860f0ada15bc2b8856517ae2f945898bdf09f613d42818501174e2f645ed8ac917c62fa41ce869901aa1284983816b01ea07c45cd40d58fde1fd448286952426534c38186430e65018601e863107220e3c1c58b5f03ce0e145ea83dd06d201845f185010a0a13f45eb8ac917b2035430f85730ace15d45f28bdf16261cc49ce954528a6515c5e98bc901ea0e5c151831d2c4903561c8838f07162d7c01e806117c613f45ec85c509ee2f6c2828ac90a022f5c26e81e706d2036c07a93070fea1fe43d181430c4a54742f180d482870e441c7838b16be00f40308be309fa2f642828ac9011a14045eb84dd0f020f4c5f280e12a8a011c5e440db87220e3c1c58b5f007a) (q (ReplayFast.packedGroup 6 0x532a736c08f0ce6553a72ec00703ea3972735c9ad03b226a272ec33f00ca090a725c9d10cde27526e1c5051b85383e04780a11696362a706c92d123624a44928df1880a2e3a6f2ca2309f628826f1c13b125a248448c8913023e2f126edc88703b1372e36986370cbe197415584f51099370e31c84f91b6e02dc35c47fb872e1fea6e0c64b21552f8e1538207063a2f8a6dbc1f50c7213e468a86b897c7011c5f140dd8f46222c34a80dd09621204a8c4b6996d216dc9b44db1807e02aa6d2c4bf001218e406385050d71039e25f80090506039c0634d9d8da618dc0fa865f0cba114411f4901a9ce171c480443d83ea0024155823f087a0a2a6cdc2ab051936560fa8e3f1c7a09dc72549179b2a260c05089169b2b02a404f891c9b273db42548e3c8caf04ac0fa86569b0b1414095800703ea35f49888bc88caf195c5e44d7d800e141428080669ad7408c11490aa9a7f07d47c48f7704ea393269dc009018613e40654d39808e22ca697c5bb0b6e25b24bbc64512ed349631b863909e613dc3454d15855a0a2a688c427135134160fa8009051a0a3c15680c4978f001c0fa967c912f225c29e4bc583ea2f1c5e28d04989f313c5c4893a978b08845e24d0b930604744a04d0583ea2f1c7ad82271ec1340e92b83e299f72d7c6818227205933be31b86630a02514266dc1f519b6089c1148e6099cf09d413d90a699b707d473582211cf1332e66d81f5199639c266dc1f504ea09ec8424ccd999a41e266ac00919a9336614789e699ab03940614ccdad4e3a0a665c2771d41332683c82f51f1132767a582f51ead1c164f8870513d9325e5198705145d325664a82d105a63cc264ad0551de5324e2c18c8699231c143848a1e95032a043858a1a991f106c2c38b00991b07d49dc8e7099130ce4acc4c8782561cc2642c5050d69320e82180191bf932064e98fb098ff04841798a2906ae41e263dc41b0b122c02639cc73027931e6082819098ef408c16990b898eb0dfc16f4b0181b22c02639d35b18b307d462c4c718aca16d43c18c3c98cf07d425b84b9051d29ee2b28c67147523f61108e7a8d0b07d447e46758ce619d453d421f843e3be4342906898df13e40334c15982a31b6a02869f0d3a29f2635d56b1d0531a67628d8d090a3ab2633c56d0ace297a4bdc4bf07c5170e2e185c512f5319631b8639090a2d2c4598047123514be297816f02d626523e7ca51138e1f3c4b64c638f061e0453c4c6183ea2ebc63082290442423a630c1f518b6354262fc0090c72136499e829298bb1da4a2085eb1325316e5d88bac844b17c41124c5987560c3a621d58d1885315e1de80ca98a732a40cd8cfc977b08cc5e34b7d9966348c2578d1a890f2df42438bbc98a302747604c4f837214cc5c481211289312e15a86e080a317cc028432583d6159c1924c478b9617dc1f14c458b0e1152621ce471c9638f4722845d1c7d31067d48fb109523932317c70b0c5e0dda61dc049185f2e6c6a882231a3130ae2d683e28c5b17dc2b0862d0b611226244850e983f008c9434c1d9b0a09847364c199c1a1ba46f94c13892a19049328688907312ac9cb883898232d3416a82d31b29302e38794ac980f4b941ae848a85030cec14045378a6e51225fac02f084e129c9ed4be98dd23dd25f1c6492bd92f8601d88a297bf520c949941097b709d49ac80332415233615583b32a7d228e10691ab0ca1204e03b96448d4712bca05827d10262334351443b8876228a5ecc82511961d0c3534b85818a56a40634b8384f64dcc9d2925c8ed7004c9a841998f5e215c04b83f1033253e2243c22104523c0a1bdc5bd090d0dde385876a86eb0dd45f3836d18150dd61bd837706e22f52192c4ef10a103de192837501ee48b40d0421984320902243c4e7090d238e38080fd11c52c562f58b1497032e145c085bf0b822e0a5c0cb851702171c6084b858b7a170c2e28b84816b011405a448787ce121a5ebd37903ea09022ebc0b7294d12762eb849c97a70b4416c8f94962b1df493a438b87162c5224ec6830939060e0c1812b15421cd25e8c0f701f227f25e7c13f17ea307a5e4c2b904812efe5ca8eda975f2e6c5d6842f084e41425d3c29700864efa5cdcd072092089c80f4b7d99a62ebc66448b3993e32a411194131941014627385bd00a10d0e2c583430e65220e2de856d1152220c4594b5f8442088c6994b3983262ce469141938442088c6b7418383260f7c1f087350c5a060c3ad476b87461daa317c62f0a792d366e595ef1bf52d260388252963b379470a825f1b85026e3be85eb0e1649d2020c0410532026c06f4b1b8af615f4b4b4aa7a3a64a845534b17891e0f8a589cd2f07ca340c83c81f51a66090c22c8223159b10944d4461584461852565c5f90bfa032a083c30b0e3204ec08394609593119c5824aa7884a4c9a539c7190e2e0ec4b3948ed8c7e2c12474c52707c50cae14f832a905701bc41548e7884a4a8cab748c58dd234e245ec3d907ba0d8a453c4f50a060312452c4b908e5228e31f841b08322bb431f8762881b109c00a802f081a11a4299858f2775136e61484db070606da450c5ad120522662c283e28f6b004c3da4891899629ca442c0d90836544ca2e83e28cfb13e433e47d38f1e1f4c09248758a820f8a1a0c021068121cea3c851290e317dc2d848538dd2) (ReplayFast.packedGroup 6 0x18dc33a821f160a40b45a98b0d15ea0b4c23e915aa37b121498451ad8e0217628d5c9bd06e627628d2c00700ce35f46dbc0e51b6d464e35b84f70d793c0e27c84f309ee3c0a8c5c9fb0d3e2762662c6e9198945f62a291778a860c4a8aec5f3038d40be0fa80bb051d361e0fa8c3d1b0e09dc6c4502183ea0aac11f83d90519400e817827520413b2e131825d21ed3a164de891d011e27825bdc067156613e45bd4be183ea3c646cc900317c1007e282801e9ccb3a147564e6183ea39847328e7d16e238ea666cccb05a6333273ec1f51cfa39ba666c1f5199a3b2a8a6c3892da1442e06c86caa1df15ec28183e299cf30f467390eea1e727644fd80a913091be601982f30df13dce17a82f71ee543764c38a110152276a86dce991996278a869cc3d032626b4054897ea16718dc0fa8243058a04ac32e50a7883207d484990a11d0e109c7398e8584ee3a12743c1f51cea09dc74350a1947a1a7451b509383ea32d413b8cb2a11b34cc13a8cbe86ab29e41aa508193be27b432589a09d2315ec2be863703ea090c1628b1b0cba0f742af4e7d9cc609dc7304ccd9d2209dc73e4ccb9996333245cc56d11712b7e01d8ade9d8306cc08285109d170084ae6497b818a13444bd4e7983ea39e476082771d1541560fa8009018a0a3c0c9905519b63144658822319652ce68408b38a10b13cc26c85478a8e0f8a840c00700ce514400480c320aa417c4d089b50d3a26b2834cad9093d417e53c8c50a0b7001c5e3806507ba05da5f0cf0117c23c2a48bc917131e24a404e89e293132624491809d13b9415648b9051987a278a47ec8fd1985064e0fa819295df002406180070c6e019c33087351672501c53c8c51187a27644ef891d008e2bba628ccdb197d2ce631b8661000e019c0fa8c5114f22ce482f4c518c6e198400480c312fe24644d0835518a1412613490490d1541362bc8510a0970f8c2bf80ef01da0adc5594d1583ea3452824c38f02ed3be617a8c8a89371c5c31c86bd083218dc0fa865d182a090c24d89bb134a26dc1aa87071df140b66e38df705a6388a814c91f2802280a80fc70d0ac1407631b96b12d79406e32e8e5c9e07001c032863703ea1974283824317ee29e4781434584860d12290c12b0a421cd2643c57d190d403e92381a0a0073664778825d1e1540060fa90791a0209746504fd384ba328a7e6c2f305ea58623f1ca1b0c9628320fdc1f5000e019431b865d048626944d4893d12320d544da8045234a347c6a288df05e61f8c0fd4f2983ea3ca27e5c29b054e24726ecc9c913a21a644eb483184d207d46c68de91a7220c46ec4bd196fe2f444b24fc9811e2d2c3df4fb1820a05827d7c1f507720a325dbc63908622edc0ee4c95992a4474980903692b30b8c4a88957128625244ac894d0dfa101464a911c9f4b001c3074f9f8c6e07d492a8243057219727cdc3bd0b161c3c07f4f75885a26a27b7ca1113b61a7c50f4f6183d607a4489439385c60e4a159c00905660aa40634f5b9b5e0bcc6fe4c3d84fa09ec83c45b58b6a30f25e8cb7f17a2250a7abc1f52d7521e60fa90b510f2462267eccfd17e308cc48c8bf1127933f631b866315e628144d189f713ea2e7c3258d3306ae33f25d0c1f517422f044d44751940a250c50389fd0ea225927a0c27513412b5eadc8b9e8bbb04ec38c85dd1e82255c4a1894f128a1bfc5bf8ad69e833d0450d89f314261bfc07d8f449e8307d408f8f77177e2fe45e889648bbb04ec5368a1514be27fc37f85dd15ad3cfe7d48bf92d5d3aee75d89aa96ff17745bf894e9e7b07d45798141090d3cb6003811105c53be677c9192969b2f4c76d48b198222d344588dbc9dab001c032951303ea33bc76a82331e5332849c48c9e8db31b5415786d89be337c44a641939672064c810822720bd3c761eb96329b931c6c3984d399b9237a412f8e20812334e404889c69e2712a49ed4f03800e13d403286370c721a3c0fa824317ee08cc7818bb89de707d47794f039a1a32a44558d6c97ef13d400384f900ce2fdc49e4eff960a116277cc1f522e642ac87990631ae6387c77bc2211deb09745f04ef381820a3a777ca43147a1a6c4ef4c9183ea0ed49ea4a8199222a045364eed83ea0ee49bd449b83ea2ce424d905e9923324453887071429366e1da8b749acb07d41dc8d9a94f3359453c8649147d3596323864b147934260fa823303262ee42538d1b1ab2088c6844bb983ea35945dc8d1c832707d468781931a452fde2798bf717dd3ba632394369be325444a48df1127d06ae003800903553b8e5c589c49dc3010c96c4ebb936a19cc4cf40919a7202444b04eab9d763aac23e8d8a9dbb24644d489a3127a01145794d399dba022c69c4edd922a023c4b64e4b92420af44914e0f884e088484b4d398122249a5f9c21b000e019c31b86610c721efc33a8bf31a72249a33ac6751c951efe0fa8dd71b8e088465540918f7e024448d4bb18f7e50f23e7c7cf124d22ce0fa82b700b608fa091c56702451b6e4b0896b171d1b66004850509ee031c00384fd0c6e14041fe863908e6544c15a86d905721b6c7068d7d1daa0f144e28add146e383c4ef43c58c6e07d431c804718c22ebc5d888b316262ce46ac8d6d1a3e3594131848507893b666b6825f1a653b564d8899f135a37c44d44ed183ea0abc1464e71818e))) (q (ReplayFast.packedGroup 6 0x206255ccab9007645c401b926a95730294b0a8fb920c2008470e847d00e61e749af851d90fe1454288858f2d7d093e05296151c3a01cc7dc906100421e6a056c07f08fa58d4a9340a59d8e029403d8e22814b02946b88fb90c6e18d405690a91c3a093c76181ed259e45c4011803b2c2e581c1689608849f3ee412e8e8b20c102b670e80ad049e3ed455c8ec3006a14748b84ab988ce4024b0483571f7209740528d7120c2008404188632c16585a127c635006200e493140ad9f7209740528d7120c2008431b80030f22581c40391b32a4e086c10a826f049e58241ab82d12012585c01192a6814b3ee4830802124ca02940428e1d201202b4854960904ba0d5c0018791100e46cc29bd52725ce093a056c25d261d02969328fb920c200848e192671d8649947dc9061004202b48548221014902b68308fb9004249943c787bb24ce3b0c31a853722e22ae42528e1d019e549c97380ac8a6f499c76191e310be21ac7dc9061004218d42138536a4cf49948f1885f10d63ee4830863503da020c8b88427288a50a28f1ce1d23c601bc71151e38c6a499c76181ed22e2478c854803b1f724184010879ca3c758249338ec31d8e020c4068fb920c200848f18d7124ca545c71151e39d8e3ee4830802110c63874b0b825d23c5499e9338035006245c4935c51d1f6935c66b8863d1af1499e7dc906100421e7403a8e2388ce402270ece1d1c45499631a8029005e498e76181ed22e12d2612e8b48a4c3098cb54525f8c0604c40ee4fb18b0a3ec292ec57f188d476e2be906589fe311a04dc567013530164d0800a98030cfc02d921c97ff014c02d894300152f3602d8136838717c40e14af98aea15ac5e64a978102032a3ccce8d06b23a7a2e6c3330b9904b62428263152e07ca053c6650c7a4c52052c07704ea476a051c03101462be409687d9240e029c3ca40a3814621ac20980a9014a1e648d440a3a3fa545405191a897cb12040cd80172c1d2f7601c842527b52a2626383e28eaf1bac832415fa4a6057a01ec03d0ead1f0654482148e031f04a1246fb8df62f745ff870118092f7637f86fd18011bee5f38be50df62f72928c07500625032927c0130032328a71ece3d006e493a71ed2511c7a00b46575251806600c4928525b806e00cc7235253867e52e2928c02919b9493e018802b19654936374917aa2f31ba43769178a49747043c891b32c014246111801d2386576283ac25f170505be0b782529ce7198cb49865c9ccb41d47328e72a0eb41d413a827b212112262448116a49316941f152478c0e06ba560c58115811d3e14f808f0e9d49162f287688b97172c98b85b082932d3c0a48ddf06b637ba071c0e32a31173615594e08ae3009c96642018452004c10043d38b9a0f4a123c3a7048d09262b8824881af006406b490780e2241a2dac5650b69184e038861282fb07ac0be4f0389ea3c0a666cccd1cf9436e14990da97ef13dc5fb4c9da32632723dac02d0f6918be2f5862e970701dc5c14c0780f6301a3fbc3230fed1ff600a87fc8b73178c2dc45e180361782232c03308c948fe01793f09373086c4dc4a9d8c562a7291ec0772cf501562778054a4771994b635193823259726e5c515232536766e58d9c92030df44804ba789ca2e9a3f7c07f2c8916ee2dd87ee8d0301dc340481980e620621c3c609070d2c7e2b58b1ea2bb0ea48ae4a7b8a2a29ea020c4ef0081127627e849c882b0ed420a523980ee4dca2cec6ed0b3930c61da8c3096330abc58c52378b061cc2576c63f15d92a3e3208a8ea45b01fc23452298bf25b62611c38529691f262e587c8878f16046114101802e04021e0c3c1078d489e38c86010e2d481603f9204a43709d4254956124364ffa8fcc02f23f25582787c57d07c5367e6cf80711e1d46de1688e6e9f9300b4b0d4ed987720ecc09b434585c60d125a0c0070c6e01945e3902f0d62197233ec03f008a012433e8f9f123101468d6893b1292253c5a0895b00a2252a707c31f065a286a12dc25b25f1343676c8d0c828f07d4189893b028e25125d7c14713152c760fa8c611c1e2eba245c07b06ae122c8db4a45948a263404f8926908f2e3c31c800908e62c741318261108e40aa628c9811392027c48d4b1d8c7200242398b8f16962c74339c4a914890f1631b84f70cc2001c27c806703ea0f1414789a113d6277c3248c50878b001c31b84f307fa13dc33084f900ce036425c8ab70ce6267c4e283c5123519ce31b8661000e019c5c786731f9226d44d4891913562fbc216808f28013f26003863707fa1efc58892268ce7001c31b83fd0cc2019c75d92271f9219cc4985227800e18dc1fe863915ba0f14493522596221efa911c12b28e1307660e825d04be362a905c1f5133e27146288cdb18b548264d089bd13c23f2448e4d2d962634b28f0c6390d72141448b51dda00607d413a90af2146426c12f84a91391400e61e81f520053aa61378e7d23ba361c8ef89c71d5612042428ea8a3bf09741318e8ca3bb3b1475e88ab1061474e21384250155472e8339059094e414a8e4c35710d9471e4df893f01f6272a8d6c1e503d224ea8c9d1ad0bb21bec5024dc182a206da53fc0d9001218e41f18c85232607d453f4c85897e32144bd4a7f875a29fa22bc57908ad051e0fa8bc5028e046c5e0895712920bdc1798dc095eb) (q (ReplayFast.packedGroup 6 0x5bfc50584dd07421cb4211912903ca178c25485910b323154961472d83ea28849528451007600bc68b445582de03642d885fb0bfa17dc2a6893908aa59422cbc16f218a0d747f9445588aa1c540958aa502de0b94396859714621d14541459785ca05bc2cb8737146520ce5128a5d0e76296a396c0d903ea00243aa87590e5a0f5c1ef828d0196436a22ac4550dd605ba22ac1f513a64222222c44502de0b9406c81f50c723f6c7f69109217e41ec512884b0b6217ec2fb862b0c5215345149107094e10148878a210d6a115432a8c970e2a274a222c4451f8e40e22cbc73f02dd126606c80070c6e0ffc200857b18351116222816f01b2001c31b8b05079a148c17188331d4e144c43e859723ee28044fd87470e8211845048a0713f218043aa849911d120ce171816f05ca03642d885fd0bee2a6c0b08bd306ca26144ff8943023a3d3c1ae8f7a86cb3b6c0b7883306ba40441b24edb8de2409a5e9c2e3000e00244fa96ff145206a408e8edb17a63d72222cff5088a3f1c0b780d9000e18dc58283cd0a2621f417191f70b2e28044fd87470e8211845048a0713f218043aa91e70ba1165e43e816f05ca0b64865884b0b2d47de0b782e5145627d42cc901185b23fe27e3c16f05ca18dc7f890c306ba2c1478d82e323ee44a2222cfc71fea05bc17280d90c6e16c42fe85f7160a153417191d920223fc48618f1b088a44a28fbc2d913e9476617182e51fba32544fa501182de40448e1c6e7219540460b782e5202246fe1ae9660a02301fc1718009144a28a44fa84a9081655d4065826f10d93fd67fa816e9f8f05bc31b8b051f8e3fd637390409f8f05bc00e86e71e453a9e0b782e51f8e409c425903890fb05bc1728ee710963c2a404c6390d7a436a0b7c637208a05bc00e80211e4e2c1488a44c38a2215e42894443a4ae151421dc1af027105be6ff8ffd088644540b780070c6e0ff47fa90cf00f607d48459045082e353c977844f224244d401d91c32bf105be22191151fea3ff4867807b03ea422c31b847902de448401d84c30f6610ea261d0cf00f61e4221dd1bf160a3c9a0b7cff5219e01ec0fa908b208a001c31c843b226a1194afc8ea7101620240f687b710fa46cc896809702de4762221cff51ffa433c03d81f5211641142618479082e353c808803300763a9c8908443006e3e62221c0d908862adc2ad5011a08a3fd4867807b000e4042261d0451fea3ff4867807b03ea422c00384171a9e130c8fb90118f22000c8e087b3058e40428fbc1f52116411486780d90c7200cc01d80371d4e44847cc93ab088644b455b92c91c62202cafc9134898707d484590451fea3ff4867807b082e353c0048639090a11f489d912d08e647dcaf195e51d4e00ec2619120a3ef3fd40fa908b208a433c004880b105207fcafc8651043644d48a082e708a634c2808d1bf03323c9a562c511158a144a7fad0cf04ba41127e4c03b085a47dc7e44fe39fea4044b3c8fe2a0230d641ab90109feb431c89d835d1fe92f6e12e8bda84ab01fc12a5281839a0f8a154c2a9051a0f5c13346bb8cce1aea36fc6df0b56144283bc3b10ef12a4e27b8501152509163208667151e091483b868ea4f7190493cc6670f0d2a2625c8a88a0ef0e3caa94e779cee09f413d90769cef39dc13b8e888dbb53f454986dca4eb15440eb8a988a4f141406341138b4a044a237c52723460f8c23785129a6319a42398475096e468a54dca9b027932f665e8d1d04ea34c2395d12d0e9644922e8c5d10e5549ce0129286a4df2a841f14053856e13fc02980f2a4db02dc9ef488990de2222935c52323453f7693590c12c463f72935d26b24a20d74890526b9fde0d6480252678336301a932c52b0a19498e05c80649ac335840a08f32a4a30d6c1ab90e0872709a41c948e98af223a2924c3d9047d48ce13182d92b2915660fa82428a8f15642a3521788022ac41ff4b1789262c5a24bc667092e12446238ac288df17dc2ff846e914b020c45251e789321124012931aa3c758f40d051df8a920f8a804c44907f930be332944b0d9a05122b7d46f0aae14542b78512882f004c20b4b9b985e2e6c8048229211d341e00d84851a0d475e242942307d946c63bb828b0d79468e2d59248a2e3125c24883e2a15357247edcfdb06ba0d647f64fdba4663f6a37cc3590df1418600d937d07d936fe12e86fa9a0f503cab14ca5994a00640078d06994b36fc0098ca4a01308845cd4fb99a5632dc13a8d16809f00a40274c1d983a36248ef8e628ab7106420e855b18353ed6130825f1b7d3c4e1689606814f12540534ec79052208c3db88c1012a02ac33c4ec384ee46c4328480d84ba01c4406879f23ad206603f825d08fa206400c882910461edc42e8807012a50a402381fe9d174d8c0794c6b84ba31aa6d5c1e70b8e500a6d4c2ab234508ae2bb87a10fbe54d4115814e8eaf1d5c8314827aae216041f146f384be209a2d9cda90b6636aa327c6f30c9d388e6b88e1d9bf61b9c6ff4d718dd21bbc71742fb806a01e478942bf85ea0d5c17d420f857e083a55cc2f508d30d6417d424f84fa479c90b9250815b1e7443f8469272223d2052cab921523b1c05296151f7241840108e1d08fa02b48b88d7110ba21f412783ed080e4ffa6b8c80b1052549c9738818815b11f403f80ad2592086c414821504de) (ReplayFast.packedGroup 6 0xb94004863903c60b6c20584730caa15f424b88d28cab078c172874305b600242228639081611cc5588a21145e195424b8c4709fa14a41348a2d1386191443e903a8cab102c3a182db0012111431c8473156210642fb82e503c627740fa85430a8a06941898a3314161c1c7fd90cd2112447c641807b007621b2205c2e503c61d0c16d80d90bee14245138637000e0f3429989dd088a07d425292292c9e2aac6338a23146628841f186df07ce15042be907b220e444ca9b8a2e85b70b940f189dd0e86111406c82db081617e463385c985420f8a205c2e503c61c14519874305b6323c5148445001218e42398a250ea213ec2e4840b11ce311432a8a2d0d6a1a648878ff7219240fc010920291cf1254469c269138621f48139385207921f640890c704c6377a408c25f04ba37da2e4c751083e0024222863908e611e43a182db191e078c0b782e51fde430481b943110522174a149107092a17223a8c1e305ca289400484450c7211cc514874305b6323c0b78a21080a3fbc8609037286220a442e850f08f214542c19349220e123c8d147058e860b6c64782e503c628a44ee8445001218e42fd964f08e6289428783c70b0628848b884050b932e3c1f9c26913850b6e17281e3145227743a184450c6e002431c8a2f05b617ecb27957d0d5e11cc20e8a25145a143c1e38a210cba1014322911885b70b940f18a2913ba1d0c222816f01b21c5464b8ffb219a50c441288291022217416d85f918ce0f8c287926b14ea495ca6291131442128cb4a911e85b707d484490431452002431c8473083a289423c911f08161014ab09415144250a41109133222635341f9937083c7078c16d85c88d0729c42028a428b931d0c00484450c7211cc2d5886085b7078c16d8743088a05bc06c86370bf248a428785c913e21cec4f786830b060f8cabc84f724f11a0e0f189e705b605bc38a87051ff60d7486645c982de1d0c9148637000e11142fc80d90a1e1a941fe8fdb0b923f7463383e324ae2d442c184a305c60d942cb842513ed078e16d8743088a05bc06c80070c6e07d429985f70a120f347ed81e3094a48a4555882718ce0f8c36f92570a8215142be8fdd0626128c2cb947b084a29e45218a0d147e2b7c2f1c7072111128e00386370cba198c3589021205e01920f1c16f0e8603642fb8637000e14241e68fdb05b63b6c22280090c7211cc55884191fba078c35e89e313e2277c39d842513de165ca3189bd094615f41f1917109fa3f8c6369260894718dc32e86831ce5078e3a18009088a18e42398ab108323f7423c8edb02de03642fb8637000e14241e68fdb004214cc16d81f50bc60f8c36f85450afa0c4c0f18425154e290c5068a3f0e0e3e5a0f1c7430bee111476d82db02de18dc0038509079a3f6c004863908e62ac42f1863701b21d0c2fb83e30afa2ac42cb865d24ba001c28483cd094612849f2866d16361a0c0f183650ea1178e20c8fdd001218e423981f50c62124427e84ff10ae05241348fe30d6a1094213826313a2246c1478dd9013202aa16dcedb0e8611140b780070c6e002431c85fb0bc614241e68fdb10fa11cc55884191fba0b6c0d286df0a861c3442b8529084a165a16dc009088a18e43a185e302de03642fd8637000e14241e68fdb10fa11cc1c382db11ce234c74148e782de1d0c06c85fb0c6e001c2f18509079a3f6c43e8009088a18e4239838705b60d7472a88d3922e13fc825487d81b21424914964f1556209e4f089e507ce277a2f1c7430bf611140b780090c72143c43084730d4a46fc2f146a5801218e427a88268bc73f6400484450c721d0c2fd886108e6593c2f1898302e2143c2e48fdd03ea41cc01d8637094a1d7476d816f000e0ff44ef8fdb084a0084862879d0f1e234c9ec86bf0d5a1a9486448618e86143c2e48fdd1db6111423583c710c245c442b8fe3029209a41318b8a90c31d0c28785c91fba2d4417183652d5d215e8b88fe3029209a4b5647ed93c6279c20289de8e87115422245e3877a52dc264949a88ab002431c8ac4888b05bc172844508aa178c3968ae90e863fbc42590c08e8714442bc80d903ea54ec55b88912d0e332c14789f113d21d1c4ee472d81b217e42d845e388aa036488b854d0b62178a22ac445094a0364003863703ea2ba429985ff155616c475385110af20f8c27983fd08aa3fc483f91092c8600ec9a74455888a03645748aab0c6e001c2ff85b10a2215e41f184f307fa13dc27c85151d4e14cc252816f05ca21f401d841310c2219442b91b310f64d047ec8fed245a4ffc01088e70fda1cb423e8923145a47b4a00444582de0b9422a8ea70a2211142f1887d0e862894515859908c23fbc511854d078e10623a1c5130a2215e406c8fdd0e8615345ad841890fb05bc17281f51f9e212c83c47438a2614442bc816f01b207d47ee85970a9a106411183e30882090c3a489b28bc70b940fa907f222e1d0c8d7953b1f1e0c4c89582fd1415111622a85110a2a144c29984451d4e00840b782e503ea178c43e8aa5109641fc4739122954b07d483988e7218921f60fa8fcf11ce3fca2f1c45502de0b942f187430dce432c4258ff88e8705bc7f8835d21851cb63a4816e8bc7115422282e5144a0b9451585110a2a144c2998ea7004205bc00380090dce1d0c39e8a3314620e1ca32860103de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb7f80b501b218dc0fa826f0ea6102c505811b0ea221cc03d852f10e225a47b28f791c9e06cc0198b05239200847d14873816a07d47aa8c9d1c7212a4a9d8f5290e30c5c05a82e501b218dc0fa807b0a5e212c4b48f6d24b63d7c0d991c9160a00847ce47519f023d342cc8f8a878f0c5c00880b5078e163c36d87510816215c83c82f31422261c0b98fdf1ca63fac25487471fba287c2a6953b0349215e2c785130a2215e405a80d903ea0d5c1ac90071cbe3f5c1798a11130e1184254809f141e3f7449084ff1731102e0fa840a8ea31b6c2c78317016a07d442b835706b2401c72f8fd705e609d486e89e30ea20c4a42bc6db0b1e144c18b80b50c7241e4179885706b61d1c72990dd28ca1af44f88861987a3f9242bc6db016a41e4179858f062e07d48758e951fd643740b98313131e1d46a9d84a91fb91b6e05a86db06ae0d6c7c546db816a3d341ac8f58878f0c5c00883c72b1a1b6c3a18a57132a027c4978751015227a23a8c1f50c720a3c3a8944d1a291d468d381f50ea602d41728ac705c22eea3a1c0d910e11b6eac68011016a03640fa86390a2610742d88fdd0bf61b6c1478753234e1a5c35a8ac70e361d0c6c984a918823e0455c8fb28e87001c0048a5515c629744a6856b0c5d1b6e31c86bd088a12bc82844459f7a0d647c243c7862e004405a80d903ea18e41e385b10a9a17ec2fb8fdd088a41e40f195592ad21af42358521104209f42cbc35b1ca5148605a8fe506b64402235cd0b13cd111618b8011016a07d41ab8359200e397c7eb82750952078c4f1840baab255a21e3c317002202d40fa86390a26295c4a989950236285c189955928ca54ecab48a770d7a27a4054869f2b120d5c7474317ab1e21ca0f1cb8905e6313c59a410d982a245c66140118c72002423b858f08e60b9406c80070c6e07d42d581e307c62c5c556917109fa13fc20c8065021a06c400895810a120c5c3308bf106ca2dfc2058bad078e42a45cd89a6878f02d4589861d078e575c6ad440b85ca288442b8b9c878f2c4c212861d1aea314c6868c0686cb07d42438cd319a22b346674317800e019431b81f50ab2194c32e884d025649541ed9547062e1de45e88917182a38d2086c639001211dc23985ab03c62ab400380d907c613fc032917104d210640fa84a10a1206bc6f88139021a5b741eb83df07ba1d4c186823f122e2e245f88cae821b001c27f806504d2106427e863703ea04342aa86db0a4209a427f84191c1a001c03284fd03ea14a41218ed517e20d540458ee31ab1078e06c800703c6149425041e394ea106431c800908ee16ac221816f1fba18c405a800703ea0b8c0f1850f2d5e160c15e826d0626556438a83b7061a0ccc03480ef17e22bca136cb0f1421078e1718639001211dc2d5844303b6036400385090a86078c9f28bd083c707d418982e3016a07c44c389f304da1bbc10e416f94ea106431c800908ee02d4172800703ea28840d48a2505c647644fa8405145214242a18a27062603ec0f88a0a816b0b9406c80090c7211143a181e304de05bc05a8ccb06ca11cc35c86bd09fa17eca5b83e310c2495c5a8844317a50d960f180b5199605bc3a1844505ca07d400485f9245234c492b8b51088606bc1718bd306ca27fc4a18985023a3d9c7bd82751c8102d622280d9078e2a2492b816f0e8603640f1826f05b611141e38a8916a2143c17186a524520b9400380090816498c05c81b108d6288c51081a9124627d405a896888d703640b78743088a0f1c5448b51245206c41718365029227e44b2808d123d102e0b7874301b2078c13782db088a0f1c5448b510a1e0b8c2c184c92c3e1dcc17281f502720c4c5e98a8106ca2cb47cb43c782de1d0c06c81e304de0b6c28784450c7207b4172800908e6031c43083c709fe28845128a2907c610145a891d885b70024565416f83c609bc3a18445000e07d400486390bee14240b7846b05b6032c063838709fe419435e925d0a8a07741eb83d92482115c16f875085b711143a1816f08d6078c2fb850904de18e466586b90d7a13f492e86df0eee0f5c1ec82e103c61d0c003859682df1d0c06c85f70a1218dc00383cd03c61114004863908e62aac20583e324ae15040b78a8505b6239c2ac8bc707ba0ce42cbc1151dae165a473c0d9000e07d45598ba11f710b6e222816f150a1d0c06c85f703c6102c1f19257001218e42398aab05b6142400388e7203a04540d8859797a2165a473c4450e8603642fb81e308160f8c0b78a85001218e42398aab000e495c469d04b00c9092e8e3826f049623c443eca2701f627d22cbc1f51e163c0413a8e3282df11143a180d90bee14240f1840b07c615142a09257001218e42398aab05b609bc003863718be05bc15d94fd0cc6086c25093e505c6165a3a8cbd11e163c0413b8f208e0b001c0fa80092bfe019492442bb80120f6c15d95fe82df11143a180d90bee14240f1840b0dbe5a1c004863908e60f8c2a0925715560b6c00386370cba05bc1aa8a790ab22f1c25093e50672165e5e88be11e4105be0b782e50b2e44cc897875f1465195631b865d000e07d4032824306aa2fc46a2440b801218e423988a5096e332a16dc5f701b2002431c857d07c60b6c69888a519950b6e06c85f70afa0f8c13780090c7211ac8ed84fd018e1ae466541e3888a) (q (ReplayFast.packedGroup 6 0x2d4027835705ca52dc0ed841514660464317416da92e0042084c0d907c613542bf85890835027e2fc8258809f004405a82e501b2001c31b9257292e0f8c27b84f509e60ff402785b118ce12dc25a809f13ba04240b690031cc505b616981658dde441204fc0b5013e596a084c011096e319c27984f905ca03644918a2313ea27748a68969011a361c6f4409fa0f202d400884a50c6e0d6c85485211fba3a540108c3d007601d4b1d878f27b243d2027c01101b2495ca4b83e309e60b9400486392a06144418b852f013e013c0b294c30212453419d950d1a4a25a44b08b091fc505964fa898502e6280204fc0b505ca596c81a902b0b3228aa027c511016a0b9416882d3220a0d6c51589690b3204147864011816a0364008809f02da013c0b2854d2cb60d5c1ad855313de24e44c7816b12de453408289fb05a23c522a6c165009e00442a68feb1f8a02d417289390b2e27eca61828110661544b5a459785a63f9a2a6c165013e013c00880b503ea0d643788e5f1fae09d44f18753234e24e42a6810913f60b4c80c454d816a0b7c77582d113f5059604f81651fba05b405a854d0b2e0d6472f84a9200d165e72984a91fbd15361ab835b21d612a474a41658a9a013e0b6809f002204fc05a80d90b2e0594b2d835706b641e48758e952b4a12a425592510a421064ab3841f07c64e6c9d0844121522d7c5d58021009d05962cb80d902da16c404f8011016a495c18b83e30d3e0d6472f8165200d1a7e0b6809f0022394c7ef8165895212ac7ee852108324a2422091e1234e05922ddc0212151165e06c816d0b62154c52b809f002202d40fa86390a22144c92b83e30b2e176c7f58e5f1fae09d44f1828f234e16ec23f86b51792403411189ac8b77004406c816d0b620c5c289809f28ca069442b85570db5165e00380090e8e1d0452e8a5b28ca530c57182bd13f5154e52b809f002205cc18b898e82db027c00880b5001218e4239816d078e0964248826902923f8c4e482632cb62caa10cc5971d2905b631c800908ee00440b685ab04b1070e341869f0fd905b631c800908ee11cc04f801101b207d4315863109fa13fc24884fb04d2052420c8fdd02da0a3c3a991a70aa61ad40da81a5077610f48d2921d0aae38344b5808b1dc505b60b68269013e18e435c89bd0a4212bc60e416d84d2027c31c826f0d721484257869d183a274204fc01105ca002431c8a2502da11cc23b809f13ba08642dd82590922070c1f945bb82da0f1e004863904b716ac23b425981b2340a0e1c257083a002431c847309fe124427d81c31c190866004925d0afe125c27f82691246270c0e1c0a11839027e31c800902da11dc23982e5144a00440fa828f0ea654144e1809f0d6a070c27e925c813f002417280070aa65bfc2fd83bb1a2a495c4919171013e30720e1c2e514520024003863902da11dc2a996ff03ca07d43a9950513860a3c34b80b5146621c43be83a914161c6c09e81210e160ddc6648f771ec6244412c82eb04b505b61728a25002203640038009078e5bfc0b685b10e8631ec2fd8a291466070c4388a0b0e3604f4090870b1881070e0b680d90b6217ec00482e5000e0f1cb7f8a25016a18e44ee86bd0b5202a4b34416d80120b9400383c72dfe289400880d91456144c2bf816d0c0251941f181c313ba02a42dd87730ef21c341ec83db0ea21184511852909fa13fc27d821916711d460fa8e771d7916ee06c857f07c6001c31b81f50c721ae45bc884d09fa14044d38d7d19b60ff420c8a2118b632fa0e1c6010012001cb7f8a2503ea0a3c8d386af034a0eec34b8a2d0e1a345421e8a2f19de21cc491416d8022144c2bf82e5145628940048007078e5bfc2f880d903ea18e4519875107520a3c3a991a710e21a5c35a8a0b036624244879211100605b40b1851101ea0424082875913ea25a411785ba83670b9490987030e0e28bc91b851082db04648d381f50ea60ea417280d922ba070c04f816d124625a421a845b11664d940d94873934e027c66d864701550f1e00889ef062f0c5c098851280230b9400381f5001218e400883c7125e254c4ca86bd10e62894b7f89dd0b5227bc5158fd1147e440487285991fc928fe17282751cb63af44258ece93df03642fe85b0932b07d431c828f1db22dba439c3c712a6004431c88730d7a14824a9d4b711cf04e4a32813690e702d4473907912a60d6c8758e95104221ca497c3c7002202d431c81b9027204dc3a1946510e21af43a8852111ce24bc1ad89539fbe394c61e8872925f41e47f5882102e627a2473c0b503ea0d5c1ac90071fae397c13b88738956278a290c0b50a420d5c1ac901690e307d431c828f0ea6469c56386b48ea30b94512863913ba1af42d480a91cb63af4767884b1d1d0f1e00882e501b2001c0fa80090c720c5c1e381a9144a5bfc3a88a2b0b621d0c2a685fb145228cc08e856b10e2277435e80a9188521c60fa828f08161a5c317c62f14151d4600482e5062e001cb7f8a250ea2277405488711d2a394c2cc8e8890e30b945128009062e001cb7f875113ba02a42c7851310e2239c505811b10e6212c72348e785ca28940048317000e5bfc4ee80a90a2607d431c831328ca54ec35e85a92b12212c75e4871944a277405481f50c72393c740811b04ee282c5818ece8ea3163c00482e5062e) (ReplayFast.packedGroup 6 0x1094241804f1276093c83c83990022038c22a9229023a02d4004816d06960d6c6988c7d1d2a160c138927f1331110e127811d0db602d421a835b03763a5221ac4830169093e05a8357049d04260038009021206a2215c4ed0c8a50da0efcb89189e25420edc0e30022036426084b5157a143a08ec04f0022076c071801101b217fc08e84b523bd047602780110bfe001c06c811d15662aac29984a50c6e07d421a84f909ee2fc4330855724460d5468f8d59211a2b545f6411d802217fc0278443026e077c1ed83d901b22aac08e8007246a019427c842a8887004406c8aab0a66038c02784a5000e10d431884f909ee12d4032855708860ccc92a83db16e9110e003806505d218dc0fa866117e24fac1aa8d1f1ab242345f64435802217fc06c842b88860f8a214c03b23f647aa18bcf2d17a20d9208ec0e3009e004406c81f5051e469c6338ed9098a077c1f18139026e152c18740e3809e0044071811d0c564f7c18b842b02710c5e008872d009e047427a800709f2019407181f50ca62fc421a862b27be02d42058317085214cc0f1443585ca07d483c8d2919ea212c68e442ba34e07d476c81372aa20c3c3888f02885300440fa80e3051e047425d84f509f209bc396804f094a02d4172840b062e0bcc5058bed1fb9038e071811c83b7491c09c411d80220364a4b8ae910ea1352084ca29023a5bfa071c011009e0364315863101c6254c084889103b6407c5744317800e019417280090db62e940d48a21008a248a0edc04f002213e400384f500ca13dc39680b505ca18dc0fa8f030cba42cc5f88355174a347c65f8d750df234ca084c0e30c56004439682932a761dca071c0e3002213d431b800709e60ff427b84f90e5a02d417281f50c721adc14991af2a760c4c0ed8109193a282c4ed824f862e142a0edc0110c7213dc35b82930e5a54ec0fa91af0626038c27c80b505ca41e40ed86db02da0bcc7f58435142d076e31c86b713ba26245198a2d0d363a3a0b6d0790022129405a835b0a421b6c1278e948213004439680b505ca0d5c5168a2b0a9a288a071c01109ee18ac3968639296e076c35b91af0525013e008863901c6181ca5b93df03b610540988885009e042414984f70d6d013e07194b70022181c0ed8131082a1c6c9ef81b9009e05b421484a503ea10ac7eb86eb1fa910ae03b80b505ca09d401989dd058648620b6c0e3296e004430381db0262105438d93df009e02d483c8e531fd205b417a84b710c2276a071c04f016a038c215848281c7038c0278011016a036431b81f5051e593c63386b1098a0f8c2bf85890b16197438a8a650816327450d8a8114322834322900a8857038c0278011094a02d406c80070c6e10a403b842b0a160d6418b803324ae525c22a83e3245213dc27a84b507fa27844ef8fdd21520fa4212900d27b21e3a215c2e5131213e40b64429809e004405a82e503ea397c728835913ba09dc72d84b702db027c22a40e3809e004417280d9000e07d4004872d01c605b4b7f8a2b13ba07942f383a50c3e154c72c8e5f038a39446198591257609dc72d949715d2132c0848aab1cae137427c84f71442213c4918a2d085610a4055455381c60b940b685530021187e172801102da038c0278e530aa72624a4b84f9021105b602780b502da120e3778fea82db004402780e302da042427a84f315d214cc31b800707fa42a4285872d027e02d41ac86f106a20c5c72f9689004227a44c189e1006616dc40282f326a90c5e1ac82751cbd038e027801103ea0a3c18b84cb01c6120a274c66128a5038e2858fdd03ea0a3c34b80110d62593c39680070c6e18e427c84f509e613a449383fd149626345298add149a42a421a839b0bce474c2ed8feb200e038c12f943e8a1702d40fa966520f113a623c8637000e004427a83fd215213747ee81f5051e1a5cb27826f094a02d427482c3130e287c50b934303ca0e6c2f3877d0e8e16dc211935689d3004427a81f5051e09bc25282e9076649c49a191a51766187a265c4cb0976042221ac0b506b21d1c3a08fc515061444a61859714110c5e0fa828f0d2e0044358964f0ea61cb417280d9000e18dc00486392dfe28ac5198a2d03ca179c1d4850b08f216dc2748317086a248c0718739146205143ad450b85ca004451184f30907525c0844435ac9e28cc0fa828f0d2e469c3a984f9086a142c0848a21141617fc04d8a28862f0364336866f0eb628c2027c011016a0b9406c81f5009e0d5c0b683170e5a042427c84830a5e25a42a989890ea63b022a9c2e5009e02d41ab831700221cb4515816d021213e427b8a2d09ea18dc00384f307fa288c241854d0d2e14bc4b4892301b239b44e1838d1d81153649181f5051e27744c48e650ea211f423d85990dee3a02241c01102da0c5c08484f70c7252dc9ef81db082a1adc098888505250c5e0b680b5009e0d5c00882e501b2001c31b81f524ae11541f1922909ee13d463384b707fa288c5168a2113ba39941f38a270a1228a42b38483296e0c5c34d8a32890702d4027835705ca004406c816d24ae0f8c27a8a2108aa48a451181f5096e18dc00383fd18ce277473283e7144e1424514856709ee28b427c892300f60024b7f89890bda39f42a694530c86198410d86f32802120c94b454d944228b431b8a2f0cba191473c431782da))) (q (ReplayFast.packedGroup 6 0x269c0318a2f192e27d402192dd0596344a127c2e5009e28a40038009013e05bc09781a90ad6004406089dd076a526c51985eb0172248c14c860701c6026406c87032c3e0bfc51084ef008a037c44b87c2813f038c172804f1452004404c80b5000e0024b7f85ed013e526c51983a922ba200c487822f0e061bbc3b3422f83ea4d74189409f85ca013c5148009000e5bfc2f680e3002202640fa839507ae0f641db83b3038e277469d92bb1006243c11783130272027c289422f94661df451485ed03ca0364381961f24261a6c5168657134e0b843ac829713ea08bcb69416f83ea0c4c21883b50e2a04ac186416d8012032c1d98d0481c70464027801101b2002431c80e302da093c2398b8509fe0f8c12c8b5102dd093e027811901c6143c1728a290022036400381f500122a2492b85830352587c08f8313141505b631c8009098e096a071c2e5009e28a400880d9000e002457485130b6227bc16d96ff1a0a04841d98a0a809f004417280070c6e002402789dd01c618ac31485ff0bee180c3008a252dfe34140628a3307b20f6c1d98a0b02da1a6451686e1049e046408d894718020c444818c870cc5093e17280e30bee28ac314863901b2002456181f5049e15447a58f790b323db2127c2e501c6180451980110132002400386032dfe4574401890f0bfe013c4ee8d050766282c1eb83a90bee28ac2ef80b501b20bd43b387390eb228c20b6c2e5009e277407185ff0c0634141d98a0b07b218045198009000e5bfc1d485f7145618a431c80d91586177c0088099016a07d40d98fd1121e0bcc401915c81c70b9402789dd0022036431b957d1466038c1f1816d144a093c282850301ca28b48108699134e09c63308192849f0b940b68a25009e2774abe8a330022026406c800700122e14062892303aa35940988ed11566269c0d48a2d00861a640558643032505b606c80e307c61374172804f13ba55f4519877d00220264003800915122aac27c84f709e63bcc2d88a21124628b451196ff145607ac15385b7075217cc0b68947049e4b1494f85730f8628bc95d812b22ba071429789690ada046402c8a26849f288c31b81f50c72023c0a282a9138505b60f58575008a189446d8ad081c70b9402789dd016a001c0fa80090ac615fc2be857b035228bc510832d01c6282c2a2816d205e3bcc251892300ca5bfca3d80450486046c1aa8fcd19b905b61728007001215fc02789dd0a8a15e400880d90c722e1493685111a0a16c41eb816f08e6490422b404f809e0044137951f0432038e0fa917c809f09bc00882e501b2038c4a3857f009e0864301925f07c60ef40b6421981b200240658d3b0bfe0f8a027c2e501c6251c505826f002202d400482f3040e013c4d38131067e22cc06140e385ca282c1378011016a036409f80e3026e300c0ea96730a8a0f8c08e816d0b620bd4515855703b62c9c13b919f0b3240520edd0e904ee4622071c2e5141602d406c800703ea0024071811b05e60bdcb7f84310c0605b41f1854302f31bbc85e416d85ca28cc137801101b207d408e85b114563f442d4869b144a13dc516411d801218e445284b909fe031a071c0b503ea2fa4027c0b5009e09dc7c3404f816a1bbc7de401185ca001c0fa8009009e04740bc947902da06a4b7f82191416046c008828f13ba365461e81db2dad004602782e5000e00240b681a9023a05e4a3c96ff0432282c08d801101b22aac51085ff01c607d425b83e30afa093c4ee91a72c9e2d0433e8717046a3372127c2e502da05e406c80110bfe038c25b83e30af2289c2be86371556001c3b18009009e06a408e94792dfe0864505811b144202d40fa824f1a7e115417a92291ed20f9c511424f945e1a5c38187170d5a28b414d842a8433013c1728007001205b40d4801101b205e45558a210aea0474a3c96ff0bfe038c0fa946508160c4c3888a3313ba1c0c51783a70be60cb410c8697096e484c1f1890b0af21e845138721064e2cec0c489f4843305b4172811d081627740fa8313002203640bc8aab144217fc07180070c6e002431c908508ea0ff451185091cca06ee1f38a2682db05e4299811d01c6004425280b501b207d400486db02da0d5c127850b05e62fb47ee8ab5096a151c147969e82db047436d81790a66038c00880b501b207d483c82f3043205b4147852104fa556c4ed8fdd062612d42a3416d82da3f1410c811d0db602d483c82f3002203640bc8aab0a66038c003863700122ad425b8fdd0ec616ec051416d8432047436d80b520f20bcc0bc853301c60044252800902da0d6c0dd8ab50fb2438210cc219016905e6008949702f1076e13a8f8482f30474071804f002202d417280070c6e07d400481af235a076c22a850f0b1e48a435283fd04e206a451496ff14460424510856b0bda139c22181791ea23da47218c4d04ea122c15f834a82f3013c1728007001206a408e80b52cce0fa40fa81791c8a3eacb268f6a82f301ec1f484e70812109c3c887e902f2171437685ed0ad614f4a96889d079e1f9458f444389ce013c1728007001206a42b5811d016a41e47bf8e3f1e9a3df4624803b00ea0fa43c887e90dda05e41a5c5c52a5909c607180110a1e1a9431b800708aa48a41fe81db009e06bc08e80b503ea002436d8fdd2152077c205831308d61c0c12784430b36) (q (ReplayFast.packedGroup 6 0x46418688f3066a0cc44d381a913ea08ac16a94cc8367027c172870f036628ca14ac247013e013c172871d0e2a0a54b2786ad13ba0a6c5164295813e013c38e87150ede091c00882e503ea002414a816f061a032c19986af134e0a94516429585ca289404f804f0e3a1c543b68a290ad2091c38186970022026406c800902320c1415f8a21052a09f409c88a70b120f8a14ac29503ea18e44ee86b9052e269c32c824084fb013c00882e50d5e02dc51682a71245091e04f8703009e1a5c17280070012091c51994650e1e28a4517827d186210c40d4830505521acc3578a25145a138ca1b86430c8e36a44d342a9886204642b4809f009e1db438186970022026417280d91b4a0f8c1548a25057e29d451042bf8bd210140ec889b0a7d0aa60f4843102321e0404f8703009e1a5c00882e509921ab405c872d145a248c51584f1085616d45108581144d09f6172809f048e28cc3878a2f28ca28a42b48011009e1dbc3b680d904fa07f409c82a91b4a340a154c09f0e06013c34b801105ca002435986af144a031451688b309c6269c5698647286909f600482e5000e5bfc04f824714661c3c517878128ca28a4381804f0d2e004404c80b506320cd41988333035204244fa89a704fa0e944ee86b30d5e289451684e31dd109f62f681e5038e1ffc95d87df10920b3445a4247813e1c0c02786970022026405a82e5000e07d4004875d0efa038c4ee8289036628bc38a951f2dfe07942f983a92426242c48789050f42200c8ae8119061a0c6419a8331109206a44fa82cf299906ce027801105ca038c4ee8289013e1c0c34b8099000e0024095871103fa28a408c85eb0366075cb7f83a92cdd06ce3ae804f0022036400486390a26143c2d88583151211cc8d184fd0d69038e3ae804f0022036431c826f1b4a1af4268926f009e004406c84d107c6027c2a18714813f013c00882e50c72027ca7a80e30d7a13240d98a0b2a3e2ba20d9c2e5013e53d4519804f0c72038c35e801109921cb451585e513ba02e4491829903d60364a448da507c6158c1d386b70efa1a5c05a81f503660bd417582072426269c48589110cae0ae43d092f9145e1c8c3908643059e090419c89f483670b9404f94f51466013c31c80e30d7a0044264872d145617944ee80b912460a646d294890d2e026406c82470e0e49bc51740e3813e0ee40718119185a0772071c2e5013e00440608a25016e248c2728099000e00240718c911eae366c0d4812b134e28bc1518ee081c70b9404f80110182289405b94f51466013c34b809901b2002450580e3170a06cc1f1945d14421514514837727f207620d9c2e5013e53d451983a30022030451280b7124613940f585ef009e18e435a877d0d2e0264004850109fa28842398a2313de28ac2db8b69013615d45148131128d038e616809f85ca027c51980e316ba0692071c2e5013e28cc00480072dfe013c00880b501b207d44ee80cb018634ec26484d10d5a2aa439694ad0eee28b42b18a2b14160f641ed829b0bce038c8c9811b18fe15fc4a340e385ca282c4ee83a5009e1a5c0088099016a001c00481c70ffe20043ef882f04fe0bac10389a7116648d459081a8813f0024172804f002203640fa875d013e038c50583130366032c69d84d107c609f451481390b16325a13ec0d9009e004426882598a8a0f8a0d9c00905ca001cb7f8011013207d404f80e314160c4c08c915d10060ea43be81e5009e0ecc141830f16ea0f7419889a713ea1fdc13289c281c7002417280072dfe0ea42f9875d009e1a5c0088099016a036431c82f70e161c1c8ae8a29145e200c2be812b121e32141f185f70365027e00482e5000e5bfc1d485f3009e1a5c0088099016a07d4909890f1006457408c831314160bcc0bc404f802202d4172804f1452038c04f825904fa1dcc51982a902da282c09e870b12bd0aa6172825904fa1dcc519804f14520aa464b870b02563d5c50542a984b209f43b9809f05ca289400880b505520754b358a330b521a647688a2c8553096413e877305ca027c51280e31f7607741dc85a884fb013ca6382e5009e28a404f827d1416004412c82a914661c2c07180b5027a257a154c0090c121dd41dd80ca84b3027c02780110012096413e871b0c121dc468280ca84fb00440b681d702dd096638182e5013e289402780110132001c0fa8009049e28cc38d871502da0ed40b7812f0352096493688cd1da2248c4d38063145a010c34c8d231a1e088c055425985ca004404f824f1466013c5148a250bd2026406c800913ba031c2d483a72426243444581d91442140c2c383e2849f00243bc957d18ad027e027801101b2027c127961f0e36593c302949b077a34ec2e4424f85ca027c5058259049e004406c827d15120aa213ec04f0541096e302877284b30e541d1949b1465093e172809f145e093c4a3804f1452282c38483210ad2004405a80d904b204f406080b913ba248c0f5827d05520a6412d8a8902aa27d2154c04f15d105560aa82e284fb07d4811906d04ee40ca12dc78105a60b2c93e425985ca013c514809f14161c24071895f0169093e172804f1452282c38480e3016a04fc09d895e813f038c172804f1452004405a800703ea002404f80c101720ed40b789dd1246526c0978299146606a43be83a7049e0c3c5ba812b0662) (ReplayFast.packedGroup 6 0x5141348fe31d76341c1154295813e0044144863703ea0a54331857d0e4e162c18780fe852b161ca2e857b28a23d5c3578714838b027c008816b0512036431b81f50012031412383e3038a0c3c186854b0e4e04e42c48662848f140c5d941c5813e0aa402780b5038a15f4393858b14ca078e0f186da838b18dc14a416b813e004406c8637001207141578ed11f5e0f5c1ec83b3018a1414b6a83e315420a5404f82a9009e02d406c9021116600fc09b86db036a0bcc0ef8967128a286c4c3857906de05ac4758a12838b027c027801101b218dc0fa8009048e05b468280c507b20f6c0e29021048222cc09b80e500be1b6c1f1865d0afa077a0e2c1c50022093c0278521045606ca0e2c09f048e34141ed83d90022093c0278521055202d40fa835706b21bc40e28241201a088c0d941c5809e1bc404f82471a0a0f640048011018a05b429082a9016a071481088b3026e38c436d8fdd02920bcc12dc25d1d85071600880d90c6e002432f81c50cc1091e008824f009e148404f80b5077235945b58dd9036608ac1ab835916ae0522115c2a9009e02d406c86370456088c11081a30cbe19842c383e308a22eac67b41b3936a26ec34c89ac8347013c05a8fe106b643d204fc04f0022002431c809f0346032c35c81b30a42093c60a422b809e0b3405a41a3894a068c0278011016a0364a4b822b1fba091c3968ae90a2214cc2bc83e3043212fca8f83870a42096c34d82c3143d096e02782a9016a0b0c5f64247809e08ac7ee81a3013e004406c80070c6e2a2422a84c914ea48a41fe90a9048e209c4ef85090a4a160c21282e30cba587c3ab848d13b1091e02780110992148425c80d915120aa405a81f50d3609dc123850f0dbe15143c286db06260bcc50f42478022132422a80d915121424292858305c60b3cb0f825b1411068e04f82a9009e004406c80070c6e27ac0d18247151211542648a752452148451e8a4d07fa09dc85483e714c2149417182cf1405091e02781a3013e004405a872d15d214442bc82192a3e0b0c50c422b8022036431c81ed156e150457441a3813e013c00880090c72032c35c8a59036614841278c6c813f004406c80e3048e0f8c04f822b0576013c20e8fdd016a2d4417196af059e0d5c1ac86f103460872167c04f016a579c166d65b1f890aee008824701b2038c152ca7507c50a5653a866284b30e247964129a316282204fc04f02521b6c06c801101c6091c1f1809f04b2151414a4259809e04a436d80d90022038c12383e304b213242a28ae884b3004405c804f02521b6c06c80e3048e0f8c04f82e5000e08acb0f925716a229d409d82e300ca366c67e422b809e004409486db01b2038c12382588253036400880e3048e0f8c0278639054a12940948fdd03da531411542a5855202d41798119009e004400480cb176e10c40ee8521076a3dba094c2a9016a0bcc08c80d90022038c12383e3000e002409485330a26495c53a85b1054a032c0b78ae2854b004408c82bb013e18dc0fa84c92c3e53f4189866303be02e438241298552100c05a82f3006e046406c801101c6091c1f1809f009e001c31b81f500120a9420987d90436219c0dc9207019604a414a854324ae29d43b1831300d2198c8548a0d17262eac30e42a9809e02d483c83570a150a961798428852b0a54356961f0ee50a5606c83e3009e07d438a925702721b6c13ec31303bd091e00880090366525c06541b3836600420d4c6030a25027e008809f035206ce30182db0a2506a600880e301b249ba071c00909ee149a04fc01101b200240658aa104322a24574404f80220b9406c8009009e027c0d980e30eda1dbc0d48da507c6091c51686ad019610c42a58f9b017d091e04f81b301b2013c071876d002206a46d283e3060e18e435f86b9099208ae39685108353027c02780e30ede1db417281b30d2e004404c80d9001218e435986af050628b40d480bf025608ac7cd80b707c6248c14a89a7048e192451084fb08e627bc2894247816a0b940d98a0b009e0044141809f01c61dbc3b681a9017e04ac1b38369048e1abc5168783045609f405b892303d6026434b8295134e0c743c682ef20f203647cd83e30c6e18e4a6980ab11be238402387cb28da288494f84fb04ba05141f9429583ea090492a86431b61091e1728011045602dc49180d9013e013c071876d03661dbc0d480bf1f360f8c13e86b3144a28a42f486af145a138c34b8099111603740ec8de484570b9402780e30d6628940d48a290bd2027c3b681b30ede02fc50586970022026406c800700125bfc1d08121038e200444581d9144207162c388a707c506a6172804f01c61acc51286af145a138c3c1809f0eda06cc50587030d2e004404c80d9000e00243868a2f064206a4b7f80c503ca17c41d090ef144255542b988e511de221c95d88b70962071422f85930b6228aa0d4c38701c70b940d98a0b013e1c0c02786970022001c004863914661c6c38b877d01c60e8c09589dd05060a241b38369045602dc92f80c1124606a451286b5242a195c4d38f61063e244415192f8845706cc04f87170e3615f4027801101b2002431c8c85184906ce04f8703009e1a5c0088099016a0b9400381f50012091c1e183cb036628bc14a94652a3e28ccb7f80e30be6277490982891216243c3d0880322ba)))) (q (q (ReplayFast.packedGroup 6 0x2ec06080d915d2143c544858500c623cc0ef40cd855202d4027805f0db60bcc04f8011009a0304252826f01b207d420f8aab26863f742668ab7099e0bfc2c4961d04f9017e04f8011009a0304252826f0552013c06c805f083e2aac09e813905d216249a18ab71fb9017e008809f009a02ec25280d104de0aa40278007168e3f7402f853315be086c11080670369017e02f8011013e013405d80c12c9e09bc04c80d90c6e002431c813d0272299438a83b30b162c641f1897b09e623345b5868f0789017e0278011009a2d1c7ee809f01760304252826f0552001c31b84d10bfe04f41d988cd1632019c33081b51f92068a026c09f009e001c31b81f501fe013420c8fdd00be0ecc066815502d615740998b75061e01a409581b50cc610b40d1416b813e002400880ff019a075c06282ad00be05b41d9804f009a10647ee80d105520b9406c8139066a22cc1b38ba9044608840d181b505ce4d943aa81b107250556008805f01fe03340eb816d0d2e0464174804f009a10647ee85df013e09bc1548099131628dc3d8839b038e14cc4018a65121e1c0c3b692150d05033604f805f0766013c02684191fba034415480070c6e07f4479812b066a01a433181b5034608847ba405f8552013c02684191fba03fc2ef809f04de004404c80b5001218e402f86db05e6284413685330c0217dc57d8a1f08ee285c1cd874702e616548038803094e243c922405f81fe00440eb85510279013607f80d10552013c00880b50012107c02682230442068c0da844f1c6242a47ee805f05d20bcc36d81d718060174062405f8552034404f826f2352205c42e934b0a2a24e2026c0ff013e00440048155009a23cc2e681d7266d01360aa809f055605ac20f80ff01a209bc154804f0022026405a8c030db600dc179820b128a203c456816f063204ac19c8a1b13e615dc168804d036a053c11e805f0fc2068c49087a315a21932026c16f055202d40278155013e0aac0b580ff18061b6c179826f006e082c40b87ad083e0344008803f00261e2402680cd17f505be068804f02aa027c155816b01fe300c36d82a9016a0bcc137803704161ba44078945083e07d492a8241007e38c4227865b1fba42a450d942d0f62538c2b488fa82d70cfc594415581fe0aa40278011013202d44d6816b038a1a5c0b7897f0736055417482f305ea084c36d8803027a243c300921513750556004801101fe05bc06280cd02d607140aa841f0c52034404f826f0552013c06c89a502e21b6c2ad8fdd0f621ed429981b500ba04e20b8c09f04de0aa402781f5023200dc18981fd041658c43b6812b102e3f7438a886902e105be154804f002202d40eb86030db605bc17989a4838b03fc04f804f0a4234147688609036505ae04f804f016a0f5c1ec83b3134a0af417089a282ab26ac004863908e626b407f862901a2027c13782a9009e02d40aa816b03c60d6c78a90eb003a118403e81c483c7034404f826f0552013c7728fdf003a118423181c58f1626cc7ee8743160105ae0aa89ab001218e423989ad01fe18a4068809f009e02d431b816b06b63f7c23089b30e8627bc58085fb1a0a1ad42878b050a2a165c9c5923b15cd05ae068809f04de0aa402786371fd643ac230807d13661d0c5808fdd160a16ec3c541559356002431c8473135a03fc2ef809f009e004404c80b506a20d5c1ac900708c226cc3a189ef0bf634144bf89bb0d2e1654b368c5c81ff0344154804f016a0364004863902aa03fc0d18223135a05ac115835706b2078c23989ab0b620714803422b82d603440aa81a30552088c05a80ff135a013c06c80090c7210d41ad81e308e626ac2d890eb038b11844d9416b855205540d180d1044603fc04f801102d60a2402780070c6e10644d48fdd084a10b45d490a9038a06d20f1c0d909f60a920e2d1a515b1034602780b52cb603442ed41a3809e02d40d1835706b24032031c00700c606d453a8bf0836b013c05a8bab2caa33da07fc155013e00440b5828905060aa402780b503ea0904199833f036a03fc09d81e2836b03640e283e303ea027c008816b05060554120833f06720ccc1ee855904de0aa402780b5000e18dc299857b15b215e420c8e5d215204547ee85d7179a05240da86db00362f44179933f1b3e322cb0841c583ea027c008816b05060554120833f0666156410d828904de0aa4027800700122b840728fdd018a019401d956101fe107c40b85332701055604f801102d60a24141826f0552013c05a80d9038a086c0aa83e308fe4e6c3bb8fdd2ac2205c434822b02561c3c32d870d087a49541368bb701fe054415e8b2e84571b4c31b8d9d0cba0ccc20f80bf02e314cc9b54155838a086c04f801102d60a24154804f016a08ac20c8fdd052a1abc32b82bb16ea05c413682bd05e65abc36d8155027505c6027809f04de0aa420c8fdd2ac2205c434803b0c6205ac34b80070c6e14cc56c857908222b7c854854509c214cc154804f013e09bc0088099016a036436d82f315f6144450f8a130be216c41f5845f267e12c40b8888d0f4e53a215dc7150e2e152c47942958c6e18e435a82dd0cb908ae31c85870cb2114c2bd86b50b9a02fa0e2c0d90c6e07140958cef054a198a0e2c09f02d609bc02780d90c6e18e40e28bb7052a0f8c3698bb32db613ec20f90a90292) (q (ReplayFast.packedGroup 6 0x71e0c08510838b07d424389a7134a05bc05d41b58bfe18c425e85608347018c09586370cc6027c0fa80f5068905ce09583d9009e09bc0b8c5ff01b21c5ca4d8da50d9505ae0fa8235179633720aac12b0c6e198c1ec949b12f2133c1aa8ba11a89018e04f88bd02560f741ec804f04de17fc06c80070c6e156419c86430cba038c4bc83e30e2e158c2bc81150eb2018c0b5823502de05540a08f7b04ee092c7488f9282df2e54b258bbe82d703641ee812b0eb222f418c8a1b141627cc50f8a13143a0dac37f873b0b7e4cc20aac87d02aa27cc5048a0705e60bd439d8fc282ab0af407d8a1280c707d403180bb141627d451380fb03e102ee031907903ea2e8c1ac8f7902823c22031c1f51ece345c0a08f00809f18dc0fa806313be013c05d809f128205ac4ed81550ab205bc1ec812b067222f44f6865d13b227744bc82bd13e21c5c2f1415593be17fc06c80070c6e07d40048c0502aa01242be83e309ee27ac33086491a3d05be0fa923507b60f7c15b8363123a27740228ba31a2d05ae0fa83132ab21c44b59815593be001c31b81f50012301433190810092347a07fc8bd075607f205dc06313be02640088169000e07d401f80bb24c601a44a089830aea03344ed815507560ccc18640cd8742046c3ea8c3e817700fc03180990bfe00440b480d9000e15fc07f83e313ba055427b84f309f2276c4f589e1123a019c3c182a715a207ac18187c50f4603d4908954b033e27640818962809f013c2ff8533094a03640038adf04362dec29984a5009e2b7c10d8bed00c6277c2ff80d90c6e027c4a080bb09f202e41f189830afa046c3318bc4817701242ba81e9063a02640088009018624740e784ef0546037c3e387cb0fbe053417982f91a9e34ac60b83d506d20d3c1b189dc80c7013c2ff8533094a036400386372c9e02ec0318bed15be0ba410d8067013e08cc11a87170afa0f8c27b8661173e0bcc5e24063817607d4031809f016a2fc4ade8d16816b07d42ac82ab094604ac11f409f966605aa031c0b501760304b2785ff00220364003863703ea002431c80cd00ca019c1a3857f06060aac0c783e315121f2418a81a709ee049c0a28759167a19d46e98b4308fa2cfa027c1f50c72013c83c8063016a05bc0f6907d213e0d64066804f00c602d40b784c90c7207b405d81f5013e05ac68d902117e105be2c79079094a03640fa804d20fa427cb3b9094816b030400880b5251d018e02780d913be018c04f89db02d6250402681f51ed6346c08d8045130602e448e416b8bfe03642bf8c35243a0f8c55b856107b212fcb134063809e41e406c81f500c615fc07f8ab713ba5a7483e4063809e001c0fa92630432150483e86ef213d013e06c804d00c600fc02780990bfe00440b48007019a27744ef80ff1282498c03480650aea08644c182b716ca15f42bc89bd13da27945c7832d117a2f1c3218b1b20ee27c4a7487ff0f421f7c4378725029e146c21940ff813217fc008816901b2001c2bf83e3043213dc27984f9039e06340bf89eb00ce24741b189e912c634bc19f8aaf06d22ec2066c5ff00220364003863703ea002431c80c101760194033857f067e0aac1f18a8912f60a3427b84f307ae0eb4511818f05c21d64093814515ea27d2031c04f0bfe001c31b809f00c618c425f84f709e612f427c856107fa0334b2790210e2e30d407f8bf100bd03364ee89df13b62474539805f186a01144a040638bfe03641f1854100c502d60608b6280c703642ff83e30af215fc2be809f009e02d44ee8a0b0176018a05ac0d90bfe0f8c2bc80b50a2215fc2be8637000e1d8c04f801103ea061c22b80cd048605bc05d83ad02d505be4ef894113b62e1c17e8d60819b40742518c9513b102d606c85ff07c615e42bf857d0c6e001c3b1809f009e151c38b964f13ba277c4ed8a73016a1ab432e8b86813f07d41898b330e2205bc31b84b909ee12f4066404f8c6e07d41a3804f013e0c4caac871101a205540b784b909ee033627c8f030cba42cc5f880cc82df07d418985ff221505ae5f88b19019905560fa955906261c44068870328ca02640088169000e498c0348065251e23cc199824109f22afc4f6894113e2260c3218a39065a53a4abd872281a317fc06c80070c6e07d42bf8b33066a0f8c07284f72566019a04fc347009e17fc252801101b2001c31b80d10afe0f8c5448561097e13dc27984f907fa027c4ed8a0d1432283c490964f01821e0c38b8a1f251e261c61a85f30a1200fc45c8a12813f027c01b800705e644848609117223601fc0aa80670436083440b874923a9055631b8c35243a017c32e833f17410346027809f0bfe0364003863701a20f8c54484bf09ee13cc27c83fd00ca03fc179805f218240dc8839117103237ca07fc00700ca18dc0fa89db141a25144909021008a26943308c5b1ab10346027809f000e07d42be8579016a276c50689450176128c032892128f6090c02280cd86aa356205ac063017602e44a0811b1305027e7c68f7f06b23eaa031c00700ca017c5f88559203a128c4ec81151929017e6a082f319c9013e06c804d8a822ada008c0d9000e07d405a8011009e0aa404f826f009a129405d805f0db60bcc06680630a662fb47ee8ab7097a151c2bf831300ca24845068945008a06d2031c04f00be1b6c008809f009a) (ReplayFast.packedGroup 6 0x1c03486370cc607d432a8355197e347c068cd751a661be4674409f809e013431b800715d617fc00881f5001218c427b84f309f2071433080671c7a027c5f881d701a209a4692838f04ca0f6ca3f41e388f635b20ebc04f09f217fc31b800715d6013431884f709e6071404f8bf103ea019c71e86610022036400480d104d2049c1c6866d1a4a0f6caac81b703c20d8c0cb8509022a0e2c0fd835515ad034625281f517ee2e6c5dc8f29068211f40398a8a813f001c03386370cc2036431c921d186a0f841ee835504ca1a3c3ac81a3028e35b475f917f21da41745679150809f013431b800715d617fc00880d903ea002431c804f013e15fc19f83e309ee13cc06881c50296197412083db07be0ac40f083630d1e063c98180bd0346051c0da8add13f2291c5288a4f149a15b42df8976836b2c4457a89be82970cfc90e803f09e613dc0b18011029602f40d381f9067e22cc31b86390d1e4c0ca29864304760d9c1ca81a3028e06d45888b53161a27444df891b05960b2440a41c581b2004400486390b5e2b0a0daca0f13f253dc526892706360dcc40a41a38c7218dc34786750ce1051e0fa8146829713cc27b84dd01ea0cfc459800703ea045c1c5922f1a4a1f3c0488675028f389c6fb8d8b1bce375c37c8dac81a317fc008800900b214242d0409f809e013431b80070bfe004406c81f50012027c1f184f709f2019432985590cba04ac91a83db07be07841b18197031e536428486370cba04ac7d2409f809a17fc06c80070c6215f42bc809f022a412c19c80651f3d027e2be8631009a001c2ff80d9013e234c7cf409f809a17fc008800907b20f7445e81e100c7536c0cb405f93be2504022891c809f18dc2ff80d903ea0c4caac87110666090432e84f70d950136008800703ea0024027826f009a0c4caac871101fe034402f8333047e07f493183d704324a3c0c78579013d017e0fa804d06261c44aac80d10bfe036436580558c6e198c003806909ee13e41aa8bf12b7501362ff80d9000e01545bd8055009a018c027826f0bfe004406c80070012017c071865707c61c5c2bf85790d5a25e49318a7307ae4a3c0c7809f8c1e536202fc05500c617fc06c863700be0f8c2be857f0cba2f1a02fc055009a018c027826f013218dc0038aeb002218c425f84b909f234ec03281cf02c6526c38b873501ea13e427984dd007e004431b86390c8608ec1b381a700be2abc64483850d1e02443e78af50cea40a202fc4f909e6004400381f50012065428483d3022e349442a8b3d012219d46fb85b31bae0bcc5c64055809a018c027826f013218dc0038aeb0bfe129400880d90c72027c02a857d0e1a0f8c5448ab7043212fc27b84f309f2073c02f9235058a0f7c34782e10eb20d8c59e8af5123e0dd4503867513ea28244df873b0e9d017e31b81f50cc22fc4add811b00be41e466e8d011a32347468d936100fe2f7202fc6370cc256ec137820700be26a4a0384251aa9046e50689a50c92286202ac04d00c6013c13786370e2e3e7c331805501f60d54add40fb81c61ab437083db12f1015631b80631f3e198c04f804d009e09bc0038aeb01b22fc40b884f90172151c0288055135225fc08d8bfd170d01560248bc50236262a028c6370cc607d44a489570e5e24f4325908f084e425a026c063009e026431b85ff01b206d41f185630afa15fc2bc80511f3e198c02a804d01e605c41cf80fb028e24f207dcf9f02e218dc331801102d2383c0d189af12fe046c0df87ff0fbe052c07a80fb18ea268a0d1c049175d05c65c9894481e718dc331816b134a1f8c56b405580c603642ff81b507c615f40288f9f0afe013c04c8637000e2bac05c8bf101e6100c0b589a5052e01520b5c1f5046a05ac68b4055941a286c4d28055124103ce2be86371f3e198c2bc857f0022001c288818108ae0c5a026c05101b217fc0da804f04de0044004863901864a3c02685af09a603cc3bb945f0d6d03ce1ed80f280a303642ff81b507c615fc2be8063009e09bc0038637178e498c32e817100a20efc0b9c6ad0ee501461eb80d907c615fc5e3800700d2190c01f83b1191203641f185790afe15f42b18099002205a40038637001204540db875903222f442d7906900a2383c0a781a30fb6033495d94e9143d05c606c85ff036a0f8c2bf800700d2018c5e3823b0c86498c01f85790afa158c04c80110c6e00243bb836706d205c41bf8385070606445e885af20d22e040b98051929e372c0284173802205a470781a30fba03344b3417180c603642ff81b507c615fc0038069178e08ec1b387770c86498c01f85790afa158c027826f013218dc575801102d20024947818f15760e241c8804d0b5e134c834953d167a05c470781a3019a286c4f98a1302e628720d1c007001226644c287bd133605ce07d88dc82e3001c03280690012251c4a48945129e2ffc47883e7057a42fa031c04f04de17fc00880d9000e00241ec83dd025622f40318171036a0f8c2bf857924c601a40c78339022a06da031c1730256027c0318957128a22f44a383d9009e09bc2ff80d90eee06d44ad83e30e0e15e44a781a30672250c15e86ff2285068e31b81f50cc61cbc49e8d6b1a4d018e04f88bd02560f84027826f0bfe004406c80070c6e0024031866302e6068c0da83e30af2071422b8e8b0186))) (q (ReplayFast.packedGroup 6 0x34a0aac70b0e8a451a08dc04f019a0134000871b00aa03ec19f88b3002205a406c892d142a29c45248a2903d61df41d1811b14be161414093b307c627fc07a810509ee0c6c1b5897314d617140a7c2a71689046e4968a3b09de292431b800707fa00440b48a7b0b7a0f9c08d89cd056209a49178265024e0e3c33689ff12e6238c537411b8efa07ac0fa808f053e0db47038dd11c121d84176400180aa03ec19f88b3019a013420d801101b207d400486390626556447980ff061a1c0c38a823f0482013c1ca83d7076a162ca2d8657007e000432183e3031e335435b875909ba13cc0828127052634940d1845f167a051c0aa8a7b029e046c51d41559256023c4e5414f8aca16f408d89df148628f434d8b1482370dec1f3888081f7015406c800724ae03ec07f8335009e046a07dc0fb019a013438d8beb00a9052e4e9912b03b62dc207dc0cd009a1c6c02a92570836036431b8663150203ec90e8161117a013c1f1831509ee03cc1aa8ba10dde465a07dc6370cc6015492b801101b2001c004863900ce13e41f185f90c0e013c0c888bd0706058c1b1810507b60ffc0778b650eb22a242688175297e068c34783552321033602a9257009a015430280cd01f60f6406c800702370f8c637921c81f71de407d80bf066a07f207dc0d90b1630d48d283e2819b181402a804d01b207d419f80cd1552162c07d830d017d03ee302863703ea0f6c1db82410e3205cc32e40cd819a015419f804d00220024318816301f60ef4084c687031d03ee31b800709e60ff402a833f0c62058c066964f0c0a013400881f500120c3405f87791b4a12dc0f0814b020a063a066c055067e22ccb278605009a036431b863901fe0ec483b8aaf017e25e41b1858b07060e141f1868d09e6369404881a3028d030e0fa8c811eed02d6038825d00324f1a022c00700ca27cc4fb8943123e01140b5409f825618dc066405580aa18dc05a80c3013e033627b84f92035027e05a804d00aa030c19987190672027c28980110b5e525c20d80d909aa0f8c5a880cd02d607a2066c8bd07ba004406c80070012498c96b40c3816a013428980110b5e525c02a841b000e18dc0fa8f9f178e019432e84f909aa134c93186ad0e2a0c4c0ef80c1950225d205ac09f00aa086c02680d9000e18dc0fa86390256195c07884f309f20ff40329255058a0f7c347875b0346351c69a8d211aa633ac655807106824ff204fc04d0a2600442d7850f292e015410d841b01b2001c31b81f50c7200fc2ac80b5013e04ac32b80f124aa0b142798aed07b60f7caac868f0eb6068c649871b0ef20b846d2814703e206d47248fad1f4e3dc490d8f82813f015401f80b50ab2013428980110b5e143ca4b821b0836036431b8f9f0cba0f641ee8333117a13dc4bc871907c6134c5408b510a461b34583855f11e2027c0a080b99e921bbc792409f9dbe3e847df8fa917be3d8a02ac00703ea01a4061955900aa52cc5f840558186027c0268637017203043318054818304ac07881fd076634ea02ac04d0a1e030c07f804f03ea0c4c04f800700d2036402a961f0e2a0f8c3b7964f01f62d44291830d06aa055417180cc8173013428980c301fe07d4189809f000e01a40088637039e030405c8181061a04ac19886630e2a043c07d83550caa03365798d751a660d644fa40c3813e02640038069009a00440b480c309f202e40ef8109178a24f44d2897f15f2033408d80f10e31046e02689b11352106c08d870901e226da08dcfb7085a3ea2084c04d018613e431b866301e30364a4b85c88187027c0038069009a18dc0048bf101e2198c33081090186077cb278cf30e361bac678410989ee04ac00880d9000e073c0e8897903d903c65f8809f0132001c034804d002203640048de301e2030c0e781d102121c6438d812b12f2526c34b8da507c60c1c30782e315e627cc4d189f713b22f8c501410997e23d84003806902d653d44d289db141a287c4a28b9f052e0ca42ba84ef0efa0e9c06f87c70f961f7c1ea814f06d203d41b18a0b173a0d245af80ba81e3027c0038069009a593c060947b0e36077c0b5811b19d1027e0038069009a18dc0fa809f17e203c4147964f08161ac438d866102d6046c06840f1800e01a404f8bf1009a18dc07884f70212071433181fb03be33843778cf283f704ac06c80070c0e532c0f6c3e30e36160c0b5860f05c607a657989f2838b042407884f7000e01a404f8bf1009a106c06c863703ea03440e281f103be05ac30389a50fc628341f1858307fe316a0e2cbf1000e01a40fa8bbd19be33747a08cae821303c427b81f5009a106c06c831301fe013c1f184d90d5a0a8438a40f1800e01a404f8bf1009a106c31b81f50c7219840e280d1025607a4078863109e61ccc1fe81ed03e203fc38781fd0d6e0ed423581091f7239945d181d7162507c638d94cb03bd07b65f8800700d22ef46728acd19c507a609586290c0a013c39980ff0e3503c60038069013e071402680d90b91027e026841b0022002427c80f107b60f7c1b1804f09aa07842d78196809f004400485f90c0e065a026c0d9000e17fc026809f209607d4026804f000e03642ff809f07c615fc03486370afa198c5f881c528f603448408fb9118a07d47dc95bd03af07d47dc8275198903460fa8cbf1a3e03446a241c597e2) (q (ReplayFast.packedGroup 6 0x54e0e2804f0266026c0958001094a004400381f509ee13cc27c80650122068c5f98b3f1bce375c5fb815324aa04e409b83db0e222dd20edccab1aa611f46b341c583b6026c0e2800083b7013c0998001002204e40c08512809f026c06c8aab009e0bfa099c09b000204cc0e2c557190d067e31c86b7085e109c8b78b1d280d053e31c86b70c6e19844d48eef032504ce04d858b01b2053c1f1804f809e04cc1c18154829f00040a7815101b213dc27984f9033e071498182692dc606dc0d1838303b6087c0f441ed9382270c4e382bd16a507a648f89bf011e27e20edcdc71bee2cfc6d082d113e907160cf80d91a4a06ee1c88758833f001c0a784f900ce13cc27b86370c72067c692868f071e07e20cfc4f309f213dc06c826901221d540bac26902e5053e20d814f0a1d05ce0d18b3682ab0004008800902a9053e04d94610b16000400880d9001204140a783e302ab07342fc8190829f145425280d90c6e18ac27b84f309f20c540a78269012205540b5c755034505560fa8cab1b8e375c7008e0b002600b4ad641538372072445d8d8a829f13cc27b86370c721e1a099c00100220734027813d07560d8a08dc11b1365027e0fa8e650326027c661842f13510486003863707fe00244ef8c05104e318208dc9af123226d44d881eb18e102366e5808d13f9034e0fa8ae51c6e09d4782409d86663e7a04dc001013a151404e809b0002004420d80d315fe4cec42240d3a4ae0272066cafd032d027e0c98d6f22a634448b7409d81360004252801101b2001c31b809d0372072c0e481cd07c613dc27984f907fa027c098812f083602fc38c8a8101a60cfc000863701360364008809d039a0f8c27b865d094a06e40e484f9013e001c27983fd0262106c0978719039602fc54080d303ea033412086370c720ac415580910d1e1adc7128e1f1c5637b46c790751b99034e31b865d000e07d41aa806720c642ac8ab91731ae60884688409f8c6e197400381f500ca19542ac835517e2347c6ba8d33197e42341ac80332521027604d800100220364004809d07ba22f4027818f032e0f8c46c84f709f2027c08d8153036d027604d800100220364003863700120274027818f032e0f8c46c84f709f2197406680670236059c0d380d28237001c03383550c6e19741fe80110012065c09c865517e235d46998d5106b2288451185090375034e04d800701b2027402783e309f20024008818f0c6e13dc32e80cd00ce0d540cb88d902ce2db408287591a4a2c940d1918f1c3641746df90ec819b026c00080d903ea3e7c1208bc707be370204ec09b0002036431b81f5013a17fc1f184f709e613e432e80cd026e034c12080fb87b60f7c1b140d38c6e197400880070c720d54033816701a60e0c081818706c62d8c1d886b715dd034e069838116ca0f6c1b140d38c6e07d431c80910d1e32a46ea8dc51c36088475d40cd8c6e19740038133075601941b1855907060e041aa8bf1012232a204ec09b000203640fa813d075631641b192590e2a587c1ef838307020e1455489791a4a13cc27c8d9d012209040d18bf3205a268a04dc0010022036455584f514ea2aa41f18715039a31cc027408d9b96176437e8a6281133c4486582d1206101868a191a106b2440a026ccfb20f1000600084f501b20134046405583be25d2026ca75000300440b480070c6e07d40268055019a03ec19f88b300020184362808907fa026c51d892d14e229244e684eb0efa023c06985f9031a061c4c9897316e617141bc83c10ac6026404e8a7f19b1034e19f88b3125a2924047877d09d607ac004863908ea29a45a585e50b6e220c52f92212766041401f80f5065625ca04dc6c5067e22cc04d8a1f14a6290c49b89d709ce159c0478513002205a40c68187133a25f42f6812118420de204dc6c50e360cfc459801103ea026c3858513030e02447ad8ddc813717ac3be8637000e0ff40088169001218e45068921141e27042b384e703d6023c1bc89670136061c44184751695022606c84f301120236a4b83e28113495c02a406180c2013c02a80d909e6340a030c04d277a046c31b800707fa013c066804d00021c6c02a80fb067e22cc20d80d903ea18e40308add141e249c5118a4714a613bc38583a303d6161414093b3020a0f8c4fc896d09ee0af418d836b149a444c6fe911f21123e5c86682a700361094044808b276e483a030c11b00aa03ec19f88b3019a00440b48061124a24dc491892b0ace139c3be85eb05024ecc082891f01ea24541b581e70b8a403a030c04f0002015407d833f019a00440b480d903d6018450f8a671466161414093b3020a0e5c1f18a0901ea25f427b82bd06360dac04685c514fa309c0a740618236033402680010e36015407d833f00c2171404d925702c6034c4b485c312e20554a6182bd12c9034e0818105144e27f415e81548137284c4b381052765018608d85eb0efa000402a80fb067e00440b48061141a284c19293b3020a484407a819f12cd018608d85eb09d607ac02780cd009a000438d805501f60cfc00880d900121c2c1d1925702c60f8c27b80d3144228b45138567013604140308697031e3bcc4ee40d3867e058c0aa82bd01a6040c08289fc81a70cfc0b180f5243a00fc27580d3050248bc4e5832b12e1034e2f5877d09d627dc4b2856706de) (ReplayFast.packedGroup 6 0x18341b183b107561c5c35e81370146030c1f1904d00a9028e00086390d7a002406581f5038a332c0a9820705ea43cc8018c3d0e51014606c80510bee0f8c2a2805101b217dc1f180a303ea45da051c051157e013c02282e3011a028c7a386ef1e45028e027804500a22afc06c80d50bee0f8c06081370c6e001c90b82e3011a577400084190a6600445e881870272150c17180010012069403080cb021e04540448f95223a3a8c17e80a28113045417182f506b202244f9411583ea052c83c40c1826e18dc171808d000e485c00080110c721c5c46780c101ee045409c414b86b2421a09cc87d128d045603086eb021f45147e0814b20dd03de38b82e301ee05bc50d8a1d1416287c4f986fd0e763d1a07bc1f520f23c147808f0906b22cea060c2e30b1e00441a3818717a203dc77e80c12cb103de17181f51b2e3664608816f13e5030606085351e2d03066078f3b0dd63ce2028c0450272143c02881df0e32030438c80110012557c2fd818f017e0f5ca514051802207d400480ff0626063c38a8051294503b61718001083a268c5d48c948177000420e8f3e80a30edc1ee830c808b004406c800700a2069c05d80f70302011407681150c1e155419883d904ca04dc06a81df0e32043ca4a8a8081ab17dc06a40ed808a004402880f7030203642c08abf1582060c1f140458022014407b81810002001c31b8009008a4d8c33180ed018a2fc40aa8917234e183408a8abf0272102c38c833682ab07d465a8c9b196e32c46638cb3197e006412e807104460d643c940ed8002004407693d1152d0116008805101ee060405d81a70002001c02282b702ee03bc54b8155157e045419c860e82ab04e447981df0e32043c54085fb03490116008805101ee060405d81a701ea000400381f500120314032809d0ca63e7c1218137122e0f8419c864304ca045455f81df0e32390471d8e3f03560b4c02240f78176036407b83e3209a2d42087cfc31f123e5c7b18daf06b209744e140f78022002461681968177004402881a7000207d4004863902fe061c1b18b6307b60ec41d580cb0d7a099438b813701de245c73081fb040e3a9473f82f31c99014600880d9000e043c02883e3017249645aa83b103a617dc0c140b98022002486a4051800e1494088404f802203640038009009e05540d6805101720f8c3bb80f7031e05c405d810f2986044205dc15501b2014405c83e30eee05e418380bb046a07f205dc0d902aa014405c83e302f21604a6281ef0eee013c00481ad002203dc0c7817101761de431381c90a2a0f94000801101b218dc0fa86390eb21d541ef838f0ea65a5c46786b9178e2f5c24e845b01222fc46508c9f19522bcc9568ca682f3055402880b90eee51bc027815501b2014405c83e3046a02e43bb81f5061a150c05f417183ea15fc38c8335025e0c3207bc0d9037503ce4d789a907ce26aa05dc04f02aa014405c80d907c61ddc3bc8219002218dc0fa8a750a86495c5a8858d0e321d643aa81890a460f7c1ee969703fa2f5c5e381c901de2e6c76e40b98c1217ec105405182aa013c06c822b047a09b413e860307c615ec2bf85450002106430184990e2e06b4008800703c214440c081110172014407b825905be02ecb58806901e605c417a8ba081ef001c088800108321c5c008816901b22f443ac816f06d20e3c50889451436287c5098a0d13e6259c4e084e11c1e1e042f786ff192a170412480f711d607dca6f8f2a80a3001c08881f500a202ec5e896468177096419c82de80a3000420c8717000e01a4079817117e2084c05b80bb00a102e60bc80b9208640cc838820d06b2282a05cc007022225d405c800702222f4412c82df067201a40798141044224f213ec50f04db08f4115801101b209f413681cd113204ea136c23d009e08ac13e8a8129861c5c0aa81ad04da3f0c7c48f9706b22fe44fa426d847a013c115827d1502000420e94c30e2e036400381f5298e0f8c2c085850eb20e44087824b04da5abc1408c7721110a060b782f322860b64821426d83ea3ea484e82f3223d092e000841d13e609b4799911f05a2415a11ec22b02aa013c11e824a84fb180c0f7424b83ea0c3c0fe81350e2908f606c823587ba1d62115c155043306b400880d9001206ec0c74213945e1c1c519417983ea05e4844420d85e6257a105c011001206440cb839106c5081e0e28c8d05ee36520fdc0011ede27046c6825d1d1d060e0fa81390e2a0c4c0c141f9802200242fd83b1032d054e0008009019627cc7b790dd02a507164f889ed0e0e276a0a5c2f705a227ca061c133000207d443c80c30252052c844902305a23c1a0c1d227180604cc0ef8a810185055606c83d70eb1054e8db8e34826700041e340f18c323ab204dc001002200240e880c4809f004406c80090eb20e441c2818f032a17f49374001802203640fa86390002026c095804f026607140aa80f102a60f8c2be841b15fe04e409d87590eaa13643a98f570e1e54f40c186b682a7054c07880d90c6e18e427b84f30d1e1d520a9c0f101b20e3c3ac40f1838a05540278133013604ac000801101b2001c31b81f501e209a469283e30afa160c20d8aff027204ec1ff811109b2072c7ab870f2a1a55443938bd12a122f1c2ac8bf106c903c60788d2502a503c60e28155013603641f1857d01e1))))) (q (q (q (ReplayFast.packedGroup 6 0xa2ca7a80a300c2577a02cc05900c202ec05f96a704ea400c17a8d370442269205fc9f1067a276a05dcd7f21fe2d6483640618002107402280090c7230547b78c3d0a0213f44f889e313ce1fb423984ab0e1645a202cc001083a0114004863900b230547b7850109fa11cc40482f51d6e3a4c13b87ec80b3330c7668e6f1d42088417a89a4809f00040988011039604bc0e4804503ea05440ab804f0e36018414580a300b22a046c280b9982a577a02cc001083a01140fa8059182a1afc2808d7d09fa086c5e492b10dae02e461e80b70fda427205cc2690012000431c8473083a3adc75487ec816f09a461e86a3171e26f202cc1f500b1018638d8045000207d431c86d90d6a0a3c60a805106862a0402ccf43216a467c766913f21fe41b400e964c80a30114074800704763022027c001008a18ac06c863703ea18e405f87791b0a370c35c87530516554415591a509f61a3c0db875b01d9011600880d9008a016402880d3009e04f40ac9280809f018402280d9016e013ca658d030c52590406a404f817201640698045016e516c38c80610002036431c86bd1502013c1f181630676030a027c05901a6011405b945b0e32013c0fa85850b120b8c04680bb049642e417991428173011405b8061234e55da05bc0d900a201140ae83e3001202dc00880b90b5a064205cc0d900a201140ae83e3016e02e402c8011031a144a05bc045020a02da06ac011001207e42fd928c81a7014402c8061008a000400880d903ea002431c833501aa21c435e80f7062603fc0fe95590e2a0f5c1da858b28b6063c1f18105026603bc48b939f26e2034a07bc00101aa01140288059002203640ac812f07c616b430540ed812205d206ac045066a014400880d903ea00241db830d02b204bc1f185fb032e064407d863281a7018402780d90c6e18e424f8b250d26030660e8ea91379014602c850f0182011406c858500a20f8a060c059008a004406c80b70b0a0f8c06081cd027a2a6c19a8c59020a02e2060c5851f62487445e80b8816f016428740a3800200440fa8639039a072c8d8409b800218e435c86b529ea2992044cc152cd1016606c80450afe0f8c2a88045002203642bf83e30c0600242fb8197117a064402c851080c30114000801101b20024030857f07c6180c2fb8a9716c6065a030c0450002004406c80610b120f8c04d805d153901860088061008a0364004925707c607442d6819680c30224030806881130114000801101b2002406581d11a0501a607d8001075a3ebc682406180c203ec45e8045009e000400880d9000e002431c806901fe1c6404486bd15020eb440f836307060e04051818d03a202dc23b83e30b0a1fcc04680911c59028e000863900c201a407f871901121af4022801101b22d8c92b8c2a8113000400894f52abe2d8c54b406980c20004022801101b2072426b8a6516c61c542fd8d0280c303ec45e8099008a013c000801102d203642c583e30bbe01840e88657152e0eb468286af103e0d8c34b8369070201a407f8c5902321c0c051877f01a6035404489f71316290c4d480c113890356000801102d229744c789fb135a03044e440d3802205a44c98a7113fe27344d880c183ca07041d48323053a4dba051c00114b6290453780898ace0afa034c0450b163722030c0010022002431c81d1018a2a5c1d68b631a0a17eca394055800239bc73e8e691cce129c4f1405191420042022c04500a2004406c85110b5a3c3c2874051825603642c1805107c6240c3984051802203642c18c2a808b013c000801101b2001c31b81f5008a014402a83b500c203fc189830d0e060ccc19880a303a20f8c2b180c1011a15e42c094c50cc601a40768959090e2f140a08f3d140a27dc32580888183158c31b87030002001c06980c10af21604a62866300d203b44ac8bc502823cf4b578d5e81a707d47918f111e0a3d1c77d8359145e251c4d3822111f5030600881c717a1028e0fa83132916532c38a406180aa014409a850f00a200440e680d907c601142c082e300c102768008ba31385018602a8061060a1c0c06c801100a207341f18563000204d420e81c9076a0114027800703ea256404e87531a2a2b1c938806517e20d545798088813b000402a8051026a1074022804f12b20ed400881cd00c21c543bc80d907c6158c0e48119000e18e435c809d00d203b422d83290466053457987e113f6276448f87a3174d027602a805100220724003809d057203bc032408980025abc4fd8a0513ee0cb427092aa80c303640088051039a0f8c02a81350392011400080070c6e18e4a7a8d9b1eae26541f086bd0a1e1604331806901da1b8460a819280ab0144022804f0002004406c81f5001218e402a8119039a072409d83e30a6615e42a58549093253d41718995011a1af4051818102fe11dc40480c1027201840e28089217620848ce40c183ea3c447828f471c6e2ae47a240a385c602345e88b671e623c4477d8f231e563d1477c80d280ab014406c80a30bfa0f8c02a80c101b2014405185fd07c600440c09475008a013ca7a80d5157e2f4407b40d58002107454085dd0b02256405d824b023e28a45368a6f13fe1bf403040c1808a0b8a051c0510352036426183e280ab150c38c4051808a000400880d9001218e40288191032e2d8c45e83830196) (q (ReplayFast.packedGroup 6 0x18485882112686203c254880720b23854afc90e280c307d46b68e1b214a417400980cf044247e202cc001008a18ac31c86b50d72013c00880070c6e07d427d84ff19320194329866117e2018409d82e918160d5432a80b91a3e35d42348d3280ab239c027c0450002001c31c804f00b2055c04684fb09fa13fc03380550d6a1ae41dd843c80ab01540008009009e011404684ff018a18c406c855b09fa13ec08c81f5051e245c044849104d230744e48981137a27144e882251cca10940614089808a023427f804f0002002406281f5051e245c31880d90ab613f404490da80ab011404684fb000e016427f80670002002402780c50c6203642ad84fd02a2004431b863907fe479c24782690d52142409e82e324e21ae448b8055183a55d44df408d80b2011400386372012013c02c8157011a0024000863908e6054402281f500b6229c02e844100c60a3c86d89170113022402780450c561dcc3bc83090aae04f2031c001002207d400486390d6a1ae43a983bb06c6018a02dc009000218e423980450a0e039402d80a90d6a1ae41dd91a4815318dc330800103ea030473280a914b228dc4d6864919ce39e2054c0c10c6e198400084190136034c4d4897f084a02a406140d383ea0a3c000841901a6262c85080a91cf6088c02a40d3884a192406180a9132d03060fa828f0c6e1984000841913c627ac4ef89a10c92026e75c809b230212a48b7409b895e12ac8b3408d8012000431c8473008a001c31b81f50a0235f428283fd1792031436986d7051e09a448b80c080b3013c02c809b0aae023205fc0010012031431b800707fa10640fa9055024203cc732408d8012000431c804509fa11cc05f8505018a18dc003850107fa106431892cb0a6618ac06c81f501a61b3c36986d516f246c41a183d71e3a1d6cb50808d01763144522884712b902ee00084190175034e00480010c7211cc0628637000e0ff420c853303ea0a3c86d9687122e015406a8009000218e4239841903ea0a3c86d8637000e0ff47b780cb13c6209c11682f51d5d032e000841903ea1d44061909301a6399205fc509008a18c40088009032e064445e8a8c8137013c0228011000e18dc00480dd09f6026c1ff848f019631e4354409b813607d405f828f009e000402280dd09fe245c31880d90ab613ec02c8011001203ac0cb80cb092e09a460e89bd138a246c4e890a70186474c73240eb83ea0a3c022862b000218dc07d9077046e3054330814f1986067c75640dd813607d405f828f009e011431880010022001c31b80090c7211cc0658197032222f407d8167046e041407581270802245c3478ea92411032e04d81f5017e0a3c022863100b24b2c299804f0002001c31b92890a12155c86d83cd2d0e3054065891700aa035673d8cc31d6a03c476640cb808a000431b8503093604ac1a188b30cc102fe02780450c56000400880d9000e18dc004863909ae3264453824f1a0a01a427f83d729ba063c23983fd028a09a43ad8103020a068c59e8af5036a27dc4fe8a070d2226fa04dc05900c3011431580010c721ad435c83bb0aae1dda02cc04f008a18c431580010c6e18e420e813d15360cd402c850100c21ad46058d9d1dfd0186022850109f6140c00488a7066a18ac0fa8061046e1a141ed96ed061d0186000841d001218e423981f5051e245c02a80450c56018482a88fd28a2302c60a40618002245c02284dd002205a40038009180a26ac48c89b5135a25fc4d882990d3a17a406e88012dbd0166027813d066a000420e80450c5607d400480bf00b21c0c1178a65013652b41ed80cb182a08dc0308e6f1d6a23f45d440bf8002107402280070c6e07d400486390db2141427e8237018a11cc1fe9569122e02fc02a80d5134224743f689df008e32ea06ac001083a07d4732875101862ea447e909301a7129c2138a3681873a1c75a409f8002245c00480c5083a001c82a8c0517523a1c04f40bf83ea55a431b8007008a13f41fe8001109a1b3c13480bb983a482a02cc04f027a0cd417480450c622a6c000862b002207d4004863900b2026c35a86b90612302c2e68d9d06aa02ecab480fb021102ee00086390d7209bc02280110c6e07d400480e719320d9c27f81a7028a063c0c8826b18460d1c0d1905d1ada386c8768613214902e61aa8001083a417c5d48eb280b3013c09e8335008a000431581f502da0a3c02c83090ef2305403080a39d9e1bbc7504061800218dc48b88b30cc2434c0c989a080b307d4000816d051e0114315822f295a0f6c60a80eb122e3b32027c119008a18c400881c9025e072c098804f00b20f7c1f080fb0db2059c03094f5013600040fa828f01710186022862b0002036431b81f50c721c0c38d87190ef2370c35c826f0ca6554403084fb0d1e1d6c0d180a31d9230743cc89c2814718e431b868f001200042398011083a028c0ca80910b1e38547058b3f1bce12a490040a38c7218dc3478009000211cc008841d008a13740038103020a0604200811b0f7e07a40f681f7171e2c44339905880c318dc2744059800204c400881cb025e0724022862b03ea0a2c02c871b0e321de4426945280b300440e581c903ea0a2c0278237000204c420e812f008a53d4051805900c239fc73d8e811cea1d7c60a8a5d0a02070a030c011039204bc09881f50396) (ReplayFast.packedGroup 6 0x140c27d84730172245c82a8e7d0ea236544d589b5135a004c231869d1cf64ff466540b9808a02a427d850304de015404f808d03ea090c02786310c56000431b863903c2532c1ec8c15243a064c05c89190d1e267c06e8c1c815309bc02a809f011a07d4121804f008a18c43158001015213fc5f8921d186a0f640f08b388153000420c826f00aa027c04681f50486013c0038637001218e423983fd01523994a65819f029d027e04681f50486013c02286310c56004400386370012140428284fd17e20ff490e83d9117a07840cb809f0a1202fa046c1f50486013c02286310002001c31b86390d721b3c36a86bd0a02141427e94cb17e20ff448b921d011a02ea02ac26f008a00040fa86391f7203b402c86b90a0213f402a4059809e07d46618d231a6e360437c8cec80ab000420c804f01a207d40038637001218e423983fd197a34b40eb8d191a02346c6598021084a0bea027c04500020044003863703ea013c02c85010a0a13f420c83fd00ca326402a86d304862fc407980eb020a04344d48919135a028465d842519710436082804500b2141402780070a02019400080111932002431c84fd08e607d402a86d304862fc407980eb197a1b3c31b83fd08322e6c62d8a37124a28d405095a2820b03cc075804500b21414027850103ea001c03280550da6090c5f88001002232648468d1e81e701540008011008a01642828c99009e1abc4ca40eb808a0164282804f0a0207d4003806500aa1b4c1218bf10d9e0024000863909fa11cc31b83fd083225044d089e113be30ec5dc8c5b03c5015600480010c72011402c84fd08e600442828c99009e001c28080650c6e0ff420c81f5051e03ac02a8bf101da278c4d08d090dae09a490440ed987a424a02ac0eb0002004402280590a0a3264004863909fa11cc280841903ea0a3c86d8055009e001c03282b924aa0ccc19c88bd1ede04a415e8361144903ae0008011008a01642828c99001218e427e84730a0210640fa828f21b60154027800700ca18dc1fe80d901da03ac15c855924aa0ccc19c86d707ba22f4418875b167a07a46348e4b019e2ed2075c0010022011402c8505193207d414780090c7213f4239804f000e1404032841917e2330c6ae8d6901d612a449440ed8002004402280590a0a32640fa828f001218e427e8473009e001c280806508320ad407680f307ba08fc13480eb0dae064c48c40f38022011402c8505000232640fa828f009e001c2808065083213f4004863908e603b448b81cb056a099c1b386d71cba064c030c0eb1231016603080d30002016402a8105182a03ca084d1dd21ed04160308059009e00040fa828f1dda05b409b40f38c6e01140308639003e013c02c805501de002400084ff08e6001c28183fd01e61dec081c19301ef26ac4cf8ebb162234e2079c637008a018431c801f00b201540778009000213fc23980070a060ff406c81f5056e156412080e507ba22f419c91a70eb603c659e8831034606d2077c009000218e402284ff08e6140c31b81f50cc2197410d82b7025608fc072828f182a034c00f883101aa3b1473788ab1d7903560fa828f106203640b581f520ce42bc5ed90f681a7011427f86370c724122030c05900aa013c02284dd000200440fa80090c723d8464c828f182a018405c864301a613ec21f845108e6436c06a80ed122e03ac0e589291232247449b89131262552414b85ef074e0ca446a920f120a0da43b48363069a248a076c1f5051e59a486d40eb800203744f189a1178635742548d6881bb00040fa80a1129a26b40218d2304ea34da06ac0590002004464c8045009e07d41478055182a018405c80d308a20b1432d83330e2e577a069c0070c6e01948598660817307d41478001000e002405c8243032624644d68c050142030eb348cca817301140fa877b05620904046c3dd04c90186000805903ea004464c828f00aa30540278045000e18dc31c8061011a02e42ac806509f61a3c41880912606068c7629067215e463487b8ecb0032119205cc1f5051e001c31b80b900ca19746618d231a9234dc6c0812b04ea0d6411f80fb13b902e602280010c6e002431c841f09f610fc223845108e61a3c6ae8d55198635a429d8d768147011400381f507b20f6c92a861704810156022862b0ef20ef402a408d83ea0164000801119320a3c60a80a3000201640fa801119320a3c60a8061007e090c10d804f008a023405c8529025608fc1ef808d2006036431b8639152a07d414788311d96033c48d40b9a00607d41478045000218dc004863908e6141c347843f088e20c48ee8e65025a43da046c1f5051e011431b863900be247427d80cf0d1e20c2030c05903ea00040088c99051e013c022862b0c6e18e40308bf1011213ec3478c1d122e072c3bc8c151a723b2c06790031239018602780450ef601640fa800100223264147806103960154086406183ea0a3c022862b00021de460a8cc31a46343c6a48d371b020d6413a89dd172e49644ec4059809e011431580010022036431b81f5001218e435a86b904de06941dd945500aa01640e48dc308e61d4c14595510a0e0aac347841f0ef61d6c0d1806105e1022649f891b0086267a030c0450c560ba46058cef00c2055460e8cdb133d01860fa94c900c2356c8b6905321322e3c5c8406183ea))) (q (ReplayFast.packedGroup 6 0x1ae435a83bb0022036431b808f17e213ec021865f2db604ac1b38c2f04d21d5404481a30f7e024458881a70712087c4fc4043800218e402a86b50d720eec02780110c6e07d40268bc51782028c17980b706b2010c0bf8363035a0e04048868b0346375a05bc1f5016d028e0fa8bc1009e01144dc80ff0146010c1ac80b7a15a08a481240439246010c4a340a383ea2f0411082272bb5023e02f804500d213ec0478bb9009a01fc04fcb9f009e2f1402681f515ae027c17995bc813f07d4ade8031006e088c5ce91b8811f015400080d90c6e30bc13487550346351c3778d7a80d3000431c80550d6a013c31b8661178a2e7cadc80010832013c02286310c5629e4034901f1816255450c811f14d501a60008419009e0114318862b14f2192480f8c0b1292283408f8a3a80bf011402a8099000218e435a86b90d2e013c318862b09ba26d448c82a700be02ac06f87c30f96221c46f86c70cda01a427d841906aa39ac80f89b080d309a45f7405f923226d402286370c722fc427d89ab1cda022402cc14504d10156022862b0002004406c863703ea002431c80550152017c04786612db6140c27d847300b20a3c034957d018a073c7d78b6b07be1a3c3ad81a3167a076c0448b111c421efc0d940598012000431c804500aa18dc02f808f0cc213ec239850319de02a405d8031009e18c431589a1018e2f0c86d8059182a01843b9901f1816245c0f88cae811f017c02a80a90c860114810808f0a06030a047c03113d6013c022862b000200440b480090146247406381e10ef2260c48b8c15028627c202fc055015202ec01880450002001c31b81f5001218e435f85010a0a13f436b805b07fa11cc4f180c700be436c02c8b7d04d248244de821b016e307202ac031008a0004003863703ea002431c824300aa140428284fd08320ff4239805b13c624744d089df018e011c62d809a80b701142828001002207d4004828f1da2073c062405583ea090c018804f008a18c431580010022001c004805500b6064c6028919135a26d414780692afa026406281cf134e26ec7d78b6b073a0f84aac899f243a2694736836d127a26ac18f84fb02fa2fc47b98d4880b707d41218031008a18ac00080070012016c602957d0365016e02a81f50486013c02286310002415402680611f5e0f8490e805b09f62fc4add873506a9016e00081f500c20a3c7d782b3008a18acabe8dd907be01a406c8637001218e4239868f00b61d6c21c81a3167a1efc047825d239624a2030c04f000200247388c1480b70024000863908e600c4022862b01b218dc34792091f5e01a4abe83df1bb21d6c02d405583ea090c01880450c56000400880070c6e002431c850309fe11cc1fe80c1049e034c00f8055182a06cc6ec8eed00d2063c981805b8346489459e40558c6e011431c81f50486140c004800109fe11cc069801f000e0ff40814031808a18ac00080070c6e07d4004863904de00c46d280e3049e031c08e8c150a0613fc07280d307fa007c02a805b048603da02dc031008a00241378001018e3694315824f01c603ba02ac031008a00241378001018e039428180e31b4a18ac1278c150c6e086c138403184de013c022862b000207d402a884d199600c405480b900b202ec02d9003017e140c030891704420ebc83c90b706b2027a05fc0a9009e01143158001017e030c48b80a303c1030e02286370a0a0adc32e812b24a902fe02286370cc214145f84061809e01143158001001218e428184fb122e11cc0f080a300c1016e05c805a8177011400093988173015401880a9000209bc022884d009e18ac61e8d9501723054a6587730ef20f641ed83b724aa077c3868cee817330f4018800104de011402a884d000e18dc00486390a0213f423983fd019502a602780450c62487461a833f19dd00c6000826f008a01544268007001218e422880a90a0a13f46be86d700ca11cc958821b04d204fc0188c3d1d5102a600080551c620114228826f109a013c318862b0c6e18e4330865d043602a427f8c0101de1dcc80f8c0b01a607c400f8d95187a0352054c0550c6e01142288661043619740008e3104de213402786310c56001c032813f0062305461e8e870ef2407c1eb96a1199a5aba018c00104de011402a884d1996013c31581f500b6245c0dc83af013e1114018907906b242da04fc001144a0284491403180b600c4000826f008a015442687971995016e000826f008a015442680c280ab09bc000863900aa023435c805a811b011400381f50a0214146be8065067e2f2202dcccb00aa09bc02780450c56000400381f500b613ec27f806500ce0cfc12083db2ab20ac40f08779122e305473e8d951cf60bcc0fd405b80aa09bc022862b000203640038637001218e4239809f011a016c281877b178e0ff482d833907b20f7445e801f0ef21d6c60a80f0813f0024000863908e6332c02a826f009e01140fa94cb182a027c283841f08921104732966903ea400c01080a904ea426c17d90a28153437c17d90e4813f09bc000804f29963054022862b03c20f5c004863908e6036400386370a0610641fe80d3003e1d6c75481a30211016e02a8045000e18dc046850307fa016a046c001199609bc0fa89172cd21bbc4108e8080ab09bc0278045000207d4004863904860154046809f0152) (q (ReplayFast.packedGroup 6 0x18c4033833f02c603d4000841909fa010c01f862b002205a406c81f5001218e404c80c7018a0aac1dc8d6504820d9c34b86b50c8614a41b481a7203e022c3aa8783015624944948935122a24b42e381e7033a1fe4a8e401f81b2014400f80550cda09a40b5401f8002014431c801f0d721ad41dd800f1b6e011202ac00100a218e400f86b90c6e0164022800f00a200042838441001218e423980430062013c31b81f50d1e37dc6f38dad1c162cfc70a8dd7007201fc17991b8803f0144021800f008a000406c863703ea002431c801f051e039406283b91f5e2dac1ef868f0eb605ca026c03113d63f2c48e800113c6010c022862b09ba00440b48c1500c241dc4c1891713ba17c43fa401f803e01340218031123a011426e800f007e01444f58fcb01c21f2c46f862b000218dc31c82690cda1a2ca8c838f182a09941ed8778809b011400780510002141c2248009018e00c44f0863908e6010c02786370d1e013200fc0010062278c02889eb00aa002431c84730086003c02780450c6e140c07280d3003e106441881470d82026a02ac0510012000431c84730086003c018804f008a18dc0fa84512562141c07280d3003e051c14789bd16962782028c009000218e42398043001e00c40278045000e18dc280808d0da61b5c02d83fd04d2038c4f0804d937a2d2c0a340438062011402a804d0086141436986d700b609a4742404d801e011402a845100a202ec321803f009e18c431584dd0002002431c84fd09fe14a40268099018e03147d786970d6a407c04580ab124a24a4044892c8117003c02284510c8600fc26e8001147a2964535808983b22224091404d808a13f4007805500a200040fa8639009a003c022805508a2001c27f80650a5213f402886430062013c318862b000218e44f5891d0d72017c1ca83d704ca26f40458963017a27648d58069182a0184605891718d63982034c031123a07ac7e5800f007e011431584dd000202ac9078917063610544ed405f8002011427e86390d7213fc018891d13d6003c01f804f0c5607843bc8917182a02aa02ac00f0062013c022862b0002001c0fa80090c72023402184fb09fe0194033833f04820f6c07d82ab13ba031c35c81e10ef2245c60a8ea11d9e0d64747404380aa003c0188045000218dc0fa8639008627840a2805f01d203940264063a89a0a3a02fd4f704d20004008800901224c0c528805f018a05fc0c08a2314961d04585405fa9ee00c44f0804f008a18ac0009587148a307202ac00f0062013c022862b000218dc0fa80090c7211e4239805501a609a4283868b028a11041c780c70d72436c13283db01f655640f0877913ba276c48b8c15088a0bcc73d405588f2010c00480010c7211cc007803f008a00440b486370d1e0154283809108924c0c58889d51392246c4e8805f01320314568817f03021f0c4e189cf113e16e202fc031137a0024000863908f211cc02780450c563aacac38c5080ab18e431b84790d1e010c004800108e6003c0188045000e07d428180e901ca0ff458889bd009b0a3ca26828a8087003c02780450c56004406c80090cda09a40d1875b26060e141eb8091031e03940f0400f809e011400080070c6e07d4004863900aa003c28084fd0da61b3c23983fd0086017c0268481090a43446e99047194a452c7da8f9d00e24732026c05f0086011400784fd00aa1b3c13481f50da6090c4d589c704c2013202fc045001e141427e805503ea1b4c12185010c6e18e402f892713562b740238f2880bf010c0038045001e141400484fd00aa1b3c13481f50da6090c280863707fa000431c847308322d2c4e2899f18ca3182021c007008a003c00484fd00aa1b3c13480010c7211cc0fa86d30486140431b83fd0832017a007c0550d2e013c022862b000207d431c86b90d6a069400785590ca623cc15580a9013249541ee812b117a0ce402286370cba111c2818009000218e429484730c861c0c26e80d904ca05143ad81a3008607a40da81ed129629344938a4f053e50da021d02d2051003e000863900aa1ad435c83bb008a001c31b8009001e370c28184ff048e106423983fd01a6051402181a300bf017c4d489ab133e076c5888b8f084e380202fc031009e07d40268bc500c62e6c1a087bf00e2027c015890710da0d6483540438022002498181ad031d003e00086390022233c02780430152015461a80450c62487445e833b066a058407a80010c721ae48d3805f178a018c00480c5037204fc31586b5034a1c6429983e107ba01340078f2900560494903863703ea14b45828b9b08b200541aa879500fe384a007c07104ca003c0348037013901a60078125240e1e5400c95b6801f00ac00787d280c707d45e08b9e80bf318c0088169136a24644d289a7134607ac153946b0ff620d437380b08087000431c80550d6a1ae41dd804f008a18ac0fa80432b0e102caa8806300be24f45e784fb17dd018e00086390d72013c022862b2b0e002435a83bb03ea1d4caa880d90c6e2fc404484fb08e6018c3478c1d0eb62c1452281a31622051a02fc1f5000218e402a86b50d720eec02195510ea6013c02280d90c6e01a427d868f0eb6068c6608d4719d634d46bd86f91a41010e0228001001218e402f804308e613ec5f880688087017c0008009018a011402a80e70c72) (ReplayFast.packedGroup 6 0x594c03d8107029a05141429699038200340af81c50072000c3cd8807105205a440892e482d3067c89d415fad320034041807b02d2051402b81070112026c0bb8269102256cc0af85a5278e06c41ae81491f323c9c9e08d4e819b041c066965282a300e4acd880b1bea05060d68906819b041c0a681450282071404f8285010616bc06681b90a2214542899699001a07040a880711c3905462998039038e443447a815126bd071e299803904be4bb41749670838b015c0ac4141ad32051414281c10106041c0a680570112026c13488112b66057c0ac81770b5e16ac6da8ffd1dce33e43bc8141016a1d1459141778106240c289851107ee23a425c84708217097c0d541078dde05dc0a2814d00ae042c0d78e2280af015c03481068387008400c8e08835f01c40d741c18106070205fc79b017d07063338ac50b4a16ac0be87790c62150c0cb86de817700e405d41bb86ba20443c941b7900e57d20dac79b2ba502de03f80b68367097c33d41af80720064b0240ef80422034077413f8f3604fa093c12718962a3a072c02f01c906b613787c0835701ec8ff95c283530d645a4405380a65a620d3c48500e24e0a0d2c6ef22f5068e058880b2a4d067e03d96212c5a44520cec25d24cd066612e92e4818f097cb1092e5228d014e04184c9050e2a1406380530429065e2c18714832716bc5624191a7da53c40968a9309b1041e018805f00af155c185821700ae041a0a8c479094a11c209dc1510aae063457b85ab035d015e02b813a820f155c083946e811b16bc046851082ff00d40bf418f806a572a0c6c5570a2502ee03f80ba8313120400b83c8830701c4b0641738a56044c56480270166060c91881730941060603880170301060e01385712462111c08983e323461544932414d830605320c3c0850015060e37786e920dd06068ff956282ff12bcae2417b8d5605ea0bec66701062a248b8847282f72a24238417984f6241a014c01300521dacb0141038036040a0bbc6e9220904ae9e1812a82eb01b403b8db282e7494c90e417186ba1b8a0b7d04f0036373a0b6d5c71e3505ae37786e92339059e1ab80e682c70d64073416187ba48720aed1150dce44420accf990dce3e520abd13d0dce45020aad1350dce44c20a9d0cb029f1b9c867414dab6a41020a5c4370289051e89d86eb227105162ce9656828744ec3739136822b1bbc08a413f84be202c41481ff25ce1fba09cc37d1b5504d6291846e8267006cafd41318036475a097c49524f504b624a8244825701bc5f240d78902035a094d4a10db9049e24a86ba824b0d04652412380360662090c0791071047e03d91c8823b00545fa411b822a422a08cc25d1c45045637490ba821f1ba48ca410d8dde042e3748fc082131bbc3748ed2820b0b4410e408f86ba05ea02cc22300b10236047805f02160232047c08d0baa023a051c0710145016603f805881b3008c06c41038f3a21fc23e96bf27964d7a080c019003a366207fc27500ee00cc43682c3247903ee163813f2c5d03de21380130f3a4a7442f8533277a004207ac641160903ce6a180f1895202b2077c47d2afd03b6009801910a503ae32083f881b30364001404580e20112074c25d04424e1c1e840e780ee2642072c4270a71038e31e805a81c3145408040dd807612bc9a3865081b34704163819881ab056421d40d380de01ec03a8d8881a30064b5240cb8a360402022c01904ba011410140c58032097423240b7a61602da027c221009d030e25380ac817b109c05e400b804a002a060c52b0a1e1f5c299858f239d02fe12f9602817b4d34207851510ca144443d936c8177129c47a9391240902e68da91748063155c01840b78452202c45f864f040102c600e959a8013009c29587d728de143c244854f001102ae2fd939e815300b431140a384ba105a04fd663013b1bbc374901880030004939409b80024bda048c001183d023e00084da811b0004614408b8002490a044c001152101a600092ce80cf0004953406580024de2031c0012455018600092e080bf0004943400b8002002a02dc0010c7501663cd91c5102e083a02ac01b27e501467f386e91fb1013e12e88a2809b000490f4045a3e647a2021c277094e010c3a287490d4e23449164043894e09dc22e8bd904a900c6a37830b0a261c6c2fd93e0803f17f457b4011884e4d2a007c52b0c2100262e785b0800f01c412e80192a21000631c800903ea001c000804509ba18ac318804f001e00fc00f84fb09fa13fc20c806500ce0cfc02a80310132031c06280110556359412086970d6a5a5c321901f011602ac3618925125224b46ed88d4806301540078007008a007c27d84ff00ce13f40218031009e18ac000863900a20f6c15581e113d61ae448e804d122e553a028c045003e0164028800f09f6001c27f806500ce0cfc27e8031000218dc0fa863904820d9c13286430a520e54a27868d051e0e2c4f5804d13b246ac034405980aa013c021814680ab003c0038045003e13ec27f806709fa00c406c866d002201443ad805505560ac4b55405581b219b400880510eb6003c022801f09f6001c27f806500ce0cfc27e8031000207d431c836704ce018cb554051801e011400f84fb000e13fc0328067067e07d41eb83df0ea60904321805e8023003c022801f09f6001c27f8065009e)))) (q (q (ReplayFast.packedGroup 6 0xc601886e9009500c601886ef020e00f4023c07700da37ba01ec6ef0dd21facae9910480631ba4014915b0052002408386ef0dd200d40188f2f10c601ac70482632496435a018c6ef006a0b440248e08805300c4b2f80290062002408381872d1600d40789652805301440268107001201440148031004a100c01e809f1d32113401a804727b6449c78d8df5083e068c0709268807b479c05980250079014601881070022050c0a98811006a1fac9e3880b1052052497581f280630424083808f0061011ea7d939129ad00c6018804d0012041c2cf802500ce00d437486ef013a466c08591048063041c01a800901660094201803123ce00f4374844d1c2e439c7898f36807b1a246098495024e09342e98759025e0f7c0944031820e002405980250dd200c40338e1721ce460c8c2803d230e098c5c14031820e1bbc3748035006206740284031806a00c487e810b233100c601a8167220900a603a809e8023034c0ba40098012493c07680098052597c0148107006a00c400480790952057405e8092801300240238031020e00a405380ad2ca6199c00888cf10b2129405c40ad80f64422053c0091a8601ee04286670325011e083808f008e00a400480a72ca5011e0148107008e024a018c107011e00240838029080601ec018965280f700a4083800900f600d402380c30286029c056912904be02ec13480c7159214ac39591231bea02dc93b40c785c605b404285af0cd253cc23a84c50d56124c58b850d0eaa15f437d40c3a19e432c86190c70e9602142d78ac90cd211d47858ddf08f248ca05bc479016d011e0a18153008e055a05dc07700da377a03dc009020e100c6a58d431a9e2b2401882e315e209a46518d4704c601ea018c085006102de12f81b30f724cb2056c07704be12ca053c467011500a608481070052023e2548079006a02b2014c0290b3d00f625784a9230d00a6004810700520424374816500ee00d4a4087eb1b06217c414803d002316bc9d18010807b458c0d48e0480530024042810708062b2401882e304d200a4aba8c1d007a2f9c0b4808f014e3b2406d8d8a814f1bbc09f8d9100e202ea047ce8d0e963a52014c009020e100c04280310dd200a203dc03d0e962f9a014c02900971bbc8cd4029959200d403d804b04be01dc014407babce37ac02490f880972bc46568d79009301b4afe403183120642004c177249e0022017c67f2aae1c4a004c09f033e05dc083804b001201ec74d8cb7005e3a8c102879d10be1b9475280311c8201249d88e97265e02dc08e8e9f1d3a018c750404980f61e448d98003100e3a8c61b8c3901863a840d6804d1d3d0026025819f02ee041c004807b2a3621ac43f885f0092023c2548159081a4452047c049006a01ec07b9108809300d403d80f28013012c0cf8177020e546ca04887f101620a40538049031e1b9400480c7019e190401880651f26449c0479140819f451c0ac912a818f44940ac913a8013097c06392e52376002479340a7aa3621fc6a181591a9d012e0bb965f033e05dc08380a7019e5024414880b2a36217c01a807b033204648e092e52376087488a8dff084e004428a804a81f7202c41481ff25ce204a067d40910523f4c9728d4e814f041c0cf8177014e024a023c25f24721a040d28823008e510a053c03500f650244058829019e03ec0b98199014e470497291bb0439029e12b825d0292039c6fc80a71bed03eea04882900f6046425992e52269033ea048829101600d412f959f26524b948a291bb226a05cc10e4093ab62352a025c0030f5e1eac067825d2c0e024c07d804a833337ec0cc9144835b01ec12f959f04a609440ff832305ae0d4c14b92d4834b00d4257827b0e0248e20c7d51b10fe44a40ac91448093041ca04880b00ea00d42018697095e05fc0c7829327ea14cc3e682e3034602b420f91231e360b64a08821b00920c04a308b30834701d401a80c32251067e0bb815283134fb409686d10d9a1ac4adf417781da04240c48177020e00d403b86e90f2246cc80c81a91b7106768098163203106260288177820e05940bb818900ea00d407b4189a81220a4b1080350dd2059c0c486ef22c601348cd418986ae1ba405a8e2882ef5024414807510160d5c3748cad04ba14da0b2c6e902c905a63778ed282bf00240a2415989524d0209fc035005e331a083c14b0203035c077d1210dce447206dc1a904ba47d206bc14b01831ba40d240bb85a65742003c357000d02062cc819c80a7041c0a9810700a602040a68e2302ba02c6077880d0a390206029807f028a015c08380b1050e4bfc026821b01760204060803901b6040406b40db9bee068c78f40d780fe04fa060cf991b4e3e445a680d6810341146de8f5d207a00e404040bb809a2c1429588ed0c6a036c28740818902098403f8ef1002e062400193c7094a1ebc10480950102521a058c05300fe051402b8107029a056401c80b10136030404081511fed02c60a2810700ae014c0a68159007202c404f8151020202ea0a8d1411bf203361ae80b48163015c0ac803900fe017c00680bb1e425a14ae3913c80a7051408380cd00a644b481c80b12212014cb15805300ae3e3c01081508163041c0299039028a015c7c792ff043601346fa9125003201c40f981bb1016027c058808101363c6a066c107019a) (q (ReplayFast.packedGroup 6 0x560409d801e801b0134012814d0dda010c026802501561bb403385af001a0634af08eaf00f64592021c0ab00863abc70380d121b1010ea37818d0aae007c45085a70116023c0218778804b18fc2278083030e051402d88a1004a19aa041c00b256218fc043846d00b501360a680610076059429a800f256200040448479013e0d5c05a86e91b4638bc0268e168007006c03880030f5e052c130848503564f1c8028347010a16bc04140ab81ae04340a686e90dde01740d78e2e81533d1c8489194814f01fc05f404582960112049c0790b39009e708806f1056066c8f780270fce02243d781332291024601d80c08117495cac04083a752065201fc6e7023500de01f811a800b001401b405980b2005201ec629007901f600d91bc80f7593400a407781fe0052039c6ed002901860288114808b0114860404f80a2013c7b3405f82963e32027c0151ef5013603e801d150d011600a907c807f1b9c014c115210d00460148667092a044c04188a5153e04b41f18011007d010e1de83b7026d00462258010807f125429180ea807b151406a4025a3ce00941e685d12635004e00e80210026355c0078cd6806f00ec01380611e6900ce01a948080631bbc00a402da1f61b9c87c4015829600540774023a3c6147a00ac14d006200b40108e1d00e20974019801500a603140749359106e05540498823058e008c09184850286199c07140158106018400a80928067053470e825d006200ec0168037013e00f42d780330cd2144c02981570a66037201bc0cd228a032c79340339c3a00c401d85af154600da00ace1d0442005477a8156806300b401d8072802b08840418669002a202ca938e22805b00b413a803300860532016c053028a00b403d8089007e003c0418031029a044c0ab804d28de155c93a8a990a4607540be877901521c6c02282e904b63252026c15704ee05340538043920e387201fc113010616bc288852302f500de0a6890704ee055a016c03f005a442488391150086443a016c00f029a00dc012802d00f2029c320804c806f00fc007814d00be027c70e825d006e51bc2ab818d27c217f409e82e902ae194412d8823223a06dc78c4037829a00dc05a890706ba09dc8a0404d9c3a02b40278092807f00fc03d804d005b00b4012807680f351bc2ab818d24ea2a640e493e080ef05344088417012500fe01f804d00f500fe03d800f007e51bc0c6805f27c2172c03c92b124e900fe0458037012200fc02f809f0152053400c80b506ba3f747f1807701563c9a054c2e505c609a46de88b1169e20445ea4091811602440a680a3012502466de88b10152328a016c07f005a01c404840ab890202aa00bc017278900f601e809e815b01940ab40ab84c2573401d95150256000c0c093c711921ebc13992d10cf2025c606837d15a20d7c41f87c4804f00ec01340a780764f3a04ec73f0305026e00b959a81231b9c70c408f8a12065c298408b80fe58aa03dc53502b901ce70e807300ed007e030818d0aae007c0c58af6803f0634a378557003e4f8203cc18d28de01e49f0402d80fe00b203cc6290bee02aa01bc03b006e3e3203ac01b034d01ce0398102802b0054072402d80e2385a013c02d1ac5003e03c802700be003a02ec16502a5003e03c808b02be03d403c8091011601ec0a6852b26e201e40458091001e027c0a580270a1e1f5c299854f0b1e172c2d883fb0b9e107c08b811102b6017417083d703ba023c01d936b10ca21ac8d9887b23fa01dc8e884a5019209bca0a80750dce50c4878408f84d20b947ee8b8f16c23062045c083013501e603c814b0f9a14cc3eb858f00a601dc8aa810080f71f340a5800f0c5a1f5a03cc079028a2b24089852b004e51bc36f87d7091218c404d84a102c2061203cc52b004e01e436f814480f3112424783fa80ef167cb294075821e44d2008c01129420f7c3ac404980e20122036c77f0271018e0e1816e80a70424b2f405180a60022024c2611035011eab1920d0e2500c6334805b00621b7c318848f1a6100c629183f51a6100a60a586670322190424a8005263249e4549813480232a3c549812680130534008800900323872008c009003235c2004c0092cbe0424004c0310022002403d80291c3a054c0589652807b019c2338ada801300a401880090022041c0318155006a01443ce885f007900a6008802902b9002602380110062041c01a800908060124b458e99013e1e7443f806d04722ddca49863d07660a441578661083e05fc8a08159224d01b601a878f0f761e7443f886b00ea186c212912f00ee448a024c0350cce01443ce886b01c600d403a809f1c4605e40a84047802200a48878107002200a47f69409105242fc0b891148023004408380350b3e01e4078401180da0044018866d020e00d437486ef0116011c024406d805214d2008c03100da199c0358193002101b603680310cce19b408380350dd2012402d406d820e00a4004803500da218c03587eb10525784047825d2c0e48e4169915e80db00d40368de1011f380c0b18e0880db00d4af08f130dde3cba018c031020e00a4036407784f60484073406d806a01b486380770fd6202c86381411bed01b605d806d006a06d40a94075a1924794862406da17e01dc12f87eb01f5014603b80751fb101263ce885f014a00f621283ef2539) (ReplayFast.packedGroup 5 0x1f2c3d192bb105a20f43d0881d037e09fc11885110b1e008c350877d0e8a0f54454835f0eca0b0c38f832e80471e0c34d87a91151007e2e0826100e2121400d801f1202539c28b88ff0ffa1e8c01183ed026201d442d80350f662b449d34023a9ce23fc34a87a311ee227c95d8071090a1ff4130801b08421094036802300fa4e9c3d987b70f5e1e4441488c710ee00d401c84070812060c33c87d1073255342d181bf0d3620ea011c26100e2008c41488230fd6230456886788047098403895630532010406f879b2472231ca698678803f0984242801b00464e9c00f867911921e7c04e40238f6e20a404e401f86fa1dfc2e081e700e2121400d82a709e2007c33f83ed08461cfc0c18825105246cc3cf88cb0042026c3c887eb080e102406f91d30f861e8c39e8737257622a435385f504f206fa010c5c10045007e42d91b30139005e1308071090a006c1f8962910b6217c3d991b3115e4e9c04b81830e260a9c278873f29ce23fc3d180330ffa037a005c0510015004600a811a80170044005801b0002005c01d80150356098412e906a802f002c08d40118022002c028811a8023002c81a800b0022121401d806f0036098c3f88d3d002e036478a4011800243ea005c06f003600441ae800b04c212140c188251052208c3dd87b710ba2304a928095012e47c4af4867f07da0fc438986770cf213bc2e084230e960a9c28f88951126223c46d869510a22b4436484ad037a00d413d80ae8017004400580010dde00548418007028d004637791c280170174055804f06ba006c00080392b5e02d4130903c80131bbc02240018002041a003c057001100060a680070056059400680ab000e00ec33686ef0016000401086e905860b0430a80a500c9000633280012152018c03b8eb1011a453c02c80e322b1002e01d80b51c45001e02880368003000401b801100ba0054005806b020e00ec007814d0c820f9437786e9015201940034011804a0044000814d022a007c0844011802200960008024805700540a94011815605143208b0500ca004403c4001829a19040a58009028a014402b8b0500ca02ac02f80111e32325489090c11be6445c040809f2c0e00040158d408087052c077403d8dd20052012c05d002a00da006c16b0dde1ba40b28061029a00ec13b89071c5d001e028811502ca0094006814d007a003c37780ab020a010c046804d0dd2001c717404d99fe36ec77b90168087024c055403d829a00ec0558025001a049437791611aae09dc499811f00fe3ffc046914e804b04240a68061001a007e02e801380ee1bbc009400d80a2045402680ab004a003401e84df0aae))) (q (ReplayFast.packedGroup 4 0x52c0068a85011a11e485482530f26088c763400d803200543779149229e00ec0534001800200b40038001002a00f40254007806e0144003400982960034008804500124932008c00d000f052c02180ab000e45e2006c051002200fc008803d001900460148011001b005c00690ca802f00340a74011801a0052005c05d04c201c400b84850016006c3738011040a1ba400f83f12c52216c3d991b3115e4e9c04b956303061c4c14c84f106fa0e641af884310821f2c41786950042037c13f869d247d008627880352472028402a954c803f1ba41308071090a006c37a85190a36011c38988c711921edc3cf809703060dbc1cc87a50341004602e80170dce00443748017890a002c00d8017004214541f8885b10f63f9c01191050dd6440c0c6801e8047163c2d796bf21cd008600b91050dd6440ca37801f8156432a00bc4850016006c0388261002e007c8308097084210943db8829118e558c0c187130cf20dc42df829b00421b2446b88f90e7e1d32010c5bf1052558c0c1839906e2098403891e900921d3447b883d00c20d7a00fc0170a2a01c4242800b0036079c2e0801f005e011c38988c3118e232445788cb0f6e21743cf93a72bd20fb40c18299084610841b78399004203f407c809b0bc21fac3cd951501be101c20487c30f8e) (q (ReplayFast.packedGroup 2 0x52001c14d000e00540a58003001a003c00286ef0209001600a80912c0d000e0a6801900e2000400380150156052c242800b0dde000c8b5856f22f1000e0a68007002a0004377800b015600240a58aa300d20234001858f1fba40140138004801b00040a68007002a028c00c807104be02ac04c80090d2e) (ReplayFast.packedGroup 1 0x17400380150dd2001c000814d002a00c4055825f0006014c03995cd0c42004c8d0801d05d2155c95a8f468007017400180071ae2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42592 : (runProg 6 (evenMask 217) (s42592,get4 s42592 0) p42592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h67 h70 h73 h82 h85 h89 h105 h115 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s42592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z7455,(R u1 Z3 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z4450,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1763 u97 97),Z5492,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2433 112),(R Z6996 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3674,(R Z7582 u89 89),(R u65 Z231 65)⟩,⟨Z1180,Z4726,Z1180,Z1180⟩,⟨Z1934,(R (R Z6521 u89 89) u122 122),Z1934,Z1934⟩,⟨Z2771,(R Z7106 u125 125),Z2771,Z2771⟩⟩,⟨⟨(R Z484 u9 9),Z3878,(R (R Z7684 u85 85) u125 125),(R Z484 u9 9)⟩,⟨Z1394,Z4929,Z1394,Z1394⟩,⟨(R u112 Z2073 112),(R Z6793 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,(R Z7216 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z648,Z4194,Z7804,Z648⟩,⟨(R u96 Z1547 96),Z5158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),(R Z6880 u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7335 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R Z7497 u82 82),(R u1 Z45 1)⟩,⟨Z992,Z4514,Z992,Z992⟩,⟨Z1819,(R Z6039 u70 70),Z1819,Z1819⟩,⟨(R u48 Z2467 48),(R Z7027 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z310,Z3735,Z7607,Z310⟩,⟨(R u32 Z1216 32),Z4757,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1974 u70 70),(R Z6718 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7124 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z531,Z4002,(R (R Z7704 u89 89) u125 125),Z531⟩,⟨(R u32 Z1420 32),Z4963,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,Z6813,Z2162,Z2162⟩,⟨Z3075,(R Z7244 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z694,Z4258,(R (R Z7852 u122 122) u125 125),Z694⟩,⟨(R u32 Z1578 32),Z5213,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,(R Z6912 u70 70),Z2319,Z2319⟩,⟨Z3333,Z7360,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z148,Z3594,(R (R (R Z7519 u82 82) u89 89) u122 122),Z148⟩,⟨(R Z1037 u82 82),Z4582,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1851,Z6197,Z1851,Z1851⟩,⟨(R u113 Z2554 113),(R Z7057 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z346,Z3810,(R (R Z7634 u85 85) u89 89),Z346⟩,⟨(R u57 Z1261 57),Z4777,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2015,Z6743,Z2015,Z2015⟩,⟨Z2841,Z7159,Z2841,Z2841⟩⟩,⟨⟨Z567,Z4066,(R (R Z7729 u89 89) u125 125),Z567⟩,⟨(R u96 Z1457 96),Z5055,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2217 105),(R Z6830 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3115,(R Z7284 u122 122),Z3115,Z3115⟩⟩,⟨⟨Z746,Z4322,Z746,Z746⟩,⟨(R u32 Z1627 32),Z5242,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),(R (R Z6950 u70 70) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3388,(R (R Z7396 u122 122) u125 125),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z187,Z3642,(R (R Z7554 u82 82) u122 122),Z187⟩,⟨Z1105,Z4658,Z1105,Z1105⟩,⟨Z1873,Z6319,Z1873,Z1873⟩,⟨(R Z2677 u115 115),(R Z7082 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z379,Z3832,(R (R Z7659 u85 85) u125 125),Z379⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z4908,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2035 48),(R Z6768 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2891,(R Z7187 u125 125),Z2891,Z2891⟩⟩,⟨⟨Z613,Z4130,(R Z7765 u125 125),Z613⟩,⟨(R (R Z1513 u85 85) u89 89),Z5091,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2240,Z6854,Z2240,Z2240⟩,⟨Z3223,(R Z7314 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z775,Z4386,Z775,Z775⟩,⟨(R u96 Z1652 96),Z5438,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R (R Z6972 u70 70) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,(R Z7428 u85 85),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7476 u122 122),(R u65 Z29 65)⟩,⟨Z942,Z4466,Z942,Z942⟩,⟨Z1774,Z5603,Z1774,Z1774⟩,⟨(R u112 Z2437 112),(R (R Z7000 u70 70) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z249,Z3683,(R Z7586 u89 89),Z249⟩,⟨Z1194,Z4735,Z1194,Z1194⟩,⟨Z1946,(R (R Z6530 u89 89) u125 125),Z1946,Z1946⟩,⟨Z2780,(R Z7110 u85 85),Z2780,Z2780⟩⟩,⟨⟨Z501,Z3882,(R Z7689 u89 89),Z501⟩,⟨Z1405,Z4933,Z1405,Z1405⟩,⟨(R u105 Z2110 105),(R Z6797 u82 82),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3009,(R Z7226 u125 125),Z3009,Z3009⟩⟩,⟨⟨Z658,Z4210,Z7813,Z658⟩,⟨(R u96 Z1557 96),Z5194,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),(R (R Z6889 u70 70) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7341 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,(R (R Z7503 u82 82) u85 85),(R u1 Z89 1)⟩,⟨Z1005,Z4530,Z1005,Z1005⟩,⟨Z1826,(R Z6061 u70 70),Z1826,Z1826⟩,⟨(R u112 Z2473 112),(R (R Z7031 u70 70) u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3755,(R Z7620 u122 122),Z320⟩,⟨(R u96 Z1229 96),Z4762,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,(R Z6725 u70 70),Z1990,Z1990⟩,⟨Z2815,Z7129,Z2815,Z2815⟩⟩,⟨⟨(R Z536 u9 9),Z4018,(R (R Z7709 u89 89) u122 122),(R Z536 u9 9)⟩,⟨(R u32 Z1430 32),Z4970,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2169 105),(R Z6817 u125 125),(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3087,Z7249,Z3087,Z3087⟩⟩,⟨⟨Z704,Z4274,Z704,Z704⟩,⟨(R u32 Z1582 32),Z5217,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,(R Z6922 u70 70),Z2330,Z2330⟩,⟨Z3340,Z7368,Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z161,Z3614,(R Z7525 u82 82),Z161⟩,⟨(R Z1041 u82 82),Z4598,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1857,(R Z6247 u85 85),Z1857,Z1857⟩,⟨Z2647,Z7063,Z2647,Z2647⟩⟩,⟨⟨(R Z351 u67 67),Z3817,(R (R Z7639 u85 85) u89 89),(R Z351 u67 67)⟩,⟨Z1309,Z4800,Z1309,Z1309⟩,⟨Z2019,(R Z6750 u82 82),Z2019,Z2019⟩,⟨Z2865,(R Z7166 u125 125),Z2865,Z2865⟩⟩,⟨⟨Z587,Z4082,(R Z7740 u125 125),Z587⟩,⟨Z1471,Z5060,Z1471,Z1471⟩,⟨Z2224,(R Z6835 u89 89),Z2224,Z2224⟩,⟨(R u57 Z3124 57),(R Z7292 u125 125),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z761,Z4338,Z761,Z761⟩,⟨(R u32 Z1634 32),Z5314,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2375 112),(R (R Z6955 u70 70) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,(R Z7406 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3649,(R (R Z7558 u82 82) u122 122),(R Z191 u67 67)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4674,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6361 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2719 113),(R Z7087 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,Z3860,(R Z7665 u85 85),Z398⟩,⟨Z1360,Z4913,Z1360,Z1360⟩,⟨(R u48 Z2044 48),Z6773,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2902 49) 57),(R Z7199 u122 122),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨Z618,Z4146,Z7774,Z618⟩,⟨Z1519,Z5098,Z1519,Z1519⟩,⟨(R u48 Z2248 48),Z6859,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3235,Z7322,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4402,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1725,Z5442,Z1725,Z1725⟩,⟨(R u48 Z2406 48),(R (R Z6978 u70 70) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,(R Z7432 u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3500,(R Z7482 u125 125),(R u1 Z37 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4482,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5800,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2459 48),(R (R Z7008 u70 70) u125 125),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z267,Z3710,Z7593,Z267⟩,⟨(R Z1198 u85 85),Z4740,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1953,Z6581,Z1953,Z1953⟩,⟨Z2784,(R (R Z7115 u85 85) u122 122),Z2784,Z2784⟩⟩,⟨⟨(R Z507 u73 73),Z3886,(R (R Z7694 u89 89) u122 122),(R Z507 u73 73)⟩,⟨(R Z1409 u89 89),Z4941,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R Z6803 u82 82) u122 122),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3035,(R (R Z7235 u85 85) u122 122),Z3035,Z3035⟩⟩,⟨⟨(R Z666 u73 73),Z4226,Z7835,(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),Z5200,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2303,(R (R Z6900 u70 70) u125 125),Z2303,Z2303⟩,⟨Z3321,(R Z7348 u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3543,(R (R (R Z7509 u82 82) u85 85) u122 122),(R u1 Z99 1)⟩,⟨Z1012,Z4546,Z1012,Z1012⟩,⟨Z1840,(R Z6081 u70 70),Z1840,Z1840⟩,⟨(R u112 Z2481 112),(R Z7039 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z328,Z3759,(R Z7624 u122 122),Z328⟩,⟨(R u96 Z1238 96),Z4767,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2001,(R Z6734 u82 82),Z2001,Z2001⟩,⟨Z2823,(R Z7136 u125 125),Z2823,Z2823⟩⟩,⟨⟨Z545,Z4034,(R (R Z7720 u89 89) u122 122),Z545⟩,⟨(R u96 Z1440 96),Z4983,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2188 u122 122),(R Z6821 u85 85),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3101 u122 122),(R Z7262 u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z719 u70 70),Z4290,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1602 96),Z5225,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u125 125),(R (R Z6932 u70 70) u82 82),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7375,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z178,Z3618,(R Z7533 u82 82),Z178⟩,⟨(R (R Z1065 u17 17) u53 53),Z4614,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1863,Z6273,Z1863,Z1863⟩,⟨Z2665,Z7069,Z2665,Z2665⟩⟩,⟨⟨Z356,Z3824,(R Z7644 u85 85),Z356⟩,⟨Z1315,Z4807,Z1315,Z1315⟩,⟨Z2023,Z6755,Z2023,Z2023⟩,⟨Z2870,(R Z7170 u122 122),Z2870,Z2870⟩⟩,⟨⟨Z593,Z4098,Z7754,Z593⟩,⟨Z1477,Z5069,Z1477,Z1477⟩,⟨(R u105 Z2228 105),Z6842,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3184,Z7297,Z3184,Z3184⟩⟩,⟨⟨Z765,Z4354,Z765,Z765⟩,⟨(R u32 Z1639 32),Z5423,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2385 112),(R Z6961 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,Z7419,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3656,(R (R Z7566 u82 82) u125 125),(R u1 Z200 1)⟩,⟨Z1154,Z4690,Z1154,Z1154⟩,⟨(R Z1919 u97 97),(R (R Z6389 u82 82) u122 122),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2749,(R Z7096 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z404,Z3864,(R (R Z7675 u85 85) u122 122),Z404⟩,⟨Z1372,Z4919,Z1372,Z1372⟩,⟨(R u48 Z2050 48),Z6777,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2947 57),(R (R Z7204 u82 82) u89 89),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,Z4162,(R Z7784 u122 122),Z632⟩,⟨(R u32 Z1523 32),Z5111,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),(R Z6871 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3256,Z7327,Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4418,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5460,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R Z6982 u70 70) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,(R Z7436 u89 89),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3506,(R (R Z7487 u122 122) u125 125),(R u1 Z41 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4498,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6029 u70 70),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2463 48),(R (R Z7015 u70 70) u125 125),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z300,Z3719,Z7600,Z300⟩,⟨(R u32 Z1209 32),Z4751,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1962,(R (R Z6708 u122 122) u125 125),Z1962,Z1962⟩,⟨Z2795,(R Z7119 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z512,Z3986,(R Z7699 u89 89),Z512⟩,⟨Z1413,Z4958,Z1413,Z1413⟩,⟨Z2153,Z6808,Z2153,Z2153⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7239 u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z671,Z4242,(R Z7843 u122 122),Z671⟩,⟨(R u32 Z1574 32),Z5208,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R (R Z6906 u70 70) u89 89),Z2315,Z2315⟩,⟨Z3325,(R (R Z7352 u89 89) u125 125),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R (R Z7514 u82 82) u89 89),(R u1 Z103 1)⟩,⟨Z1025,Z4562,Z1025,Z1025⟩,⟨Z1845,(R Z6127 u89 89),Z1845,Z1845⟩,⟨(R u113 Z2517 113),Z7053,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3763,(R Z7630 u122 122),Z335⟩,⟨(R u96 Z1245 96),Z4771,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z6738,Z2007,Z2007⟩,⟨(R Z2836 u115 115),Z7146,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4050,(R Z7725 u89 89),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5003,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2210 u41 41),(R (R Z6826 u85 85) u122 122),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3108,Z7270,Z3108,Z3108⟩⟩,⟨⟨Z724,Z4306,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5236,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R (R Z6943 u70 70) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3380,(R Z7389 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z182,Z3633,(R Z7541 u82 82),Z182⟩,⟨Z1096,Z4634,Z1096,Z1096⟩,⟨Z1867,Z6311,Z1867,Z1867⟩,⟨Z2673,Z7074,Z2673,Z2673⟩⟩,⟨⟨Z374,Z3828,(R Z7650 u85 85),Z374⟩,⟨Z1327,Z4904,Z1327,Z1327⟩,⟨Z2028,Z6764,Z2028,Z2028⟩,⟨Z2882,Z7175,Z2882,Z2882⟩⟩,⟨⟨Z600,Z4114,(R Z7758 u125 125),Z600⟩,⟨Z1484,Z5078,Z1484,Z1484⟩,⟨Z2232,Z6850,Z2232,Z2232⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7306 u125 125),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z771,Z4370,Z771,Z771⟩,⟨(R u96 Z1644 96),Z5434,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),(R Z6967 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3430,(R (R Z7423 u85 85) u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3663,(R (R Z7575 u85 85) u122 122),(R u1 Z207 1)⟩,⟨Z1163,Z4710,Z1163,Z1163⟩,⟨Z1924,(R (R Z6449 u85 85) u89 89),Z1924,Z1924⟩,⟨(R (R Z2757 u50 50) u53 53),Z7101,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z3874,(R (R Z7679 u85 85) u122 122),Z472⟩,⟨Z1377,Z4924,Z1377,Z1377⟩,⟨(R u112 Z2065 112),(R Z6782 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2956 57),(R Z7210 u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4178,(R Z7794 u122 122),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5138,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R Z6875 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3261 u125 125),(R Z7331 u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z895,Z4434,Z895,Z895⟩,⟨(R Z1759 u97 97),Z5469,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2429 112),(R (R Z6988 u70 70) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3458,(R (R Z7441 u89 89) u122 122),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3465,Z7459,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z908 u17 17) u50 50),Z4454,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R Z6997 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R Z7583 u89 89),(R u65 Z233 65)⟩,⟨Z1184,Z4730,Z1184,Z1184⟩,⟨Z1942,(R (R Z6522 u89 89) u122 122),Z1942,Z1942⟩,⟨Z2774,(R (R Z7107 u85 85) u89 89),Z2774,Z2774⟩⟩,⟨⟨Z497,Z3879,(R (R Z7685 u85 85) u122 122),Z497⟩,⟨Z1395,Z4930,Z1395,Z1395⟩,⟨(R u112 Z2074 112),(R (R Z6794 u82 82) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z7221,Z2999,Z2999⟩⟩,⟨⟨Z652,Z4198,(R Z7805 u122 122),Z652⟩,⟨(R u96 Z1548 96),Z5163,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),(R (R Z6882 u122 122) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7338 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R Z7499 u82 82),(R u65 Z63 65)⟩,⟨Z993,Z4518,Z993,Z993⟩,⟨Z1820,(R Z6041 u70 70),Z1820,Z1820⟩,⟨(R u48 Z2469 48),(R (R Z7028 u70 70) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z314,Z3739,Z7608,Z314⟩,⟨(R u32 Z1218 32),Z4758,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1976 u70 70),(R (R Z6720 u70 70) u89 89),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7125 u89 89) u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z533 u9 9),Z4006,(R Z7706 u89 89),(R Z533 u9 9)⟩,⟨(R u32 Z1424 32),Z4965,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2164 105),Z6814,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3077,(R (R Z7245 u89 89) u122 122),Z3077,Z3077⟩⟩,⟨⟨Z695,Z4262,Z695,Z695⟩,⟨(R u32 Z1579 32),Z5214,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2320 u41 41),(R (R Z6914 u70 70) u122 122),(R Z2320 u41 41),(R Z2320 u41 41)⟩,⟨Z3335,(R Z7361 u125 125),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z158,Z3595,(R (R Z7520 u82 82) u89 89),Z158⟩,⟨(R Z1038 u82 82),Z4586,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1853,(R Z6221 u122 122),Z1853,Z1853⟩,⟨Z2628,Z7058,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u67 67),Z3811,(R (R Z7635 u85 85) u89 89),(R Z347 u67 67)⟩,⟨(R u57 Z1267 57),Z4779,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2016,Z6744,Z2016,Z2016⟩,⟨Z2861,(R Z7160 u122 122),Z2861,Z2861⟩⟩,⟨⟨Z568,Z4070,(R (R Z7730 u89 89) u122 122),Z568⟩,⟨(R u96 Z1458 96),Z5057,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2218 105),(R Z6831 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R u57 Z3117 57),Z7288,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z747,Z4326,Z747,Z747⟩,⟨(R u32 Z1629 32),Z5258,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),(R (R Z6951 u70 70) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,(R Z7397 u125 125),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3644,(R Z7555 u82 82),(R Z188 u67 67)⟩,⟨Z1114,Z4662,Z1114,Z1114⟩,⟨Z1875,Z6329,Z1875,Z1875⟩,⟨(R Z2678 u115 115),(R (R Z7083 u82 82) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z385,Z3854,(R Z7662 u85 85),Z385⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z4910,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2038 48),Z6769,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,(R Z7188 u82 82),Z2892,Z2892⟩⟩,⟨⟨Z614,Z4134,(R (R Z7767 u122 122) u125 125),Z614⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5092,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2242,(R Z6855 u125 125),Z2242,Z2242⟩,⟨Z3225,(R Z7318 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z777,Z4390,Z777,Z777⟩,⟨(R u96 Z1658 96),Z5439,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R (R Z6973 u70 70) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,(R Z7429 u85 85),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3495,Z7477,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R Z957 u17 17),Z4470,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1783,Z5606,Z1783,Z1783⟩,⟨Z2453,(R Z7004 u70 70),Z2453,Z2453⟩⟩,⟨⟨Z261,Z3684,(R (R Z7587 u89 89) u125 125),Z261⟩,⟨(R Z1195 u85 85),Z4736,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1948,(R (R Z6532 u89 89) u125 125),Z1948,Z1948⟩,⟨Z2781,(R Z7112 u85 85),Z2781,Z2781⟩⟩,⟨⟨Z503,Z3883,(R Z7691 u89 89),Z503⟩,⟨Z1406,Z4934,Z1406,Z1406⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6798 u82 82),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3018,(R (R Z7227 u85 85) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z659,Z4214,(R (R Z7816 u122 122) u125 125),Z659⟩,⟨(R u96 Z1558 96),Z5195,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),(R Z6896 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7342 u85 85) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3525,(R (R Z7504 u82 82) u85 85),(R u1 Z90 1)⟩,⟨Z1008,Z4534,Z1008,Z1008⟩,⟨Z1827,(R Z6063 u70 70),Z1827,Z1827⟩,⟨(R u112 Z2474 112),(R Z7032 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z321,Z3756,Z7621,Z321⟩,⟨(R u96 Z1232 96),Z4763,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1993,(R Z6726 u70 70),Z1993,Z1993⟩,⟨Z2816,Z7132,Z2816,Z2816⟩⟩,⟨⟨Z537,Z4022,(R Z7710 u89 89),Z537⟩,⟨(R u32 Z1431 32),Z4972,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2171 105),(R (R Z6818 u85 85) u89 89),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3088,(R Z7254 u122 122),Z3088,Z3088⟩⟩,⟨⟨Z707,Z4278,Z707,Z707⟩,⟨(R u96 Z1599 96),Z5218,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2332 105),(R Z6924 u70 70),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3351,(R Z7369 u125 125),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z163,Z3615,(R Z7526 u82 82),Z163⟩,⟨Z1044,Z4602,Z1044,Z1044⟩,⟨Z1858,Z6253,Z1858,Z1858⟩,⟨Z2648,Z7064,Z2648,Z2648⟩⟩,⟨⟨(R Z352 u67 67),Z3820,(R (R (R Z7640 u85 85) u89 89) u122 122),(R Z352 u67 67)⟩,⟨Z1312,Z4802,Z1312,Z1312⟩,⟨Z2020,Z6751,Z2020,Z2020⟩,⟨Z2866,(R Z7167 u122 122),Z2866,Z2866⟩⟩,⟨⟨Z588,Z4086,Z7742,Z588⟩,⟨Z1472,Z5063,Z1472,Z1472⟩,⟨Z2225,(R (R Z6836 u89 89) u122 122),Z2225,Z2225⟩,⟨Z3163,Z7294,Z3163,Z3163⟩⟩,⟨⟨Z762,Z4342,Z762,Z762⟩,⟨(R u32 Z1636 32),Z5323,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z6956 u70 70) u82 82) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,(R (R Z7408 u82 82) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z194,Z3651,(R (R Z7560 u82 82) u125 125),Z194⟩,⟨(R (R Z1145 u70 70) u85 85),Z4678,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1899,(R Z6365 u82 82),Z1899,Z1899⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7089 u82 82),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨(R Z400 u70 70),Z3861,(R (R Z7666 u85 85) u125 125),(R Z400 u70 70)⟩,⟨Z1362,Z4915,Z1362,Z1362⟩,⟨(R u48 Z2045 48),Z6774,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7201 u125 125),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z621,Z4150,(R Z7775 u125 125),Z621⟩,⟨(R u32 Z1520 32),Z5105,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),(R Z6860 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3236,Z7323,Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4406,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1727,Z5454,Z1727,Z1727⟩,⟨(R u48 Z2407 48),(R (R (R Z6979 u70 70) u85 85) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,(R (R Z7433 u85 85) u125 125),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3501,(R Z7483 u122 122),(R u1 Z38 1)⟩,⟨Z967,Z4486,Z967,Z967⟩,⟨(R (R Z1791 u33 33) u51 51),Z5963,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R Z7010 u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z268,Z3712,(R Z7594 u122 122),Z268⟩,⟨(R Z1200 u85 85),Z4746,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1955,Z6585,Z1955,Z1955⟩,⟨Z2785,(R Z7116 u85 85),Z2785,Z2785⟩⟩,⟨⟨(R Z508 u73 73),Z3974,(R Z7695 u89 89),(R Z508 u73 73)⟩,⟨(R Z1410 u89 89),Z4953,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z6804 u82 82),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3044,(R Z7236 u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z667 u73 73),Z4230,Z7838,(R Z667 u73 73)⟩,⟨Z1570,Z5202,Z1570,Z1570⟩,⟨Z2304,(R Z6902 u70 70),Z2304,Z2304⟩,⟨Z3322,(R Z7349 u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,(R (R Z7510 u82 82) u85 85),(R u1 Z100 1)⟩,⟨Z1014,Z4550,Z1014,Z1014⟩,⟨Z1842,Z6111,Z1842,Z1842⟩,⟨(R u112 Z2487 112),(R Z7042 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z329,Z3760,(R Z7627 u122 122),Z329⟩,⟨(R u96 Z1241 96),Z4768,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2002,Z6735,Z2002,Z2002⟩,⟨Z2833,Z7139,Z2833,Z2833⟩⟩,⟨⟨Z548,Z4038,(R Z7721 u89 89),Z548⟩,⟨(R u96 Z1444 96),Z4985,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,(R Z6823 u85 85),Z2189,Z2189⟩,⟨Z3103,Z7263,Z3103,Z3103⟩⟩,⟨⟨Z720,Z4294,Z720,Z720⟩,⟨(R u96 Z1603 96),Z5226,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,(R (R Z6934 u70 70) u85 85),Z2348,Z2348⟩,⟨Z3375,(R Z7376 u125 125),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z179,Z3619,(R Z7534 u82 82),Z179⟩,⟨(R (R Z1067 u17 17) u53 53),Z4618,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1864,(R Z6293 u82 82),Z1864,Z1864⟩,⟨Z2667,(R Z7070 u85 85),Z2667,Z2667⟩⟩,⟨⟨Z357,Z3825,(R Z7647 u85 85),Z357⟩,⟨Z1316,Z4808,Z1316,Z1316⟩,⟨Z2024,Z6758,Z2024,Z2024⟩,⟨Z2872,(R (R Z7171 u122 122) u125 125),Z2872,Z2872⟩⟩,⟨⟨Z594,Z4102,Z7755,Z594⟩,⟨Z1480,Z5070,Z1480,Z1480⟩,⟨(R u105 Z2229 105),Z6843,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3204,Z7298,Z3204,Z3204⟩⟩,⟨⟨Z766,Z4358,Z766,Z766⟩,⟨(R u32 Z1640 32),Z5431,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),(R Z6963 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,(R Z7420 u122 122),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3658,(R (R Z7567 u85 85) u89 89),(R u1 Z201 1)⟩,⟨Z1159,Z4698,Z1159,Z1159⟩,⟨(R Z1920 u97 97),(R (R Z6397 u82 82) u125 125),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2750,Z7097,Z2750,Z2750⟩⟩,⟨⟨(R Z405 u70 70),Z3866,(R Z7676 u85 85),(R Z405 u70 70)⟩,⟨Z1374,Z4921,Z1374,Z1374⟩,⟨(R u112 Z2058 112),(R Z6778 u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2950 57),(R Z7206 u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z634,Z4166,Z7785,Z634⟩,⟨(R u32 Z1530 32),Z5114,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z6872,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3258 u125 125),Z7328,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4422,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z5464,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R (R Z6983 u70 70) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R Z7438 u89 89),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3509,(R Z7488 u125 125),(R u1 Z42 1)⟩,⟨Z989,Z4502,Z989,Z989⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6033 u70 70),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2464 48),(R Z7022 u70 70),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z306,Z3721,Z7601,Z306⟩,⟨(R u32 Z1210 32),Z4752,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1967,(R Z6713 u70 70),Z1967,Z1967⟩,⟨Z2796,(R Z7120 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z518,Z3990,(R Z7701 u89 89),Z518⟩,⟨(R u32 Z1414 32),Z4959,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2156,Z6809,Z2156,Z2156⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7240 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z676,Z4246,(R (R Z7847 u122 122) u125 125),Z676⟩,⟨(R u32 Z1575 32),Z5209,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2316 u41 41),(R Z6907 u70 70),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3326,Z7353,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3583,(R (R Z7516 u82 82) u89 89),(R u1 Z104 1)⟩,⟨Z1034,Z4566,Z1034,Z1034⟩,⟨Z1847,Z6129,Z1847,Z1847⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R Z7054 u82 82),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z336,Z3764,(R (R Z7631 u122 122) u125 125),Z336⟩,⟨(R u96 Z1247 96),Z4773,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2009,Z6739,Z2009,Z2009⟩,⟨(R Z2838 u115 115),Z7147,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4054,(R (R Z7726 u89 89) u125 125),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5004,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2211 u41 41),(R Z6827 u85 85),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3109,(R Z7271 u125 125),Z3109,Z3109⟩⟩,⟨⟨Z735,Z4310,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5237,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R (R Z6945 u70 70) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3384,Z7393,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z184,Z3635,(R (R Z7543 u82 82) u122 122),Z184⟩,⟨Z1100,Z4642,Z1100,Z1100⟩,⟨Z1868,Z6313,Z1868,Z1868⟩,⟨Z2674,Z7078,Z2674,Z2674⟩⟩,⟨⟨Z375,Z3829,(R (R Z7651 u85 85) u125 125),Z375⟩,⟨Z1330,Z4905,Z1330,Z1330⟩,⟨Z2029,(R Z6765 u82 82),Z2029,Z2029⟩,⟨Z2885,(R Z7177 u89 89),Z2885,Z2885⟩⟩,⟨⟨Z605,Z4118,(R Z7760 u122 122),Z605⟩,⟨Z1485,Z5080,Z1485,Z1485⟩,⟨Z2233,Z6851,Z2233,Z2233⟩,⟨(R Z3208 u125 125),(R Z7307 u82 82),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z772,Z4374,Z772,Z772⟩,⟨(R u96 Z1645 96),Z5435,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),(R (R Z6968 u70 70) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R Z7424 u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3665,(R Z7578 u89 89),(R u1 Z211 1)⟩,⟨Z1164,Z4714,Z1164,Z1164⟩,⟨Z1930,(R (R Z6481 u85 85) u122 122),Z1930,Z1930⟩,⟨(R (R Z2759 u50 50) u53 53),Z7103,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z3875,(R (R Z7681 u85 85) u125 125),Z475⟩,⟨Z1378,Z4926,Z1378,Z1378⟩,⟨(R u112 Z2067 112),Z6784,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,(R (R Z7212 u82 82) u122 122),Z2958,Z2958⟩⟩,⟨⟨(R Z644 u9 9),Z4182,(R (R Z7795 u122 122) u125 125),(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),Z5140,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R Z6877 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3262,(R (R Z7332 u85 85) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z897,Z4438,Z897,Z897⟩,⟨(R Z1760 u97 97),Z5470,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2430 112),(R (R (R Z6989 u70 70) u89 89) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R Z7442 u89 89),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7460 u125 125),(R u65 Z20 65)⟩,⟨Z936,Z4458,Z936,Z936⟩,⟨Z1770,Z5506,Z1770,Z1770⟩,⟨(R u112 Z2435 112),(R (R Z6998 u70 70) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3679,(R Z7584 u89 89),(R u65 Z238 65)⟩,⟨Z1191,Z4733,Z1191,Z1191⟩,⟨Z1943,(R (R Z6524 u89 89) u122 122),Z1943,Z1943⟩,⟨Z2775,(R Z7108 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z498,Z3880,(R (R (R Z7686 u85 85) u122 122) u125 125),Z498⟩,⟨Z1396,Z4931,Z1396,Z1396⟩,⟨(R u112 Z2076 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z7224 u122 122),Z3005,Z3005⟩⟩,⟨⟨Z653,Z4202,(R Z7809 u122 122),Z653⟩,⟨(R u96 Z1549 96),Z5176,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),(R (R Z6887 u70 70) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7339 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R (R Z7500 u82 82) u125 125),(R u65 Z65 65)⟩,⟨Z996,Z4522,Z996,Z996⟩,⟨Z1821,(R (R Z6045 u70 70) u82 82),Z1821,Z1821⟩,⟨(R u48 Z2471 48),(R Z7029 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z315,Z3741,Z7618,Z315⟩,⟨(R u32 Z1219 32),Z4759,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,(R Z6721 u70 70),Z1977,Z1977⟩,⟨(R Z2812 u51 51),(R Z7126 u89 89),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R Z534 u9 9),Z4010,(R Z7707 u89 89),(R Z534 u9 9)⟩,⟨(R u32 Z1425 32),Z4968,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2166 105),(R Z6815 u122 122),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3078,(R Z7246 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z697,Z4266,Z697,Z697⟩,⟨(R u32 Z1580 32),Z5215,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2326 105),(R (R Z6916 u70 70) u125 125),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3337,Z7364,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z159,Z3596,(R (R (R Z7521 u82 82) u89 89) u125 125),Z159⟩,⟨(R Z1039 u82 82),Z4590,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1854,(R Z6223 u122 122),Z1854,Z1854⟩,⟨Z2645,Z7059,Z2645,Z2645⟩⟩,⟨⟨(R Z348 u67 67),Z3813,(R (R Z7637 u85 85) u89 89),(R Z348 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4780,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2017,(R Z6745 u122 122),Z2017,Z2017⟩,⟨Z2862,Z7163,Z2862,Z2862⟩⟩,⟨⟨Z581,Z4074,(R (R (R Z7731 u89 89) u122 122) u125 125),Z581⟩,⟨Z1463,Z5058,Z1463,Z1463⟩,⟨(R u105 Z2219 105),(R Z6833 u89 89),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u57 Z3118 57),(R Z7290 u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z748,Z4330,Z748,Z748⟩,⟨(R u32 Z1630 32),Z5259,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),(R (R Z6953 u70 70) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,(R (R Z7399 u82 82) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3645,(R (R Z7556 u82 82) u125 125),(R Z189 u67 67)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4666,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6349 u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2708 113),(R (R Z7084 u82 82) u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z3858,(R Z7663 u85 85),Z386⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z4911,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2039 48),Z6770,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7190 u85 85),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z616,Z4138,(R Z7768 u125 125),Z616⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5094,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2243 48),Z6857,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3228,(R (R Z7319 u82 82) u125 125),Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4394,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u48 Z2404 48),(R (R Z6974 u70 70) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,(R Z7430 u85 85),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,(R Z7478 u125 125),Z35⟩,⟨(R (R Z959 u17 17) u51 51),Z4474,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1787 u33 33),Z5757,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2456 48),(R (R Z7006 u70 70) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z262,Z3688,Z7589,Z262⟩,⟨(R Z1196 u85 85),Z4737,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1950,Z6569,Z1950,Z1950⟩,⟨Z2782,(R Z7113 u85 85),Z2782,Z2782⟩⟩,⟨⟨Z504,Z3884,(R Z7692 u89 89),Z504⟩,⟨(R Z1407 u89 89),Z4935,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z6800 u82 82),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z3031,(R Z7230 u85 85),Z3031,Z3031⟩⟩,⟨⟨Z660,Z4218,Z7833,Z660⟩,⟨(R u96 Z1559 96),Z5197,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,(R Z6897 u70 70),Z2292,Z2292⟩,⟨Z3317,(R Z7344 u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R (R Z7506 u82 82) u85 85),(R u1 Z91 1)⟩,⟨Z1010,Z4538,Z1010,Z1010⟩,⟨Z1828,(R Z6065 u70 70),Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R (R Z7034 u70 70) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z323,Z3757,(R Z7622 u125 125),Z323⟩,⟨(R u96 Z1235 96),Z4764,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1994,(R (R Z6728 u70 70) u122 122),Z1994,Z1994⟩,⟨Z2821,Z7133,Z2821,Z2821⟩⟩,⟨⟨(R Z538 u9 9),Z4026,(R (R Z7711 u89 89) u125 125),(R Z538 u9 9)⟩,⟨(R u32 Z1432 32),Z4979,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2177,(R Z6819 u85 85),Z2177,Z2177⟩,⟨Z3098,Z7255,Z3098,Z3098⟩⟩,⟨⟨Z716,Z4282,Z716,Z716⟩,⟨(R u96 Z1600 96),Z5220,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2334 105),(R Z6927 u70 70),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3357,Z7372,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z164,Z3616,(R (R Z7528 u82 82) u122 122),Z164⟩,⟨Z1050,Z4606,Z1050,Z1050⟩,⟨Z1859,Z6255,Z1859,Z1859⟩,⟨(R (R Z2651 u50 50) u51 51),Z7066,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3821,(R (R Z7641 u85 85) u89 89),Z353⟩,⟨Z1313,Z4803,Z1313,Z1313⟩,⟨Z2021,(R Z6753 u89 89),Z2021,Z2021⟩,⟨Z2867,Z7168,Z2867,Z2867⟩⟩,⟨⟨Z590,Z4090,(R Z7745 u122 122),Z590⟩,⟨Z1473,Z5065,Z1473,Z1473⟩,⟨(R u105 Z2226 105),(R Z6837 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3181,(R Z7295 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z763,Z4346,Z763,Z763⟩,⟨(R u32 Z1637 32),Z5376,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2377 112),(R (R Z6957 u70 70) u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3399,(R (R Z7410 u82 82) u125 125),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3653,(R Z7562 u82 82),(R u1 Z195 1)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4682,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z1907,(R Z6369 u82 82),Z1907,Z1907⟩,⟨Z2734,(R Z7090 u82 82),Z2734,Z2734⟩⟩,⟨⟨(R Z401 u70 70),Z3862,(R Z7673 u85 85),(R Z401 u70 70)⟩,⟨Z1369,Z4916,Z1369,Z1369⟩,⟨(R u48 Z2047 48),Z6775,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7202 u82 82),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z622,Z4154,Z7782,Z622⟩,⟨(R u32 Z1521 32),Z5107,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),Z6869,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3254,Z7324,Z3254,Z3254⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4410,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5455,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6980 u70 70) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3447,(R Z7434 u89 89),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3503,Z7484,(R u1 Z39 1)⟩,⟨(R (R Z985 u67 67) u115 115),Z4490,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z5973 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2461 48),(R Z7011 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z270,Z3715,Z7597,Z270⟩,⟨Z1201,Z4749,Z1201,Z1201⟩,⟨Z1956,(R Z6617 u122 122),Z1956,Z1956⟩,⟨Z2786,(R (R Z7117 u85 85) u125 125),Z2786,Z2786⟩⟩,⟨⟨(R Z509 u73 73),Z3978,(R (R Z7696 u89 89) u125 125),(R Z509 u73 73)⟩,⟨Z1411,Z4956,Z1411,Z1411⟩,⟨Z2136,(R (R Z6805 u82 82) u125 125),Z2136,Z2136⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7237 u85 85) u125 125),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z4234,(R (R Z7841 u122 122) u125 125),(R Z669 u73 73)⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨Z2309,(R (R Z6903 u70 70) u82 82),Z2309,Z2309⟩,⟨Z3323,(R (R Z7350 u89 89) u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R (R (R Z7511 u82 82) u85 85) u125 125),(R u1 Z101 1)⟩,⟨Z1015,Z4554,Z1015,Z1015⟩,⟨Z1843,(R Z6113 u82 82),Z1843,Z1843⟩,⟨(R u113 Z2507 113),Z7049,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z330,Z3761,Z7628,Z330⟩,⟨(R u96 Z1242 96),Z4769,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,(R Z6736 u85 85),Z2004,Z2004⟩,⟨(R Z2834 u115 115),Z7141,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z557,Z4042,(R (R Z7722 u89 89) u125 125),Z557⟩,⟨(R u96 Z1445 96),Z4996,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2199,(R Z6824 u85 85),Z2199,Z2199⟩,⟨(R Z3104 u122 122),(R Z7264 u125 125),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z721 u70 70),Z4298,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1604 96),Z5228,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R (R Z6935 u70 70) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3376,(R Z7385 u122 122),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z180,Z3620,(R (R Z7536 u82 82) u122 122),Z180⟩,⟨(R (R Z1068 u17 17) u53 53),Z4626,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1865,(R Z6307 u89 89),Z1865,Z1865⟩,⟨Z2671,(R Z7071 u89 89),Z2671,Z2671⟩⟩,⟨⟨Z365,Z3826,(R Z7648 u85 85),Z365⟩,⟨Z1317,Z4809,Z1317,Z1317⟩,⟨Z2025,(R Z6761 u122 122),Z2025,Z2025⟩,⟨Z2876,(R Z7172 u125 125),Z2876,Z2876⟩⟩,⟨⟨Z595,Z4106,(R Z7756 u122 122),Z595⟩,⟨Z1481,Z5072,Z1481,Z1481⟩,⟨(R u105 Z2230 105),Z6844,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R (R Z3205 u122 122) u125 125),Z7299,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z767,Z4362,Z767,Z767⟩,⟨(R u32 Z1642 32),Z5432,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),(R Z6965 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3425,Z7421,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3660,(R Z7568 u85 85),(R u1 Z205 1)⟩,⟨Z1160,Z4702,Z1160,Z1160⟩,⟨(R Z1922 u97 97),Z6409,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2754,Z7098,Z2754,Z2754⟩⟩,⟨⟨Z459,Z3868,(R (R Z7677 u85 85) u125 125),Z459⟩,⟨Z1375,Z4922,Z1375,Z1375⟩,⟨(R u112 Z2061 112),Z6780,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2952 57),(R Z7207 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4170,(R Z7788 u122 122),(R Z639 u9 9)⟩,⟨(R u32 Z1531 32),Z5116,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),(R Z6873 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3259 u125 125),(R Z7329 u122 122),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5467,Z1755,Z1755⟩,⟨Z2427,(R (R Z6984 u70 70) u89 89),Z2427,Z2427⟩,⟨Z3455,(R Z7439 u89 89),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3510,(R (R Z7490 u82 82) u89 89),(R u1 Z43 1)⟩,⟨Z990,Z4506,Z990,Z990⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6035 u70 70),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2465 48),(R (R Z7024 u70 70) u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z308,Z3724,Z7603,Z308⟩,⟨(R u32 Z1212 32),Z4753,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1971,(R Z6714 u70 70),Z1971,Z1971⟩,⟨Z2797,(R Z7122 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z519,Z3994,(R (R Z7702 u89 89) u122 122),Z519⟩,⟨(R u32 Z1418 32),Z4960,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2158 u41 41),Z6810,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3052,(R Z7242 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z692,Z4250,(R (R Z7850 u122 122) u125 125),Z692⟩,⟨(R u32 Z1576 32),Z5211,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2317 u41 41),(R Z6909 u70 70),(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3327,Z7354,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z113,Z3589,(R (R Z7517 u82 82) u89 89),Z113⟩,⟨Z1035,Z4574,Z1035,Z1035⟩,⟨Z1848,Z6133,Z1848,Z1848⟩,⟨(R u113 Z2549 113),Z7055,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z340,Z3793,(R Z7632 u125 125),Z340⟩,⟨Z1255,Z4774,Z1255,Z1255⟩,⟨Z2010,Z6740,Z2010,Z2010⟩,⟨(R Z2839 u115 115),Z7148,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4058,(R (R Z7727 u89 89) u122 122),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5005,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2212 u41 41),(R (R Z6828 u85 85) u125 125),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R u57 Z3111 57),(R Z7280 u122 122),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z739,Z4314,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5239,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3385,(R Z7394 u125 125),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z185,Z3639,(R Z7552 u82 82),Z185⟩,⟨Z1101,Z4646,Z1101,Z1101⟩,⟨Z1869,Z6315,Z1869,Z1869⟩,⟨(R Z2675 u115 115),Z7080,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z377,Z3830,(R Z7655 u85 85),Z377⟩,⟨Z1333,Z4906,Z1333,Z1333⟩,⟨Z2030,Z6766,Z2030,Z2030⟩,⟨Z2888,(R Z7185 u122 122),Z2888,Z2888⟩⟩,⟨⟨Z606,Z4122,(R Z7762 u125 125),Z606⟩,⟨Z1486,Z5082,Z1486,Z1486⟩,⟨Z2234,Z6852,Z2234,Z2234⟩,⟨Z3211,(R (R Z7309 u82 82) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z773,Z4378,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5436,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2399,(R Z6969 u70 70),Z2399,Z2399⟩,⟨Z3433,(R Z7425 u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3668,(R Z7579 u89 89),(R u1 Z212 1)⟩,⟨Z1167,Z4718,Z1167,Z1167⟩,⟨Z1931,(R (R Z6491 u85 85) u125 125),Z1931,Z1931⟩,⟨Z2762,(R Z7104 u122 122),Z2762,Z2762⟩⟩,⟨⟨Z478,Z3876,(R (R Z7682 u85 85) u122 122),Z478⟩,⟨Z1380,Z4927,Z1380,Z1380⟩,⟨(R u112 Z2070 112),Z6787,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R Z7213 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z646,Z4186,(R Z7796 u125 125),Z646⟩,⟨(R u32 Z1535 32),Z5142,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),(R Z6878 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7333 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z900,Z4442,Z900,Z900⟩,⟨(R Z1761 u97 97),Z5483,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2431 112),(R (R Z6990 u70 70) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,(R (R Z7443 u89 89) u125 125),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z7467 u125 125),(R u65 Z22 65)⟩,⟨Z941,Z4462,Z941,Z941⟩,⟨Z1772,Z5592,Z1772,Z1772⟩,⟨(R u112 Z2436 112),(R Z6999 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3680,(R (R Z7585 u89 89) u122 122),(R (R Z244 u70 70) u85 85)⟩,⟨Z1193,Z4734,Z1193,Z1193⟩,⟨Z1945,(R (R Z6529 u89 89) u125 125),Z1945,Z1945⟩,⟨Z2776,(R Z7109 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z500,Z3881,(R Z7688 u89 89),Z500⟩,⟨Z1404,Z4932,Z1404,Z1404⟩,⟨Z2079,(R Z6796 u82 82),Z2079,Z2079⟩,⟨Z3006,Z7225,Z3006,Z3006⟩⟩,⟨⟨Z654,Z4206,(R Z7812 u122 122),Z654⟩,⟨(R u96 Z1556 96),Z5193,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),(R Z6888 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7340 u85 85) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R (R (R Z7501 u82 82) u85 85) u89 89),(R u65 Z70 65)⟩,⟨Z999,Z4526,Z999,Z999⟩,⟨Z1822,(R (R Z6059 u70 70) u89 89),Z1822,Z1822⟩,⟨(R u112 Z2472 112),(R (R Z7030 u70 70) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z316,Z3750,Z7619,Z316⟩,⟨(R u32 Z1221 32),Z4760,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,(R Z6722 u70 70),Z1989,Z1989⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7127 u89 89) u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z535 u9 9),Z4014,(R Z7708 u89 89),(R Z535 u9 9)⟩,⟨(R u32 Z1426 32),Z4969,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2167 105),Z6816,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3086,(R (R Z7247 u89 89) u125 125),Z3086,Z3086⟩⟩,⟨⟨Z703,Z4270,Z703,Z703⟩,⟨(R u32 Z1581 32),Z5216,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2328 105),(R (R Z6921 u70 70) u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3339,Z7365,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z160,Z3613,(R Z7523 u82 82),Z160⟩,⟨Z1040,Z4594,Z1040,Z1040⟩,⟨Z1856,(R Z6237 u82 82),Z1856,Z1856⟩,⟨Z2646,Z7060,Z2646,Z2646⟩⟩,⟨⟨(R Z349 u67 67),Z3816,(R (R Z7638 u85 85) u89 89),(R Z349 u67 67)⟩,⟨Z1307,Z4782,Z1307,Z1307⟩,⟨Z2018,(R Z6747 u125 125),Z2018,Z2018⟩,⟨Z2864,(R Z7164 u122 122),Z2864,Z2864⟩⟩,⟨⟨Z586,Z4078,(R (R Z7732 u89 89) u125 125),Z586⟩,⟨Z1466,Z5059,Z1466,Z1466⟩,⟨Z2223,(R Z6834 u89 89),Z2223,Z2223⟩,⟨Z3121,(R (R Z7291 u122 122) u125 125),Z3121,Z3121⟩⟩,⟨⟨Z749,Z4334,Z749,Z749⟩,⟨(R u32 Z1633 32),Z5261,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),(R (R Z6954 u70 70) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R (R Z7400 u82 82) u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3647,(R Z7557 u82 82),(R Z190 u67 67)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4670,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6357 u82 82) u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z7086 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z389,Z3859,(R (R Z7664 u85 85) u122 122),Z389⟩,⟨(R (R Z1359 u82 82) u122 122),Z4912,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u48 Z2041 48),Z6771,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7191 u89 89),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z617,Z4142,Z7770,Z617⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5096,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2247 48),Z6858,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3234,(R Z7321 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4398,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u48 Z2405 48),(R (R Z6977 u70 70) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3441,(R (R Z7431 u85 85) u122 122),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3498,(R Z7480 u122 122),(R u1 Z36 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4478,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5759,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z7007 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z263,Z3708,Z7591,Z263⟩,⟨(R Z1197 u85 85),Z4738,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1951,Z6577,Z1951,Z1951⟩,⟨Z2783,(R Z7114 u85 85),Z2783,Z2783⟩⟩,⟨⟨(R Z506 u73 73),Z3885,(R Z7693 u89 89),(R Z506 u73 73)⟩,⟨(R Z1408 u89 89),Z4936,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z6802 u82 82),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3032,(R Z7232 u85 85),Z3032,Z3032⟩⟩,⟨⟨(R Z665 u73 73),Z4222,(R Z7834 u122 122),(R Z665 u73 73)⟩,⟨(R u96 Z1560 96),Z5198,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R Z6899 u70 70),Z2295,Z2295⟩,⟨Z3319,(R Z7345 u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R (R Z7508 u82 82) u85 85),(R u1 Z92 1)⟩,⟨Z1011,Z4542,Z1011,Z1011⟩,⟨Z1834,(R Z6077 u70 70),Z1834,Z1834⟩,⟨(R u112 Z2478 112),(R (R (R Z7035 u70 70) u122 122) u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z326,Z3758,Z7623,Z326⟩,⟨(R u96 Z1236 96),Z4765,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,Z6732,Z1996,Z1996⟩,⟨Z2822,Z7135,Z2822,Z2822⟩⟩,⟨⟨Z544,Z4030,(R Z7719 u89 89),Z544⟩,⟨Z1437,Z4980,Z1437,Z1437⟩,⟨Z2180,(R Z6820 u85 85),Z2180,Z2180⟩,⟨(R Z3099 u122 122),(R Z7256 u125 125),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z718 u70 70),Z4286,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1601 96),Z5222,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2339 105),(R Z6930 u70 70),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3372,(R Z7374 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z165,Z3617,(R (R Z7530 u82 82) u125 125),Z165⟩,⟨(R Z1063 u17 17),Z4610,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1860,Z6261,Z1860,Z1860⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7067 u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z354,Z3823,(R (R (R Z7642 u85 85) u89 89) u125 125),Z354⟩,⟨Z1314,Z4804,Z1314,Z1314⟩,⟨Z2022,Z6754,Z2022,Z2022⟩,⟨Z2869,(R Z7169 u125 125),Z2869,Z2869⟩⟩,⟨⟨Z591,Z4094,(R Z7747 u125 125),Z591⟩,⟨Z1475,Z5067,Z1475,Z1475⟩,⟨(R u105 Z2227 105),(R (R Z6838 u89 89) u125 125),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3182,(R Z7296 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z764,Z4350,Z764,Z764⟩,⟨(R u32 Z1638 32),Z5418,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z6958 u70 70) u82 82) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3412,(R Z7412 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3654,(R (R (R Z7565 u82 82) u122 122) u125 125),(R u1 Z199 1)⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨(R Z1918 u97 97),(R Z6381 u82 82),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2748,(R Z7091 u82 82),Z2748,Z2748⟩⟩,⟨⟨(R Z403 u70 70),Z3863,(R Z7674 u85 85),(R Z403 u70 70)⟩,⟨Z1371,Z4917,Z1371,Z1371⟩,⟨(R u48 Z2048 48),(R Z6776 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7203 u82 82) u85 85),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z628,Z4158,Z7783,Z628⟩,⟨(R u32 Z1522 32),Z5109,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z6870,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3255,Z7326,Z3255,Z3255⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5459,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R (R Z6981 u70 70) u85 85) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,(R Z7435 u89 89),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3505,(R Z7485 u125 125),(R u1 Z40 1)⟩,⟨(R (R Z986 u67 67) u115 115),Z4494,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5987 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2462 48),(R (R Z7013 u70 70) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z272,Z3716,Z7599,Z272⟩,⟨(R u32 Z1206 32),Z4750,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1958,(R (R Z6706 u122 122) u125 125),Z1958,Z1958⟩,⟨Z2787,(R Z7118 u89 89),Z2787,Z2787⟩⟩,⟨⟨(R Z510 u73 73),Z3982,(R Z7697 u89 89),(R Z510 u73 73)⟩,⟨(R Z1412 u89 89),Z4957,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2151,(R Z6807 u89 89),Z2151,Z2151⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7238 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4238,(R Z7842 u125 125),(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z5206,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2310,(R Z6904 u70 70),Z2310,Z2310⟩,⟨Z3324,(R Z7351 u89 89),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R (R Z7513 u82 82) u89 89),(R u1 Z102 1)⟩,⟨Z1021,Z4558,Z1021,Z1021⟩,⟨Z1844,(R Z6125 u89 89),Z1844,Z1844⟩,⟨(R u113 Z2510 113),(R Z7050 u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z334,Z3762,(R Z7629 u125 125),Z334⟩,⟨(R u96 Z1244 96),Z4770,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2006,(R Z6737 u89 89),Z2006,Z2006⟩,⟨(R Z2835 u115 115),Z7143,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4046,(R (R Z7724 u89 89) u122 122),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5002,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,(R Z6825 u85 85),Z2209,Z2209⟩,⟨(R u57 Z3106 57),(R Z7269 u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z723 u70 70),Z4302,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1605 96),Z5235,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R Z6941 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3378,Z7386,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z181,Z3632,(R Z7537 u82 82),Z181⟩,⟨Z1095,Z4630,Z1095,Z1095⟩,⟨Z1866,Z6309,Z1866,Z1866⟩,⟨Z2672,Z7073,Z2672,Z2672⟩⟩,⟨⟨Z366,Z3827,(R (R Z7649 u85 85) u122 122),Z366⟩,⟨Z1325,Z4810,Z1325,Z1325⟩,⟨Z2026,(R Z6763 u125 125),Z2026,Z2026⟩,⟨Z2878,(R Z7174 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z599,Z4110,Z7757,Z599⟩,⟨Z1483,Z5074,Z1483,Z1483⟩,⟨(R u105 Z2231 105),(R Z6847 u125 125),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7305,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z768,Z4366,Z768,Z768⟩,⟨(R u96 Z1643 96),Z5433,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),(R Z6966 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,(R Z7422 u125 125),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3661,(R Z7570 u85 85),(R u1 Z206 1)⟩,⟨Z1161,Z4706,Z1161,Z1161⟩,⟨(R Z1923 u97 97),Z6413,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7099,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z3873,(R Z7678 u85 85),Z471⟩,⟨Z1376,Z4923,Z1376,Z1376⟩,⟨(R u112 Z2064 112),(R Z6781 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2953 57),(R Z7209 u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4174,Z7792,(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),Z5122,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6874,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3260 u125 125),Z7330,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z894,Z4430,Z894,Z894⟩,⟨Z1756,Z5468,Z1756,Z1756⟩,⟨(R u112 Z2428 112),(R (R Z6987 u70 70) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,(R Z7440 u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3512,(R Z7491 u82 82),(R u1 Z44 1)⟩,⟨Z991,Z4510,Z991,Z991⟩,⟨Z1818,(R Z6037 u70 70),Z1818,Z1818⟩,⟨(R u48 Z2466 48),(R Z7025 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z309,Z3733,(R Z7604 u125 125),Z309⟩,⟨(R u32 Z1215 32),Z4754,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1972 u70 70),(R (R Z6717 u70 70) u82 82),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2807,(R Z7123 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z522,Z3998,(R Z7703 u89 89),Z522⟩,⟨(R u32 Z1419 32),Z4961,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u41 41),Z6812,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3073,(R Z7243 u89 89),Z3073,Z3073⟩⟩,⟨⟨Z693,Z4254,(R Z7851 u125 125),Z693⟩,⟨(R u32 Z1577 32),Z5212,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2318 u41 41),(R Z6911 u70 70),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3328,Z7356,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3591,(R (R Z7518 u82 82) u89 89),Z141⟩,⟨(R Z1036 u82 82),Z4578,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1850,(R Z6177 u82 82),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z7056 u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z341,Z3799,(R (R Z7633 u85 85) u89 89),Z341⟩,⟨(R u57 Z1258 57),Z4775,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2013,Z6742,Z2013,Z2013⟩,⟨Z2840,Z7158,Z2840,Z2840⟩⟩,⟨⟨Z565,Z4062,(R Z7728 u89 89),Z565⟩,⟨(R u96 Z1456 96),Z5006,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2214,(R Z6829 u89 89),Z2214,Z2214⟩,⟨(R u57 Z3112 57),(R Z7282 u125 125),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z745,Z4318,Z745,Z745⟩,⟨Z1624,Z5241,Z1624,Z1624⟩,⟨(R u48 Z2360 48),(R (R Z6949 u70 70) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3386,(R Z7395 u122 122),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z186,Z3641,(R Z7553 u82 82),Z186⟩,⟨Z1102,Z4650,Z1102,Z1102⟩,⟨Z1871,Z6317,Z1871,Z1871⟩,⟨(R Z2676 u115 115),(R Z7081 u125 125),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z378,Z3831,(R Z7656 u85 85),Z378⟩,⟨(R (R Z1354 u82 82) u89 89),Z4907,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2032 48),(R Z6767 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2890,Z7186,Z2890,Z2890⟩⟩,⟨⟨Z612,Z4126,(R Z7763 u122 122),Z612⟩,⟨Z1489,Z5089,Z1489,Z1489⟩,⟨Z2235,(R Z6853 u122 122),Z2235,Z2235⟩,⟨Z3222,(R Z7312 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z774,Z4382,Z774,Z774⟩,⟨(R u96 Z1649 96),Z5437,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R (R (R Z6971 u70 70) u85 85) u89 89),Z2401,Z2401⟩,⟨Z3434,(R Z7426 u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3670,(R Z7580 u89 89),(R u1 Z213 1)⟩,⟨Z1173,Z4722,Z1173,Z1173⟩,⟨Z1933,(R Z6497 u89 89),Z1933,Z1933⟩,⟨Z2768,Z7105,Z2768,Z2768⟩⟩,⟨⟨(R Z481 u9 9),Z3877,(R Z7683 u85 85),(R Z481 u9 9)⟩,⟨Z1383,Z4928,Z1383,Z1383⟩,⟨(R u112 Z2071 112),(R Z6792 u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R (R Z7214 u82 82) u125 125),Z2962,Z2962⟩⟩,⟨⟨Z647,Z4190,Z7803,Z647⟩,⟨(R u96 Z1546 96),Z5144,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6879,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7334 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4446,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1762 u97 97),Z5491,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2432 112),(R (R (R Z6991 u70 70) u89 89) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,(R Z7452 u125 125),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42592 ok42592)
