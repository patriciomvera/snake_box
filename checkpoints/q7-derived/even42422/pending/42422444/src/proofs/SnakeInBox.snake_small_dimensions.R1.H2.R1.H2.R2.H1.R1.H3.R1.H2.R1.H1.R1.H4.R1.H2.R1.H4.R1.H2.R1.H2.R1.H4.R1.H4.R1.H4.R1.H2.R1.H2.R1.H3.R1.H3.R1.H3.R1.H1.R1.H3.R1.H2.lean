import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s16250 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 137450094542886) (lf 1597579) (lf 1597579)) (lf 16711622809) (lf 2105561) (lf 3359103)) (node (lf 82209907429036952849055752) (lf 117111747322053) (lf 8255365235) (lf 9371864818334892130348)) (node (lf 270365) (lf 1695823) (lf 139105067245757) (lf 1157552657113350158)) (node (lf 12684992677) (lf 14564368585) (lf 3408193) (lf 9002749775282748817420))) (node (node (node (lf 9597722763) (lf 134153975529546) (lf 9597722763) (lf 9597722763)) (lf 12685107373) (lf 66528037642313) (lf 900827139401121836)) (node (lf 14228553880) (lf 48933166964805) (lf 139104664330421) (lf 9298239979323086733370)) (node (lf 125906229502117) (lf 7583965257) (lf 1056895) (lf 17248583748)) (node (lf 3288719405) (lf 1126021967399051418) (lf 3539273) (lf 108861181181966))) (node (node (node (lf 86321394720907) (lf 9224281872839343685702) (lf 86321394720907) (lf 86321394720907)) (lf 17114325179) (lf 1117020815994978472) (lf 1144026468625399884)) (node (lf 1777817) (lf 128107132035209) (lf 2039929) (lf 9372026969911710318676)) (node (lf 57727112241161) (lf 942165) (lf 3211529) (lf 141302814310504)) (node (lf 1482805) (lf 14832738461) (lf 3539297) (lf 15570518120))) (node (node (lf 43432789811215) (lf 1548465) (lf 17047617742) (lf 9372080982320913285148)) (node (lf 10478164998020239958028) (lf 1679437) (lf 69827377979483) (lf 1157533965012746248)) (node (lf 8560118009301034123428) (lf 7986667591) (lf 3490077) (lf 107761266884616)) (node (lf 1107989974287311014) (lf 17114587295) (lf 3457393) (lf 8560172045895129923620)))) (node (node (node (node (lf 40133852274697) (lf 13154222148) (lf 40133852274697) (lf 40133852274697)) (lf 138001394393243) (lf 23757471850) (lf 900827137522073616)) (node (lf 97316510998665) (lf 1026937276964839618) (lf 16846332147) (lf 9371765743541136310324)) (node (lf 1319069) (lf 14027448523) (lf 1153060609204125884) (lf 1261601)) (node (lf 1433647) (lf 14564270233) (lf 3178821) (lf 111060070252556))) (node (node (node (lf 10403045515) (lf 134155988795496) (lf 10403045515) (lf 10403045515)) (lf 12685058205) (lf 1621361844068098088) (lf 900827139535339566)) (node (lf 14429905049) (lf 57729259970569) (lf 9150688575524852891828) (lf 9371864833728054919240)) (node (lf 125356406571173) (lf 14027448521) (lf 2105593) (lf 2105452)) (node (lf 7583703081) (lf 6241869853) (lf 3293515) (lf 134149948997646))) (node (node (node (lf 112711552835723) (lf 1044946171472969802) (lf 112711552835723) (lf 112711552835723)) (lf 12819226783) (lf 7315742795) (lf 1144052856904466556)) (node (lf 87421711769739) (lf 8560262142083443769480) (lf 113643749955258445145505848) (lf 9298239996915272777818)) (node (lf 101716168335525) (lf 1522279352254513236) (lf 3195149) (lf 141303753916524)) (node (lf 134702591025317) (lf 8523604055) (lf 3260771) (lf 16778477690))) (node (node (lf 113809185431691) (lf 2105521) (lf 17047339182) (lf 8043618178033072422952)) (node (lf 14832345229) (lf 59928551710733) (lf 69827243696219) (lf 1157560353292206088)) (node (lf 11745468555) (lf 16577716439) (lf 3227941) (lf 9127690248)) (node (lf 3825639465) (lf 729169) (lf 3252619) (lf 909817291930681380)))) (node (node (node (node (lf 110511187435657) (lf 111063962566726) (lf 110511187435657) (lf 110511187435657)) (lf 1126004373065261210) (lf 16242213058) (lf 878300893584719896)) (node (lf 7674638256168252850312) (lf 179226167279687) (lf 68727597867093) (lf 9371846809433940754486)) (node (lf 29140078370853) (lf 122609439694991) (lf 140204578889919) (lf 141300801421386)) (node (lf 11745419407) (lf 138003542139083) (lf 3342661) (lf 135249326424076))) (node (node (node (lf 13624369291) (lf 16509747308) (lf 13624369291) (lf 13624369291)) (lf 16980091037) (lf 136904835899593) (lf 1116999922052169780)) (node (lf 14362787992) (lf 128106595147973) (lf 66528440148023) (lf 9372081006510169096264)) (node (lf 161631833538599) (lf 16174948557) (lf 3318163) (lf 1157552660737228868)) (node (lf 11879702673) (lf 14832853205) (lf 3293523) (lf 909805197302775822))) (node (node (lf 112711552966797) (lf 516153) (lf 68727060930605) (lf 9372080975723843518480)) (node (lf 120407194820747) (lf 1486246156383649867) (lf 136905775456441) (lf 9372063014101892137072)) (node (lf 128104447402121) (lf 7852433477) (lf 3408145) (lf 10335879176)) (node (lf 16443154597) (lf 14967070927) (lf 3211625) (lf 107763145932836))) (node (node (lf 927837190414786698) (lf 1630403) (lf 111225898279994892218925104) (lf 9371864816135868874792)) (node (lf 10671579279) (lf 121509793849541) (lf 1144052860663513274) (lf 17248124940)) (node (lf 11678351498) (lf 8120901719) (lf 3309863) (lf 9224263824355973709832)) (node (lf 12416639157) (lf 1827025) (lf 3449251) (lf 9224471005331995918372)))) (node (node (node (node (lf 109961364504713) (lf 135253218738246) (lf 109961364504713) (lf 109961364504713)) (lf 4094009373) (lf 16443547845) (lf 900827139132686376)) (node (lf 14295670941) (lf 117661167575234) (lf 134706483601589) (lf 9372062982216054931510)) (node (lf 160532187676709) (lf 5436465229) (lf 17114783967) (lf 141304022646906)) (node (lf 1433743) (lf 122610245001371) (lf 3293511) (lf 10335928334))) (node (node (node (lf 42333143965709) (lf 137455463252086) (lf 42333143965709) (lf 42333143965709)) (lf 8523341855) (lf 136904835670185) (lf 954873085252239432)) (node (lf 10330573028833030774792) (lf 114912455598217) (lf 1144050661371822262) (lf 9372026965513663807564)) (node (lf 12215238823) (lf 6107619413) (lf 3482023) (lf 1157552660871446598)) (node (lf 16174686381) (lf 14832804045) (lf 3408225) (lf 11141333030))) (node (node (lf 918828892453707914) (lf 1564857) (lf 13429734148749316948012) (lf 9372080980121890029592)) (node (lf 981886983952621706) (lf 120410282221707) (lf 9445854497302812229816) (lf 17247862817)) (node (lf 128105521160357) (lf 14832804037) (lf 3473689) (lf 7305649318299359805448)) (node (lf 16577405111) (lf 17114587351) (lf 3244397) (lf 11006738468))) (node (node (lf 26939175854093) (lf 1459212463857270853) (lf 1990771) (lf 9372080988917983051816)) (node (lf 12819095695) (lf 936861435992506508) (lf 2072701) (lf 141296640294924)) (node (lf 59926403915789) (lf 8120901657) (lf 3391789) (lf 7305550241306580729868)) (node (lf 12416622761) (lf 1810641) (lf 3219847) (lf 127554489745446))))) (node (node (node (node (node (lf 1589386) (lf 108864805060676) (lf 1589386) (lf 1589386)) (lf 9150418326558640242840) (lf 2105553) (lf 3383707)) (node (lf 79724190736521) (lf 125907840344261) (lf 974963) (lf 9372026947921477763116)) (node (lf 270361) (lf 52232104534087) (lf 1153060609606975676) (lf 1157559254183215118)) (node (lf 11611185293) (lf 16711885013) (lf 3440961) (lf 91268860657676))) (node (node (node (lf 10403029131) (lf 135253487173706) (lf 10403029131) (lf 10403029131)) (lf 12685107357) (lf 66528037642281) (lf 954870334929666092)) (node (lf 14228553884) (lf 57729259987013) (lf 9298276040563618513108) (lf 9298276008120105762874)) (node (lf 98967590600869) (lf 5436416017) (lf 1056889) (lf 17248600134)) (node (lf 3288702993) (lf 9224371956933029609626) (lf 3162443) (lf 111060204470286))) (node (node (node (lf 95117487743115) (lf 1044943972449714246) (lf 95117487743115) (lf 95117487743115)) (lf 12819292335) (lf 1117024664621220008) (lf 1117012567442522202)) (node (lf 12416393353) (lf 128107668906121) (lf 66528440393833) (lf 9372081013107238862932)) (node (lf 57727112224777) (lf 745559) (lf 3293449) (lf 1157559260223012968)) (node (lf 11363716799950966136868) (lf 16980353181) (lf 3162467) (lf 1261676))) (node (node (lf 43433863553039) (lf 2105533) (lf 17047617710) (lf 9372026940224896368670)) (node (lf 10537361549) (lf 44535388921925) (lf 69827377979451) (lf 1157552656710696968)) (node (lf 8560118009301034123400) (lf 16577667287) (lf 3408159) (lf 108860778528776)) (node (lf 1515577) (lf 778329) (lf 3482023) (lf 8560181053094384680996)))) (node (node (node (node (lf 40134926016521) (lf 134153572876356) (lf 40134926016521) (lf 40134926016521)) (lf 12819325083) (lf 1990885) (lf 918841536031588368)) (node (lf 114908697043081) (lf 1630279) (lf 16846348531) (lf 9371864822732938641460)) (node (lf 1319065) (lf 114912858300559) (lf 14093889002893577470046) (lf 1319066)) (node (lf 11879702671) (lf 16711884953) (lf 3195205) (lf 127552744914956))) (node (node (node (lf 1171595) (lf 135255500439656) (lf 1171595) (lf 1171595)) (lf 16980091061) (lf 1621357445551554600) (lf 900827139937992756)) (node (lf 12215107736) (lf 99135754527527676485877768) (lf 9298262528114529304756) (lf 9371909869724328706120)) (node (lf 1368103) (lf 16174948559) (lf 2105585) (lf 17248993398)) (node (lf 7583703057) (lf 6241820749) (lf 3342667) (lf 135249460641806))) (node (node (node (lf 95118293082253) (lf 9003056054142271029322) (lf 95118293082253) (lf 95118293082253)) (lf 17114325167) (lf 8255266891) (lf 9371765723749927010320)) (node (lf 102815008792731) (lf 8560262142083443753096) (lf 113643749955257345633878072) (lf 9298276025712291807322)) (node (lf 92919941079177) (lf 1744981) (lf 3244301) (lf 76974940848136)) (node (lf 16443187381) (lf 6376054815) (lf 3309923) (lf 137449289236588))) (node (node (lf 113811198828687) (lf 2105505) (lf 1974385) (lf 9297996775047603634216)) (node (lf 8117414157133615939724) (lf 59928551661581) (lf 69827243499579) (lf 141297580081164)) (node (lf 12550791307) (lf 16577650887) (lf 3326245) (lf 134149546344456)) (node (lf 8120639541) (lf 106390194915959185433296928) (lf 3277175) (lf 9224281854147646013476)))) (node (node (node (node (lf 110512261177481) (lf 127556637229126) (lf 110512261177481) (lf 110512261177481)) (lf 4094124061) (lf 16443580645) (lf 981891931351760920)) (node (lf 7674638256168252833928) (lf 179226167328839) (lf 68727597867061) (lf 9371864823832450269238)) (node (lf 1315079681447624741) (lf 14966972615) (lf 17114816735) (lf 141302814687336)) (node (lf 1433767) (lf 121510733373595) (lf 3162439) (lf 137448349712396))) (node (node (node (lf 1663115) (lf 16778215532) (lf 1663115) (lf 1663115)) (lf 4228309039) (lf 136904835899561) (lf 1144021519816441908)) (node (lf 14362787998) (lf 110514274869385) (lf 13798705064518622036022) (lf 9371900864724097204300)) (node (lf 100617059377319) (lf 14027432081) (lf 3350935) (lf 141300398391364)) (node (lf 16174686383) (lf 14832853197) (lf 3391829) (lf 9224281842053018107918))) (node (node (lf 774704907479523466) (lf 516145) (lf 62129722466349) (lf 9371765728147973521432)) (node (lf 837756402579759242) (lf 1486246157188956235) (lf 136905775325369) (lf 9372081028500401651824)) (node (lf 97318121808009) (lf 12544308438262711230532) (lf 3440913) (lf 84671523029000)) (node (lf 1098981675520925860) (lf 17114587355) (lf 3309929) (lf 108862657576996))) (node (node (lf 927837191354310794) (lf 1663171) (lf 16175145169) (lf 9298140890235679752232)) (node (lf 12819095707) (lf 112713566560397) (lf 1144052860663316666) (lf 882794047046451212)) (node (lf 12483657866) (lf 5973385289) (lf 3326247) (lf 8560199052099731406856)) (node (lf 12416639145) (lf 2105567) (lf 3473785) (lf 107763280150566)))) (node (node (node (node (lf 109962438246537) (lf 137452242026566) (lf 109962438246537) (lf 109962438246537)) (lf 8389107757) (lf 16443547813) (lf 954870334661230632)) (node (lf 12080873624) (lf 117661570228418) (lf 139104933028069) (lf 9372080996614564446262)) (node (lf 99517413531813) (lf 5436448841) (lf 17114783935) (lf 1157552658589745188)) (node (lf 12819226791) (lf 138003407790235) (lf 3342663) (lf 90169483231246))) (node (node (node (lf 42334217707533) (lf 9224416979728653418564) (lf 42334217707533) (lf 42334217707533)) (lf 12819325111) (lf 1117024664621449416) (lf 963880284506996808)) (node (lf 10330573028833030774792) (lf 128107668906181) (lf 1117028513516011702) (lf 9372062994310682837068)) (node (lf 1384489) (lf 712789) (lf 3514795) (lf 141300532609094)) (node (lf 11879653521) (lf 16980353237) (lf 3473761) (lf 13154598980))) (node (node (lf 918828892453732493) (lf 1564849) (lf 13429788191944845393964) (lf 9371765730346996776988)) (node (lf 1286173) (lf 927853687049044106) (lf 9445854497302006923448) (lf 141303619682337)) (node (lf 128104447385737) (lf 16443416773) (lf 3490073) (lf 8560027915313891016712)) (node (lf 12819292327) (lf 14967038111) (lf 3285391) (lf 134151425392676))) (node (node (lf 44531361898509) (lf 178125984563269) (lf 7986913395) (lf 9371765739143089799212)) (node (lf 14966579343) (lf 990906280989769868) (lf 68727732084845) (lf 1157559254048997388)) (node (lf 90673421238059478307602444) (lf 14564384981) (lf 3391797) (lf 10335911948)) (node (lf 16711622837) (lf 2105565) (lf 3391869) (lf 11140956198))))) (node (node (node (node (node (lf 1122313) (lf 111063828348996) (lf 1122313) (lf 1122313)) (lf 12685107355) (lf 9445732885817342951584) (lf 3506559)) (node (lf 97316511015053) (lf 1026932878649893058) (lf 1007731) (lf 9372080991117006307372)) (node (lf 270353) (lf 43435743043599) (lf 9445872513900345000124) (lf 1157560353694859278)) (node (lf 12684992653) (lf 14564368537) (lf 3522881) (lf 107761535320076))) (node (node (node (lf 1155211) (lf 137452510462026) (lf 1155211) (lf 1155211)) (lf 16980091067) (lf 62129453998121) (lf 1116999921515298860)) (node (lf 12282224793) (lf 40136939708425) (lf 9298276040563618513076) (lf 9372062984415078187066)) (node (lf 125355869667493) (lf 7583965201) (lf 2105599) (lf 17248632906)) (node (lf 7583703085) (lf 6241869909) (lf 3195211) (lf 127552879132686))) (node (node (node (lf 112709673787531) (lf 9003056051943247773766) (lf 112709673787531) (lf 112709673787531)) (lf 12819292319) (lf 9150666052578913616040) (lf 1135026965952036954)) (node (lf 12416393353) (lf 8560262142083443769540) (lf 113643749955258445950943288) (lf 9372026971011221946454)) (node (lf 89464347826477860678565896) (lf 942167) (lf 3326217) (lf 1157560359734657128)) (node (lf 11363716799950966136868) (lf 1826911) (lf 3195235) (lf 16375824500))) (node (node (lf 87420906365067) (lf 1515697) (lf 16107815086) (lf 9372080983420424912926)) (node (lf 14832345243) (lf 59928551710789) (lf 68727732068443) (lf 141296371859464)) (node (lf 8560118009301034107016) (lf 135804653068487) (lf 3178789) (lf 111059801817096)) (node (lf 3825655861) (lf 761945) (lf 3506545) (lf 891802893421166628)))) (node (node (node (node (lf 1188989886728896521) (lf 135253084520516) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 16845889723) (lf 1876163) (lf 878294296514854936)) (node (lf 7674566190327676371080) (lf 47834058006599) (lf 137455464251635) (lf 9372026952319524274228)) (node (lf 1319057) (lf 13893198023) (lf 115457138711704186634616894) (lf 1261697)) (node (lf 1450159) (lf 1794139) (lf 3227973) (lf 9396125708))) (node (node (node (lf 13624270987) (lf 137454523727976) (lf 13624270987) (lf 13624270987)) (lf 12684992669) (lf 1621361843598065704) (lf 918841538447507508)) (node (lf 14362591384) (lf 99135754527527676485861384) (lf 9298276040562678857908) (lf 9372026963314640552008)) (node (lf 161631296618535) (lf 14027448465) (lf 3187075) (lf 17249026170)) (node (lf 11879702701) (lf 8389369941) (lf 3457359) (lf 137448483930126))) (node (node (node (lf 112710479126669) (lf 9076843030437243453514) (lf 112710479126669) (lf 112710479126669)) (lf 17114325151) (lf 68727060930667) (lf 9371864802941729341456)) (node (lf 120407194837147) (lf 1663051) (lf 136905775554793) (lf 9372063002007264231514)) (node (lf 128104447402149) (lf 5973385285) (lf 3293453) (lf 7305541231908302716936)) (node (lf 12685058213) (lf 8523603999) (lf 3342691) (lf 91270471270436))) (node (node (lf 783713206245908618) (lf 9445588753034933305504) (lf 13577380161132188991536) (lf 9371783751342576058408)) (node (lf 1288081172622204942) (lf 114912724082885) (lf 139105067032763) (lf 738678858970333196)) (node (lf 102266259734666) (lf 1108007568621101254) (lf 3162407) (lf 135249057988616)) (node (lf 8120639529) (lf 1827037) (lf 3408249) (lf 1125990074984267812)))) (node (node (node (node (lf 110512261243017) (lf 13288439878) (lf 110512261243017) (lf 110512261243017)) (lf 4094074925) (lf 15638241477) (lf 981891931620196380)) (node (lf 14295474329) (lf 118211393167559) (lf 66528305913909) (lf 9371900852629469298742)) (node (lf 160531650773029) (lf 14966972559) (lf 17114816703) (lf 17248239724)) (node (lf 12819226767) (lf 138003542139035) (lf 3211591) (lf 7453376395475658784780))) (node (node (node (lf 1155085) (lf 135256305746036) (lf 1155085) (lf 1155085)) (lf 4228309023) (lf 128108474212521) (lf 1144021519950659638)) (node (lf 1253401) (lf 128106595147913) (lf 140204310192311) (lf 8855419052257054507084)) (node (lf 11678318759) (lf 16174948553) (lf 3416479) (lf 1157559257807093828)) (node (lf 11879686313) (lf 16980353243) (lf 3318163) (lf 1125977980356362254))) (node (node (lf 918820095555379338) (lf 96718788214909369626001440) (lf 68726792233005) (lf 9371864807339775852568)) (node (lf 981871590655615114) (lf 1486246157188972619) (lf 136905641107641) (lf 9372081032898448162936)) (node (lf 128104984289445) (lf 14564368581) (lf 3408153) (lf 90169080578056)) (node (lf 1499191) (lf 14967070879) (lf 3178861) (lf 111061680865316))) (node (node (lf 1187857) (lf 1613893) (lf 16174948529) (lf 9371927866530652176424)) (node (lf 14966579355) (lf 121509793849485) (lf 1135045111048782010) (lf 1157532865769537548)) (node (lf 12483674250) (lf 8120901717) (lf 3457321) (lf 9224416946743304585224)) (node (lf 12416639129) (lf 1826977) (lf 3506553) (lf 108862791794726)))) (node (node (node (node (lf 109962438312073) (lf 127556905664586) (lf 109962438312073) (lf 109962438312073)) (lf 8389107741) (lf 15369543845) (lf 1116999921246863400)) (node (lf 14228357272) (lf 1646665) (lf 139104933028053) (lf 8855419042361449857082)) (node (lf 125905692598437) (lf 7583965261) (lf 9445881521099733975230) (lf 17248337958)) (node (lf 11745419407) (lf 1126021967399051466) (lf 3457353) (lf 91268994875406))) (node (node (node (lf 1207006484530069517) (lf 909835983628353606) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12819325103) (lf 1117024664621449384) (lf 1144024269602144328)) (node (lf 1253513) (lf 119310502109321) (lf 1144050661371592886) (lf 9372081008709192351820)) (node (lf 22542605918217) (lf 7718264917) (lf 3547567) (lf 1157559257941311558)) (node (lf 16174686377) (lf 14832803997) (lf 3490145) (lf 13288816710))) (node (node (lf 1171471) (lf 2105535) (lf 17114734767) (lf 9371864809538799108124)) (node (lf 1279072873855819788) (lf 981896882577490058) (lf 9445854496202495295672) (lf 1157502079175065608)) (node (lf 128104984289417) (lf 1098999269854716100) (lf 3391773) (lf 91268592222216)) (node (lf 16577454263) (lf 17114587343) (lf 3408241) (lf 135250937036836))) (node (node (lf 26939175854089) (lf 178126521434181) (lf 8255348851) (lf 8043699245025388494892)) (node (lf 8191210140627843104910) (lf 990904631520952460) (lf 114852675792889672658288700) (lf 1157560353560641548)) (node (lf 11879686309) (lf 14564384969) (lf 3424565) (lf 90169349013516)) (node (lf 12416524441) (lf 1810593) (lf 3416479) (lf 134151559610406))))) (node (node (node (node (node (lf 22541666230281) (lf 127556503011396) (lf 22541666230281) (lf 22541666230281)) (lf 16845873339) (lf 942187) (lf 878288798419763216)) (node (lf 114908697059465) (lf 1026937276696404162) (lf 16577896691) (lf 9372080992216517935150)) (node (lf 1319071) (lf 12322848423588720623630) (lf 1153060609606779068) (lf 141298251284516)) (node (lf 846773498580074636) (lf 16711885001) (lf 3547567) (lf 108861046964236))) (node (node (node (lf 13624254603) (lf 15570141288) (lf 13624254603) (lf 13624254603)) (lf 12685058221) (lf 66527500509225) (lf 1144021519279570988)) (node (lf 14429708441) (lf 57729259986953) (lf 9298276040563618382004) (lf 9372080998813587701818)) (node (lf 125356406538405) (lf 14027448525) (lf 2105597) (lf 17248878696)) (node (lf 3288670225) (lf 6241869901) (lf 3244363) (lf 9530343438))) (node (node (node (lf 95118293049483) (lf 1126008766681940038) (lf 95118293049483) (lf 95118293049483)) (lf 17114325175) (lf 8255283307) (lf 1144046259834699888)) (node (lf 14564139161) (lf 7969930299079227113608) (lf 113643749955258445950812216) (lf 9372081014206750490710)) (node (lf 97318121824421) (lf 942171) (lf 3178765) (lf 141303619682412)) (node (lf 12416622757) (lf 6376087639) (lf 3228003) (lf 16510042230))) (node (node (lf 96216999387275) (lf 2105529) (lf 139654084542638) (lf 9371765736944066543656)) (node (lf 12684861581) (lf 42336231399437) (lf 68727731871803) (lf 1157559253780561928)) (node (lf 12550791341) (lf 14967038151) (lf 3195173) (lf 127552476479496)) (node (lf 8120639543) (lf 761937) (lf 3539313) (lf 9002902910864219226148)))) (node (node (node (node (lf 1188989886728962057) (lf 137452107808836) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16845856923) (lf 1990851) (lf 878296495538143256)) (node (lf 7674638256168252850316) (lf 179225630408775) (lf 2007157) (lf 9372080995515052818484)) (node (lf 1351717) (lf 14966972619) (lf 17114816759) (lf 2105498)) (node (lf 11879702695) (lf 8255135819) (lf 3293509) (lf 134149814779916))) (node (node (node (lf 1269899) (lf 16375513196) (lf 1269899) (lf 1269899)) (lf 16980091053) (lf 136905372803301) (lf 954870335466537012)) (node (lf 117659959279768) (lf 119310502125765) (lf 2023543) (lf 9372062992111659581512)) (node (lf 161631833489447) (lf 14027432137) (lf 3219847) (lf 1157533969039278148)) (node (lf 11879702697) (lf 8389369885) (lf 3277139) (lf 891790798793261070))) (node (node (node (lf 112711552868493) (lf 9224416983027188301898) (lf 112711552868493) (lf 112711552868493)) (lf 9371806279240076607646) (lf 68727060930637) (lf 9372026932528314974224)) (node (lf 102815008776331) (lf 50033081294923) (lf 136905775554777) (lf 9372081016405773746266)) (node (lf 128105521160359) (lf 6241820741) (lf 3326221) (lf 78074452492296)) (node (lf 16443220149) (lf 14967070935) (lf 3178857) (lf 7231871364596804927524))) (node (node (lf 927828394321764490) (lf 1614019) (lf 13577380161131920359472) (lf 9371846801737359360040)) (node (lf 10551960982613844549646) (lf 114912724082829) (lf 1144052860663513306) (lf 1157515273583230988)) (node (lf 12483674284) (lf 5973401685) (lf 3211559) (lf 137448081276936)) (node (lf 8120639513) (lf 1827033) (lf 3424633) (lf 9076897052742051069988)))) (node (node (node (node (lf 92369178460297) (lf 134153707094086) (lf 92369178460297) (lf 92369178460297)) (lf 8389107765) (lf 15638241445) (lf 878300893987373086)) (node (lf 14295670937) (lf 113263121064130) (lf 139104933028083) (lf 9372026953419035902006)) (node (lf 160532187643941) (lf 8191291231262545068174) (lf 140204578693311) (lf 141303619993716)) (node (lf 1564847) (lf 138003676356811) (lf 3260743) (lf 8560181039900245147660))) (node (node (node (lf 24740957921293) (lf 137455329034356) (lf 24740957921293) (lf 24740957921293)) (lf 8523341871) (lf 132506789159081) (lf 918844288233209928)) (node (lf 1261056277933719577) (lf 128107132035269) (lf 1144050661371822294) (lf 9298140910026889052236)) (node (lf 12215189671) (lf 14027399313) (lf 3449251) (lf 1157560357318737988)) (node (lf 11879686289) (lf 14832853149) (lf 3375457) (lf 11007115300))) (node (node (lf 918828891648401546) (lf 1564861) (lf 13429788193594314408012) (lf 9372026936926361485336)) (node (lf 981886983818403978) (lf 120410416455883) (lf 9445854497302812360888) (lf 141302814277665)) (node (lf 101716168319113) (lf 16443449557) (lf 3424537) (lf 7231862342004387381256)) (node (lf 12416639143) (lf 14967038159) (lf 3195245) (lf 127554355527716))) (node (node (lf 9346855575561) (lf 46734412161093) (lf 1153054011328954544) (lf 9372026945722454507560)) (node (lf 122606218076303) (lf 990906280989769924) (lf 1144052310303523002) (lf 1157552656979132428)) (node (lf 1417261) (lf 8120901705) (lf 3522857) (lf 78074720927756)) (node (lf 16711622839) (lf 1810649) (lf 3187075) (lf 111061815083046)))) (node (node (node (node (lf 900812294652559497) (lf 13556875338) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685107381) (lf 1908841) (lf 1144021519011135528)) (node (lf 116560313417880) (lf 44535120453701) (lf 139104933028021) (lf 9150566947541339553850)) (node (lf 125906229469349) (lf 5436448785) (lf 2105473) (lf 1157559255793827878)) (node (lf 1450033) (lf 999920078253801626) (lf 3490121) (lf 107761669537806))) (node (node (node (lf 1207006484530167821) (lf 9002920943954426413126) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12819325087) (lf 1080992018976014504) (lf 981896882039767116)) (node (lf 1515673) (lf 128106595131529) (lf 1144050111280234678) (lf 9372081009808703979598)) (node (lf 57727112241189) (lf 745557) (lf 3178761) (lf 1157560357452955718)) (node (lf 16174686353) (lf 16980353229) (lf 3514795) (lf 13557252170))) (node (node (lf 25840603766799) (lf 1548473) (lf 17114456239) (lf 9372026939125384740892)) (node (lf 1279072875734892573) (lf 981897982089117834) (lf 2056315) (lf 1157532865501102088)) (node (lf 128105521160329) (lf 1761367) (lf 3440925) (lf 747672312182259720)) (node (lf 16577388711) (lf 14966972575) (lf 3441009) (lf 137449960325156))) (node (node (lf 44531361898505) (lf 178126521466949) (lf 958579) (lf 9298077842039919706156)) (node (lf 270367) (lf 990906280989720716) (lf 114852675792886373586534460) (lf 1157532865903755278)) (node (lf 11879686285) (lf 16711885015) (lf 3350935) (lf 7231862344203410636812)) (node (lf 16711622825) (lf 1777873) (lf 3441021) (lf 135251071254566))))))
set_option maxRecDepth 524288 in
private def p16250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4292852b0d2e14a434c82830d2210841bb83210a3e07bc26585ef0a6e044c08185530cb6012c32581ab0101044e01a85250a561a5c294869905061a4421083770a4e1a6c28f84ff0e36113c325804f0d25014624785b30696149429586970a521a64141869108420ddc293869b08060fec3a08451089e19ec349869505fe00d402780510c96196c38d81ed03d6199c344811b02251a561ad85b38a4a14ac34b85290d320a0c34884210a4e1a6c31a8695092216cc14386ef08321d0a2d9c5250d2a0fec20185250a4e1a6c295869705061a442d9869305fe0bdc01388c08b67113c13b87328507149429586970a4e1a6c1418693075b113c394435388320a22141c5250c6a100c1fd828305022322141c5250a561a5c29486990506199c21181ed0a4e1a6c31a851f08060fec34a849106ea0eb426585ed0a6a16cc1a9827511910a0e39485250c6a100c1fd828311930bdc17f88c3804e000a460c63500051c6e29385250d3608741d781050a521a6428f84cb119617b2141c5250a4e1a6c46485290d32147c13a82810d2a12441ba83ad0506107c26585ed0a6a16cc1a9428385060014134826702c611b60c981388507149429486990a561a5c293869b08061004134826708da107c211866705061b94165816508a2113c20e867b0d26046c1408689095a124c37342838a4a14ac34b85290d3211b4211866711861c6c00a80130ca6192c0818379064a0a0c34988c10a4a14ac34b85270d36113c31a83fb04d6098c37c80390cb622de45180ea8507149429586970a521a6423684230cce004c32580150ca61c6c461863508060fec1358263119a0bfc17d82810506233c45b867b006e196c07588d18062000a45bc5250a561a5c29486990846199c293826904c6061c45b811b0959233e29385250d3614a434c8695092214ac34b826904c61be437d8451095a19ec08d8186919b14942958697064a14a434c83790206230601a88bf810202e62a985370aae02e2236c5250a561a5c293869b08060fec2368451089e19ec34988c9117e230417f8035009e0144325865b020a06ac1d7821d0db21544465c5350aba0382464c5250a561a5c293869b089e1a4c228867b0a521a6431a826904c607b40f586670d12046c0c38049000522fe29285290d321a541ba85270d361244295869708da113c34984510cf6147c1348263099617bc29b8553117e1b8c2c786e70c96104c0d584ad0db2061c08d843c917f149429486990d2a0dd4293869b0922147c26585f30a7215d42f785370aa614ac34b846d089e1a4c228867b08060fec134826311861b6417f818705060afc0878743028a12b408d86668db300d4027864b020a22fa236c5250a521a6429586970a4e1a6c28f86e5118611b42ef85370bde1c6c36c869509220dd426546d98a4a14a434c86e50e361d0415a82bf0e661cec14e834b0db20dc4463c291118b09f42c9c8650b251c6e0f681ef0cce005432946d98dca14942958697118611b42ef85370bde155c36c85290d32149c34d851f0996124c34480b90e3511b6292852b0d2e147c23648c3835206ac33380130c952306292852b0d2e149c34d82810d26113c37282bf0e8122fe19280808bf7155405b44ff843a0ebc26584ff0bda17f42fd471b812e194a2c7c40304d609a402780928ad709fc2c88881023114ce2da858e82271c6c39881130ad614cc13f48b78a4e149434d85290d321a5424888b6917b0ebc07048bb8812162445cc5f70b8522de292863511461c5a45ac02b0005228e017800290e300a406c459b85ce21c229fc00d0ada17dc29f45738ae6166c14846018052000a2c1c23f019e03f21e3c3a9078e1802264c3710a46079c11984b104aa13244518582914309c414d4601914203822dbc52508c514361f5850d0c0216da459c57b038922c60848223047609b2456c417024d0b5e0118002855f09bc19483d1115a0abc20282d707020a2223bc52b066a11da379c6f30dea09b2457c52b08ed22b61d883b305110abe19482af080922ae13782869153046c0b242af855e0c5a453c2710005229601180528b8314f42e048a38a6e17ba450c3eb0aba17f42dc45bd82120f0402880ea8a7714ec2de83ea8c070fbc18b46018c061802377c415050d1bb60da822702361bbc376826c8be303840e2855f0be215f244fc48b0821227608d822703a5226e1df85089133071c0a4812690f7102443d812c85bf09cc16f48978a1e12fa2eec5fd0bb9225620d84108bab17dc2ea489383a204a2443c887051d16662da8598912321d42b6488f817a0272299c5330b212236435828e911714cc2b948898ae60a4c2cdc5330b35220e1828882910f16642da85708e6f0a7415182850e6d22161f9839e9107112442ec85d0811169e2f485a6910314cc2b545b18b6a16c243fc4090b9216be2ed85ae90fb102443dc56f0bf2171243cc13f022d21de174887290eb17dc2b245478bee151a439c4490a6314c4169485590aa169a42ec5cb0b520b522e3c5c710b921c6169886790ce09ea2d4c5b50b5114c62d484090a62172a437c2d510db0a4c435c8590b4921a6169827f10cf168c432c5f70b11218e010808300e12186010800290bf0b9413f485d88f6102242dc5c510b317e42ca48578b8e102242ac5e90b8d214e2fc856e90a314ac292819308c5) (ReplayFast.packedGroup 6 0x114a04ac05b03860b1c021852b0a5214941348267012a102c209821704361ccc39d874105461ab4357852d084612e433781df02c102560e1805b0a52149c25284870a5a0254227c21704350256399873b05460252021c04307cb086c39441c384de070a163c05b07ca132427f83530802100c163844f099214a4293826904ce11c40b281d108361294243852c86a7044c15483528a5b0fcc200836d0a4a113c355873b06c21d2227fc3e50992100420182c700b61b7c3978731054e113c39944c98802100c163852b0a52154a227c52b0a4e1494358844f0d590f9613884c8843714ac293852504360f9436944c98e42016c39482eb05ca1bc4461872488e3100c20082cb0a5614a429284710e821b443568427884e19da262c41b024d11c62018401059614a429287410e661b9415486af08ab108c3374453889a113c36884b10d89113629485270a4a1b5425886c6813314a429384a50132128a1f2c4530d0900ee29385250a561b4c201826b04d2098c04981870ca21a1401d84530df1086e295852504350d4e15287388437113c22a868280b714ac29385250d721af4320805b0e521144340821784ea000a0e1c35b06a506960ef84bc82a30afc14240818a5614a40a8843c806f016c29286410a4e1af429586b907f609ac1348263030e1a04040864d006e22dc32e40818a4a09a4320840304d622d4047405b8a4a14a435d85270d7a14ac35c805b0ce2108c0408681024a114420b874082f7216c20440818a52149435d852b0d72016c33884230e4e14a404081210a56016c21e40818a52149435d852b0d72016c33884230a4e1af434581270926106c20b874280b7070c01a810f0a4a14a435d85270d7a14ac35c851f00b61aa41bb832108420204340811b0d16124c10b81eb099617b429a88b2812b14ac294843b0e8102060d28451043605ec23885dd0af1016e0e18035021e149429386bd0a561ae402d80050026193408281ab064a02042a885350af20254345811b0d02114410d817a812b149402d80150caa004c32685290d76149c35e849307c9016e0e185250a521aec29386bd012a124c248868b0d66046c04c840304d609a402d80590042024204ac1c3006a043c29485250d76149c35e840304d609a404a864d01220084226865d00b20ebc10e811b0d1607ac256c1010be111360e185250a4e1af429586b9009612b204ac5250a4e1af429586b9012a046c340845103a21d1a04ac525020a070c01a810f0a521aec29386bd0d16085c0f583e50caa07142be85370abe025445e865c812b14a429380e3012a02e438b43e58a52149435d837903d6149c35e8217020a043c0e2857b0a6a17ea0e1c10f0a52149435d852b0d72070c21084230d5219c41f2864d089a0414262811b0d1614a429286bb03d6149c35e82170a561ae4211867108421aa40e2857b0a6a15542648005002a195427ec3790175132620f826904ce21440b144c5889a149429586b90a4e1af4256c68108a21d1c253c41b1125113629285290d7614ac35c81c308421aa4211867107ca193429386bd0926124434586b302361a0401b80990cb90f96201826b04d2004c04941c38a52149435d85270d7a14ac35c81c30d161134253811b07ca1a0432e84510e8e026424886b2894f1c9c20b85290a5610f2226c5250386074434543e58a4a070c34587270a4e1af429586b9080609ac134811b02b61a0404980370c9909e620b852b0a52053421e41c38e5214a429285270d7a070439384170a561ae422681c3094a11e421d8409053a0704293852901720d2c2e1852d0b1209e41ad87208387149429586b90a4e1af422685290d7607ac10b8493021e147c0e1857b0afa14d429b85ed0bfe132c26283e509fa120420485c50a5e16542b785c30a5a162429485250d76149c35e84930db6085c39384170a561ae4201826b04d210f421d813b02b6053414e80930e3e1934096812f035609ec264873505220ac439e44458812215416842838aba17f42aa4043880609ac134800304ea046c00d80430056023a13ac26904c600940c3403781b605dc228803700b61be2089c6e10dbe0a8c37140b9895a102c25340518a4a14ac34b82830d220c8429486990842149c34d80510cf6114428f81a508e2177c29b85570226194c0f7810306ee02da028c5250a561a5c294869905061a4421085270d3618d4134826300a2124c34480b90d26113c3a08275030e0ab6012800284eb14ac29481210236111205cc5250a521a64089865303de040c141869106ee14ac34b858f04ea013c32581ab01721b6213ac58f0a4a14a434c85270d36014424986890226194c0f7852b0d2e0a0c348842106ee0c8420183fb04d2098c17f818704ea043c08d82ad0cce16840d481450a7a15da028c5250a521a64089865303de0144295869705061a4421083770642149c34d851f08060fec3a384cb089e17cc34985390b3a163c15684ff04ea0bfa2c7c5250226194c1418691000a00242c7864a822716cc292852b0d2e14a434c82830d2210841bb85270d36147c13482630d2a17bc04b80950d12196c10b81eb0996044c2f681870a6a043c45945ef8b66149429486990a4e17bc34d469580a216cc292852b0d2e14a434c85270d3619ec22887470bdf124c04b868880a314ac294828300a2154e209843a89ff)) (q (ReplayFast.packedGroup 6 0x179402780070cf200dc19281ab0a3e099c0b1841f08dd013e00880df009e0374158811281bb1b7c02186e700fb149c292840107f60d741a886c2809f010c37385270a4a14a436a803704d2099c3718423098619e4374816306d60692008c10f0a4e149429486d5006e001403e8099009e004c00886790cb2108c0f6814502060de423880ba809f01f406f82b3009a026400285270a4a14a436a80370ca2037421186790073005432c81ef06f20f9401a85270a4a192420183fb009e0bfc33080390d79037629285270ca2041403e804d0132001408785290daa00dc28f846f0bc2179c2f185870ab215dc0a28679002a037432c414583da05120a1c0bd002d01f600280df0516149c29285290daa00dc28f86b1064210841bb82ab0b3e16fc2f2807d0ca206ac237407d8226149c29286b10c9209ac2018269011e050c20e807d0509050e01b85270a4a14a436a8421008610041fd873106ba1b0c29385250c9209dc03e86bc822714ac29483ac81bf149429384030c9214ac1f9846100d20c5a027c26b07f6098c45b404d800a149c29285290daa00dc135840304d20fa41f38325063a194435e808f00260044027804d006a19e432c86850cc207b410c80e081bb07bc27e4099806e149c29281a9035619e4009865081031494295846680fb011400140438a4e1494324840307f6010c03e840b0832037c46182f680fb044c10d808100fa10041f9826704ba026424384528133086c20f85270a4a1924021821702860b5c01a83fb07e6000c04c8027008a19841cf865101ba1b3a10dc5270a4a085c03e85290daa00dc2018401058a1ac42108726842f01f402185270a4a1924294840107f60fcc10b411380fa149c29286490806100410d82c90d62044c1ad8286843701f4292852700861924294840107f60fcc264821786b61b0c2518489090e0db4363821706721b3a10bc39d05b2000a0f5c5270a4a192400141e78826104206ec037064a06ac082851f075203742b081c58b7e1794237407d80fa069e01288a680fb09c403e800280f701ec02d41a384e20acc142414388060fec17f4101820607bc1bc80b7058e132a077c4870821037e20183fb01be1042076c4190821037e20c82fe80fb00cc03e407f806e14a429286a5084619b203ec40307f60bec021403784c611541fd826b0a4a14ac01b865f01d6191c451407b84361be203cc71105d21baa028c41d050d00de01b85350aba149429585270da608741d7810101bd00de292852b020214a43688555006e195c1bc81ef016d00de22a85250a56100c1358269006e193c05e8092806f1494294852b0da200dc36283710b72158c29386d3075e040422a851f00f209440f38051014a02f433183cb07d603bc03f807b0db901e62f685250a5614a436880370d8a0dc42dc85630a4e1b4c1d7810108aa147c1a980bd098e12c402880a50cc60f2c1f5814301da01fc36e40378a4a14ac01b868d0bda160429386d3043a040422a85290da2147c201826b04d2029c054866300a2079c11a825506a602f404b80930d82193c1ba81a70346132c33b8683083e085a01bc5810ac6155429385250a561b4c10e810108aa14a4368851f080609ac13481eb0922195c01b83e306e21b1405380a90cc6014411a825501de0174047864f00fa14ac292825300f203bc053866280fb149429585290da200dc1bb86ad06e21b141f185550922195c0f585810ac6149c369821d0202115428f80a70152198c028823504aa03bc0d3807d0cee005436e41438b72158c29385250a561b4c1d7810108aa14a4368851f080609ac13484b100a2029433183cb07d603b402e807b011e193a01bc5250a5214ac36881eb0a4e1b4c249851f0bda132c2aa84910cae050c20f85250a5214ac36881eb0a4e1b4c24981c1043a0ebc08080db08aa100c135826904ce02f4049864f007200dc24c827502ca043c0e2857d0a6e157c06f44998806100416582810145050e20f85250a5214ac36881eb0a4e1b4c249821d075e11541348267095a02f408786dd02ca050c33b449183d604041bc80b688e315642f1857481c3040c07044558a561494323800300461c3a227c4150875109e29585b687cb040c45f43ad882e10ea1a9c5270a4a14ac36985290da2124424986c1012e1a32163c5f50b7e156a141c02d0005044e1a981130e5e0a9c39842758a56149413a8421084d09d6295852508aa1ab210bc26904ce22a2034c0330005010e394804300d2149c29480b903a2113c02d40e181760a0c07040698a52149c206840f0945010e02d852b0a4e14940218647075a1922021c05b0e52086c0218471042d010e02d81c3058e010c394821b0932085c0a584c48083100c1358269052e00640208069011d010e02181c3058e016c1fd826b04c609d41f284990e52086c05e80ab0136000c02380c901d50f961f284718a52149c0e8841b09490f9602d844f0e5109d6294852504ce09740f0848706d612da021c1c3058e016c29585290a4e100c2008043058a104c2388487094a026421e81d100260f941348263030e09d402a44718826070c163808108020fcc133825d08a70db40f08095817a02c2021c1c3058e016c294852708020fcc133825d0086025420d84c5094a056c0a5848703c20db4296872900a2114c3a287370e7d114e29585290a4a) (ReplayFast.packedGroup 6 0xacc45543c7827a045219cc3c70671147e0bd82908a3b0d2c144450b85ca1112284c26f082a1042283c0bd003914160a0887a8a070a8c14844ff84fe0cfc16944fd854e0a42275c30510da0b42273c02909bb03c403644db883a04a226cc3330121135e1c580a089970734094418f831e051c09a44c985d2131e03b803c897b0cac259c1bd115d12b60ce813489430a5c14e827a893308bc16544958312124e23584648923219c16844718b1a0eb422d446f8046115e137800281db09bc24480ec88ab13e4235845688a71074144445185a20a741708284889f122444a444d84e20b5a210c2b30031102617482d088030c1414943eb81c6028a080c52302010fa6290850a87cf15fc2a743e58afe15121f1c5b50a990f2e2da8542878f178c2d643ad8bd217621d4c5e90a950dde2fc85d086eb17e42a043718bee173a1a9c5cb08110ce62dd83ea8077149c01d404d821a0132020c10d00810c960838582864309bc377431d8a4e226a16ec1f91139024e0868092811b04340464091821a0242142c26f0509023e086808e81d7042407542db84e60b6a144c26f05110a661388298852f09c414b42d984e60b72165c5270a110b2629484dc858f14a426d42ab8a52136214dc52909ad03f608380fc852b149428e42878a4e141a13cc5270a0909d62938502807309bc01c426b845a16f212ac03305bd094e12a83eb0b821612128c0f100dd02ee01480ba846b120c24288388437112c1b0838f10dd08660a28114842f170c204400980560022109c593052107be43582d483d7231414741c58b2609ea0d2c0f110e101f603e88510e3901f639184030a4a14ac23083f308c6066418b870f034a1cb4292852b08c20c04231818900fa07142fc85c503de11e40f541c58a5214942ca856f05260714098407d8e46100c292852b08c20fcc2318199062e1c3c03e81a58a4e149410781a509e501f603e83610e5507be2948525097212dc0f6c1d506be02da03ec5250a56118418082930b2a1cb42fc807d0b8a07ae20484470e5107161af81d5097906ae0c182fe83530a4c25985970bb617aa0d2c39b0e1d05461728872828b102445c8564806f14a429280370d9a108c33a41138a56149c01b86c909c61a72081c8530b15037e45d827e81bb166414940d18b921022067c87d025d02ee0788072816f222409840998b9a102204bc5c5081102061af829280fb1204395407b89d6139c0034061859a018203cc2a304f5018603c8714809f1adc35a84510cf901360db808e809303140504043865e0ecc2024041866e023a01dc4a10776141201cc41502a1004e1f683f105f5001e003802b03d5002e2b9812e801306440ba40078a4e149429486d5006e09a413380df000e002400580130e02108421186b10cf20acc0b240138a5614a4008c2b1089d002e00486ff008601f4381400981be149c29286490a5209ac20183f304d20974004800b056a02443288011002603f405380a50d3612f422686e900ee0b5c37e4013800e037c004800b056a0ac413585250a4e100c13480910ca219241fd866500c21afc18682f70d7a0ab401d40118a4e149429486d50cb20de40f780df0012002c15a8037080609a413580910ca20c940d58105083e147c05b81c50ab5002e00485270a4a14a436a80370e4e108c33c800704d2099c0b280df0566149429380130ca2026402680050a5200e436a400981be0a2c29385250a521b5401b86b1064210841bb8009055616742f1855900161b5c008865903de02ea008c5250a4e00dc29486d50d621084004800b017a1b8a005c5290a56037c21d84150a4e1494324804308020fec06e835d017a027402080028013149c29286b1000e010c294852b04d6100c20083fb04d2099c00280910ca201dc005867902ca10ec20a835d0d86002437a83510df5002629385250c920ab2003c5270a4a14a436a8649006e09ac201826900220244328804f000e1ac408984210e0201dc37b82d70e25001e00380b5009e037c02185290a560a740048417056210f409d80490e061bfc00785450afe164402fc35104f901262958009082e14a406f843d05620a7400380b50a4e14943248003009e100c134826b00220244328810f00ee009409d80430a4e149429486d504ce097437a86fb001e15142bf859104f609f4170849500f61bb434740098012001c29385250c92000c027840304d209ac00880910ca214a436a80370802099c1658163083a19e409381250846025c380828900ee012437b4009800e149c29286490006013c01b840304d209ac00880910ca20c9408280df008614a436a851f08020fcc12e82790596020414a86c706e2017c07e80c9019e029406886610d4e12f43678213001201dc1e3405f883a09e400385270a4a1924001804f080609a413580110122194402185290daa00dc33280b303be002403b805f0d0e04cc33c8127024a108c04b86f700920a22040c27901be001c2928527080609a413580110122194402185290daa192435f829b014e0dac332806100131c0c38084c30e09001e29385250c92000c027840304d209ac00880910ca2037c1f9825d0cb2002400386b10cf2040c0d28295010204cc0a280aa834b09ac1f9825d015a051601780fc82071494293840304d209ac00880910ca2041429486d506f207bc05b855b0b7e))) (q (q (ReplayFast.packedGroup 6 0x64c09a44338816077c2878655026e12e41b1843303fe0b22333c3b107720b62332c0c50039198e013830905de0b6a2c9c27d0b261532330c2a5118d197e09e83c7025a16ee0bb85ba8cbb130420242b5856a0a6232dc36b0531196610784f68a630e3c17285308caf112417280de8c930a8c2bf45fd8bfa112c22387b08bfb1ecc22487b48a4b061429242f585ea0972192c17f031a05c211cc32502dd03fe07f82388adf09cc2b7450b8892142a286c50d027102362fe808c8a53127c324451d883214a20cec51d033912c601584b08cab122c44b4405891610122fac24d0be90abe10082ae823b00bc08e43cd877e0f32329c41d05090fee1fd842c8ca30aa413e464f80660b62326c22f07760a1a192c171005602f404a83250155192e0ef81388c9308ac0fd827907ee0b22323c50f09ed17ee01585fa8c83104c266843a887b104c266843c89f7111c27d46358546147a066c0cd0bff0edc07545fd836e024a2fdc19902e90ece1d982fa8bf30acc14c45f78696028a2fac3e10529062e0ca818b02d517ce25181fb095501461378050887f0ac420a843e8be305e408a45ef88720b122f6c50f08c101ee09e807b078d17ae26684a489f713ec23e85368883104c26684408bd307e40f881368bcf0ad414b45e5802e007419b804c8a5f0b9c29745e384e20df41b645e184de09c41f883ef0589152e1df82f6826707cc0d7813302c500ee115803a88ef11dc2a588ae83b7076c09c45df883a049a2eec025030605ca2edc3e101f917661da82868a8b0cb40494169829a105c09281690a8916260c185888ba7105c44f458982e205cc02a85888ba3092c120858c8b9f13cc27b84890595163e20e80330b6e04a40928173043e163a2e6c3dd048e0a522e5c2410529172601985c18b820bf22e2c4610b8711a40d9c1b3115d170620e845305b20a141c083d107620ca412e400785fa095414b88a1079e001a2dfc2e704f516f61c788008b730f6c2b24589830616242d985b9025116ee0c481708b73087c2dc458f8b1e05c411e85b9835e05aa2dbc12903f204922dac157024d16ce0c1858903f204a22d6c077001916860a585a0870f0e1c164419d833a04e22d5c3b904b916860928227024d165e1b580b085fb00cc16d42f985fa0fe417c4585897212fc1bf82c88a930f942c8452b884e10b228ec02b03221474004452782ea08840b8400786fa001a292c20702e5143609a850d02e9147609a850d82e208ec0f984b489c305d425a8170897b0f7c1f08468896b06d4110816a82170434085814b002d12c60868107032201b221ac4a706b9109e2cc85d2880b143c25b440388c611a425e8134807b00f400683750a910fee4298859052212c4097408d812602340d8859687e70f6412384b505290f361178286874710d4208439f81ce026a192c3db06490abe1c582c884db103421e4055804a05c411e81728087016402a81b70121001e003804284d3001c1574263800e22c212ec007080905ae003826c80fb0b8418082da800f161403e80070e5901f603e82710a4e14941fd83f3000600bc1cf84f302d6109a11cc3cd04721432128c08300310476107817280c30e3c298405b828204b2003c007004a229c03e40078e4a112c02d84850e4a100c1fd82fb00fa001c29880610a3a0972030c87f06920d7c450830110b9016e1c78724809f00a412840078b0a1c940038037804a1582003c5250816001c29384f1041e0fec2928527081613bc2c28884800f167c38a806107f60fcc2c2859f0746100c17d8449006e1cb402780610a4a14ac2308301000e111201bc05b082e0fec1f985850b3e0e8c295852508c604740b3872d006e1c4a02dc06107f60fcc2c2859f0746098c20182fb04d2061c2d0804f0e32098c134818700b6149c27087070cfe05e4375404f8a56149c02745a18b3e1c52030c59f00c1167601788a684cf1124222425d84d2099c131825d0b3a0ba437982e50b39167e20688a28b3b1ccc17386f88b2f00ac0b845958046038c02c45858b0a01f229bc53708b5109621281148b1f00cc0b9458d806605d22bcc3050af116260c181248b0f09c4208452986b622aa271c13f0259108e0a58124822711ec1a9407f827e045403dc891025900de089807f00f600da089c52b0a52149c089807b09c21a8435184230cd5044e29381130b0e108c33984e30cd1161e29485270d96138c34f45858a56149418684608b0705dc08a458188fe0d441a4457f917609f22bec02f041e05d22bdc36b114115e644682d089d3052c09a44e585c21112003c4e509d2001a0e2c2a3038a0a3a2bbc3bd044603aa2bac06b0ac915be14180fc8acb092407e4429898610a22b1c07300de06c40494561881a000a1f3c3e70b55157e21c84a88abb0cac457455b89ee13c41da853c8ab3130c2164557866222ba2aac2e905ca1e122a9c85706a6169c2cc845088d711ac2154551860a0b422a7c0bd003115361b082908a970cac14b4545829a04d22a1c41d08ee06f40dc812483930724262454181b600fa250c2e5094114f611582ca88a30c14228828e8943142c1a983010a66128229cc1ff055514de2ea82168a6b1054158828489ff215c1a985a70a6613fa19fc33f04fd0216042805281bb0d4c18280dc83cf12240f342bf857e0c82297c27b0a5b00f41f385908a47) (ReplayFast.packedGroup 6 0x105414c82970d8a10542d546f1817a02aa377c2ed0d71198e22586628c0704ec2ef453f8772097223ec44b060a198a123c3bd06b9066e23e853e8273066c2018247027112b622484ac810b008404245e782aa0492125c3ff0c0509060be816b0482092c0ba44e1835e099412d84e08b570f5c2d542b5882a0ad415f81a30bce0dec1dc83d70d8a09721d7c4cd090e1a9c1dd84a481c30ebc07046ab87061aaa376c305051d0c3613988c2800f0c3400345e98296049c09481b502d511d628785ed0b8a11d42ab4491820e15f2210c1fd02c50a062db8087820e05c203fc11d00fe15f2022c2e70921007e14080bd0842007c1998045011e1ae41b380bd0d8e006407d80870d710d3e0ea834e888711cc221409380da024c0394229817a0cda054c2eb01bd027605480a1013a17a41144337803a005c19b82c488b7116c05042298452074a375c00f06a51ba618281c48d17066405d4685841e17ea2bcc44905ca1a12256c2e50af101f62cc8533051e01f413d4267860a099a109c193095a11b2031c2a304261a2a006c12d00c6003210fc21f04760842373c50f08c508f6108823d02e11b961be825c8dc712143e443d387a60e72370c3df07ae02b236fc47f0ed51b760ff816a8db70884190c20d02d50aee15d832081df03bc14a442f885e22ba030c48500c1198e24286628db300bc28645c185e617022a6c48302f61532049c32d012501ae01580f901e201ac0ba852704211b5e07880aa8ceb1d6433a87568dab032c05543db85461d9a1b6c3db06d91b4e1ed80aa8da31ae445546cf866210ea1fcc3f901f90c66172847f01bd0c1e18c82cf060d1b3640482e7103d1b2e07880d28d930e0c04f4047817a026c023822d0d611a4610286908d8f02f405646478916191a362c327056e0a12361c25f03f21ac2360c37b06d9198e1c7885c8c6f2224096433586520cd42f644778c6e10421c8c66307220972083c10708ed16ae08385aa8d73041c35c44cb820e132a286c1070a19108e083842282cb041c0b2418b820e062a270c10709c1163e083858e8b93041c2e44007820e001a2e0c1070b8109a6083826884bb041c12e416b820e05aa2b1c35110d103de01480f70ac51afe1b084ea8d7b143c23446bb84de15ce20c80ee8a7f111c1a942d3871e0b4a204c4490811041e034810687fb15cc09841078e1600bc08343f5825a01dc29f410985620c82083c3f5020e04241fe80d501a6083c1ce44ef891613ba35cc35506b2097235bc0c70141056e20b815a89af07fc0dbc1b502c5054e1c184d6803f10740a981b7003d1ad61738868870b0e14057414d829a22b2049c1bb01250fe612280b081d712ec14a40c984e62342026c0c901f9012e116804b009a0fe4075404d80960132359c025030605b2354c17d02a604921e5c2450d5106de0db812483b70d0404b40b58336076a007c3cb0a66003c13e80b5069602822f2c0bd0bc91ac604d80a1077a03aa23bc19708ed1abe01981708d2300bc34880d28d5b06ac17e44cf836e012c0c3438b880a227c32a81f7082a0b221bfc37f099e0e2a1d0c3b10741135617382d2871713541c580b1015a09140f045ab91560a141bd85aa87ab034c1ea80d68d07077425c45eb82f204621cdc39b0bd513160e884c4884700a421140ff8a4203fa004c02b00110436012810c88b300cc22c414f8826053a251c413094519b6012866c864b009419245eb80621a0a25ac0e301a501a61398068896309c44304477831a05aa0dec1bd08ed0676258819c895b0fcc201415b82b6049a0c8c2730505053e24385ea801312c40c88009095a05c4106814f0969045e0e081168407057c10146ab86f612ea251c487099a128a22fc88b08bd0e6e1cd857c8d5307cc0f044cb829622640b5434f827604ba03fc177031201fa17ac1c105e90d361a7834d04a5052e0c084ca8217042c0a5450d83261432353c487099a12a2352c18910f51a8e180857a8d43060c094469b899a12da326c4cd0252168625485898c9a1292211c16b0316082c0b6414b8b4213a40a58423026e049c0d682430bd205aa086c58903060432255c4f9038212aa240c7c709021f2232cc69b0836105c42245bb8906208a1d6c40b06d612ea1b2c2eb02f20eb2189c3650626228222fc13f0b750e6e22f839b0cb11a7e242881a8d3b08bc278469b8fc6104c3f3469983ee0b220f7c30503de10022aec1b90ab91a5e106817481030c0404046958efa10743c246938fb2107440446858d0a085a348c22d02e5116620d840b0736047410782d903021162347c01700820072346c1b9115d1a2e17580788d13064c325468782c6048a342c86500f11a0e1cd82de85eb13e417a45bb822a16ec2714681831215f233fc13903e604d233ec08300a519ee0ab81c7024519e623f88288cef0d8c202467585461d6a339c1f902c119c6241880c884b0a9414743ad86a6215c10b8533075a21d4212827a8cdf11fc3ed44f588fe1ea222cc31d09e9109621284588b87143c2e185ec8cdb05fc0b9456981c60272021c3f90772010a26cc05309b2016222dc1d304520272086c109021a014a08bc13b022d0bd608c845b075a15a2177c3ff05ee010a0b2c2ef05e902a605e80bf015204dc09c81af02c913be28784ee812306c40484525804a1492074c0e906b919ae28784b88cd3)) (q (ReplayFast.packedGroup 6 0xd3432441db8f7601e401c87bf0dc6076c3e4828d0f7e0e3c22587c500be1ef2146c7bf071e112c13887c50ac60ab4173877a84ef1a8c33141db8f92112c37a88650baa076c3e1405f86a614cc2d8805f10ba0a342c040798f7600e43db87bf04ee0d943e0813f0f860b9403c87bc86cb09dc01c87b70f7e09c444f87c1027e0d943e1836b0682217a1b5c591110217c401b877a86cb1f0c22484a080cf0dac32d8067080a07641c3427780721edc3df827705eb0bd43df427783ce0004266848b04ee1f0a18cc47f0f890bd63e287c3053f11241a8831880f30a8c03c81c50b160c041bb846b0bd909de0a9817702e2062413b88530262075433542778892162c2eb81da82a70b9422482f506960f4c2b584f90382053a01cc0390f71004621f801102a614e201cc7c700721edc038826f0f7e120c3e0813f0f86112404c88810be211da01cc7c700e21edc13787bf026a09dc01c82e10f8611243de86bf04f722d43cc4277826a1d443de87c30892120c04b809910b2214c44083d7053d01c63dd80710f8d05461c7815080e301c413d84810f7e1f243de80d1889603442d7838f06c215341a4827700c109ee03887bf0f92112c37a886506ca0a7413d82e50f850d9614b83010cc50a862fa8072853f197c015879883d3112c22487ca82930a740a440718f8e0d943df80710f761ef43e1844906c2120c31a87c0829304ec28340718f7e1eec23881e700021ef403880df88921f0a038c3610906025c42c829306020f5c2a682a1053e0a9438687090ea21e6406f819900e20d2c0b88527099e223a06fc09701a2037c42c85af0526052418181e886cb109c3e387bb0f7e1edc3e0848304e21f0c224836508ef0ab43bd44758f3221843bd44278f8e1eec3df842708e3120c3e283510cae1f0a22fc47b0f89109e13881e68563009405e8047013602842bb816e853702ac2dc80b0802b074428e80150721099620e848703a20d6c14d84d683470ac432d401f883a068c291826f003e000a026c2b3009906ee1b082a709fa109c2ac4145828a0992026c54f0a0e01340dd81f302c1013645380950de20d9c0264455854a0192221c1cd058302d40b541038582110a02dc6510206016a21ec4130b0d10ee0e385b4886f0a8c25643f386020fca15cc2bd05710e0e2878405070610ba193c3270a7d10ce1e786e488630a9c443805a885f12dc34c84be885708bc2ec864e86e7150c329431186d602ca184c30906e50c2e185831088330bf4134864e81230ccc048422b879a0a1c11584da81df174407742b9857209721fdc2f10ded0e4e018839305bd0fe63b784470ed106f621b81bc87e7016c24a814108550fa63c083510efd05261a484830f8d051e0a3814902d50bd614d82f509450e161bd838487bb122428084a4807b01dc01e43d9836a1b721ebc36108010e1e2188386875b199c1c0825c852b118c23283dd05290abe14e850680cb0d442c9404d817a153c00e81bb00ca058412c81f9009a026a033c597055e0eb2020c01d002e019c0d8804087a7112442f82e508e10f261f985cd11410f1e182821a878b11d417e43c3881a18021ddc2a500bd0ede0c2802502e50ebe01184b487570aa42d643a78fca105c42143a5883210542e183ff063d0e461ad80a087170edc1e94311862209721b9c30f04b90dbe23f8485106d0ce6440845e847b08f40b941db85ca217c13d834b053a076a194c19b001f0504154800e85f30a9c0a0837707f50afe17c82fb115e0ee415f4323804205d4292818a81df09cc077431f84de0e2a082c2a3020909060c0824080c3112c03040f787e203da18dc39707210c1e0e386b6858f121c34d42c588260eba14dc4130d4d09e60c784ca84eb12ec1ec84b884cb05e41e342538492090c0554231865611a2112c0770a5d023e047801883d707cc05841e9860e0e9c19c41db89461154320415b8b8a11a40ad81c7039a041a0dfc289050a0ca435c41b987e209d20d9c1b90879067e07188a482a70ac420a843b0706042209ac2b10b55041614781eb10b2076a06dc433113d00fe2a38865007e09fc06d85f681ff05e4264409f84f2054c1e4822507860fb414383c3078a027c13783bb096609c416283c904e6152c20682790d1a04a426f851309da06cc45785c5026a12f40cf8265037e0f5c163801b095e0fe407f829b0c7103fe00d8135081e10341d280ff0c4211dc30c86290c1218f431d821503d2041418f836f046103fe1b9825301fe0c6c191860a874b0eac1d2863e84a709bc138861f04a6189a07fc52107d203fc3028607020a14ea1fcc62b0c5e18b4319861706e60c6c1d580fe8787027c137825d07860eec13c80a2877712741dd835c87ab00041ea43c9813e000445781b902e50a6e13782710c46094c30d427983f6127c16483f70a7909d618785c484a70444129867505520a943f142538eae1f840a087ce846f0fe405642318a4208dc1e48252813f08c41308265013e0b241fb82ca813f027c14d849b113d08c604f829b085e227a04fc29b0a5209d424382af013e097c11886c90591027e157852904f20eec1e1809e84eb125c457826104e9125e24d841085371be437d829b092e104237dc265115d1be624d842f04ca0a6a37bc2ed04b91bd6242821689af074425384c509ae12a2379c351118d1b16071809a8b57) (ReplayFast.packedGroup 6 0x4629a81090022004c19886b882271f5400387d3006300c404fc3950f9900c6018828f07a6027c18280ed0fba120c1e6409f80620a3c1e98305059a044c04f84070d760f3204fc50f060a0b3414582d503de16941af8853080a1954163809e835308141db403180620a3c182866f0799044e1c681a90c8d00c603487d50fb21124018811302a500c601880690faa0a2c119835f0802166416f866f06a50ad61f7830f05690b6614286ef115506e628c81b880630a9c01882d902a61f521e9c47d0fbd0aee17682f10d720aec12e43cd8fa2142c3ec431b8a5a09fa16fc4490fb10b6618187eb088e1fa20b2c02706360b6416f830f02c90f2613b8392877f2084225883684cf0ba413343b5890a20921d7c485101d0e9641c844710610e66242876e82a70c140a943958db20e4e0348008833720940cd881e87071dd4152883a867f0b9440a40ff88120f9c07f42cf84ee00220e7c1cf073d08be003804c8227120c117405f8226017c2998153059e0cfa016c397005903de1e880f685ff020c00b42db87260bfc16d436785460a943b9407d854a01f218cc35101510c2e0bf8170856b0bf412a839907f505ee0bd842480eb05dc03a402d805a0c2c16f42a788fe12143f841bb828206ea147c7d5006301e401887b682db0a9c0b6400d854e0504006828e82db0fcc147407d80fa0d4a03ac2e109f5013e03a804e81bf08140b6404d803e16743df401f81be007c1b3804d01bf0ad4138800306ca00bc13882ad0ef60b9c03087c90632037c1b5431984e2113c18c436b85ce13fa1b3c271056a000c1b3819309d10d9e01787b886cb00bc3dd42b58b3a0022026c2b5025601321a7c38f09a90d36174806086870b9c030432b84e2227a191c447109d0c7e03d87d0836f049c0db81288623071c45643038892112c3f642e38892112c4194151890a0542068c48301a10afe19882be851b121c14642cb89160e0a159c3cd08550a1620c8284855f07f43614265802a0992115c3bf0455005600a84c4853308b4267407b821e01ea14bc821090e208a146c4170c9909ee20d84d684ef00bc22b422f88fe1fba0f6c02b02e906ce17c8764831b09c445a407b80f601a40c64149880e05220d4c20f001106360cc857d0011057e44f880c82bb057c3324153812e217442c83430525052627f8341068e21a2098c38d07c6150406b410382ba06ca03fc35f053a01fa07ac52506420c8a05bc1ff0971023e07983ae80ff141c1a7809480f701a4004807b011e01fc3d2408f80d2002403f807b104e01a440e8009041e15f408e818902ee06b4047848b0a1e084c07684f1100e13e411783d3030e12441a581cb07d5023e017808f114e204a03dc069001203d4017820f0afa04740c4818d02ee04c405b87a700f6122c284821302a61e7a03dc07b0e9e11243d581a90a9a052443d40b7860a02dc047c08f089209dc0818457101902de245850f03da084a047c305051620c41b080b70c6e075409e8003011e1da2098c11d0afa06340c4820f005e09ec098817709161424109843d02a6200a098c449114e01c404c887b111604ec09e81310ec6075404782d70bc909ee2ce88148427122c287869d042509de224830505ca142c1a284ea848f09241d7410387ae120c0bd40f5848e01a4004802f041e15f408e818902ee06b40cb807b0eca03d4245850f0c8e13c41ca822f0932124426682c702be040c219844081eb208c1b0828b0256000c04781d503c20ff40af82ae811f1bc405e809501ea0db436085e307fe15a4047424780d200242ce88108463143c11886e683db133416381ed097108ce137889f0d760c7c12583a4842b041c34b816a8427143c245864703d313c41da82ca83cb120c23f883483bf11fc40b409f83aa04c40c486e708d20cac04f831707a213ba0dec47f0f1d06a624187aa8347026c12380a0834305041d5413f82820fd206dc65d0859027623f880a80f309cc001407189062062033c02b007306640b8400980721a24004807100721efc0338481033a01e2033c09d0012019c01c409d80e2002409a87bf013a1f243e387bd078e1e6204ec19d00710026038803901b6002203cc26f0f7a1e643e1826705d211da004c07101da01e404e807100721efc07687bd0f8e1f141b080090f82130c0ce846d0f32075418281a8801300243cc83d710b2037c04b409d807204fc01c807101da06743db87bf0f8e027406f87510f321f1413787bf0b8e0ea4156877b01fe1f0a06dc26f01da036a09fc64b03be15ec18883df0ae9027615982970bf204d405e8019013a0d9c19686b880f3117c3e3407180e21a2401c4067842619a42368193053206f41e4846280731ee40d180790f7e079403380390f6e07a43e08319042e21d409f826f0f921ef41c787c30be2220c23a403980ce00e40d087be80cf079401c87bf00ce08543db80df027e0c6404b87bd0103214c42c850f025e04b40ea81890caa0204234421583461f02033c079007207940d1826f00ce227a0f2c07904de15cc01c41a380f200e43df81e503461b8c20a826f0f921ef4225809706a621642d4845104f5079620a81db84de227a0d0c2770f9101e63dd803900f21b8c0ed87bf0f6e1f2413b87c108961bd443a8879027e045410a809710a6138c06780610cc61c3438487bd046606840f282e30606)))) (q (q (q (ReplayFast.packedGroup 6 0x6860a586a9087605aa0adc48b041a144401e412f82961aa421d81b881b7122c005c2a30a1e002c0ea865509720d7c260852b0a05002e097800b0ada0d7c1b880da82ab1b9c118868c82130e9c32c809f0f2d01de41f883d013e1e52028c1dd0b0900f60f484f6805b13140aa81d1091200c420b84cd07ba143c341816a804f143c245855b042604a2008c03d00f604240ed8011007a01ec0844011805a00f40088027025607bc0ad8076805b00f400881a107da00b40e1401184de22d4140801108920992008c01105020144026826904ee1d42134c8570b4e025c1bb826f007a107444f814b021a04ac14b82690afa08ac0c481c70c0621ea134c77b0f821f143e387c30a0a0504204818908520c042494051883a052c01e810d00a20a9c21d8268854f00f44098763054e112440a42a78a0a1a043de4011883a052c01e812b052e014413780310ba6004411587bc8023107408680070021009e01385c084d308ac13441ed841a14540cb8463051e11cc18b83ed07a2173a0edc03d04de04ac20e8297050906ee23f882e80a3014413788b4805b0fbc0164135829600c412e818b02d608340f64051807a01ec137812b0026107414b828500a104c623f882080a3014413782d7007a01ec0098051041e00bc08e81ef02ee04d43bb87a70f46112443b82e902620d4a09ac12b007a01ec009841d00a20a5c0a581db03de0a9c09a8553089212444188827105e10ec0dd8768826b00f403d8013083a04d402842a78296208c4108491087600c43b281bb10390a5e2448297054d04962f28124854f0d6c00a827a852f107414b4051807a01ec009841d021a014214bc35b0a3a13140e8855e850b227c0f2415b850a0fc4187851302b501de2c7817d006610740a58215038e01da142c41d052d014601e807b002609a4137803d00f6004c20e889f00a204ac03a87c10f8e1d440dd87c484d3107421d801502961aa40b5820d04de02f4001825305621a3c16e816e80a300f403d8013006210740a581c300a20adc142845306b21ae403d8013083a09740b58517041a173c134828e850b00f415382b7083a0a12028c03d00f6004c20e8031054e09bc2e981c300a2194c1aa835905561b3c17d42a784de122428e83a309890a3e0838468850b052c018825d02d608341d9831d0a2a13ca0e1c41d029600c42e482f10b1e00cc0e1817d04820e5c36d85ce8337066c41041bf837e1124225884685070c8c424403d8792043c01e826584ee1f0a12ec17d0bcd07be2e482ed083a052c15a822b07f61ae418341c3882a0aec14241bf907a111c42041b982d603e437841a18576194c22982b70d7101de20e81b8807b09bc01e810900ee0a0c09581a100ee163c0bb85c905c21eb427d87a8837306e42ef41a1802a068403a41b9855e06da09ac03101db052c115407784de01dc076826f026a0b5c3cc41358f460d343bb40ed8c022184076407784de01dc3d640ed8f7e0d343bd40778c021f2201ec05d00261074076803d00ee052c0df86a9087605ac09a85c90ba209742ab830f020e119a09ac41d037e10ec00a814b037208d420e81ef026906fe0958075037e0b342e4858f05c205dc0e184470467206c3b783a5105a06ec41b41c3846a070c27d809703cf205c414883505f21daa0e1c235038506fe0958075046a06e4223809703ce06ce4088823036620720dcc1bf104901de01e80ed00ba004c117841d025601d4246858680eb129c2628077036a108201ec0ed00ba004c03a803d051e04ac132836f083a052c02e81b90466111c04b837710a62164408876502da207214bc25d0ca60a241ac82b884bb0bc417682b90da100f6147803c837310740a585c90066163c0dc82ed05b20fec1d6868d071202840e381070482118a01ec41d00ba20b441285c90b1e0b8417882ed05e605dc0dc825d0f260b6414e82bd0ede050401e428f825609941b781ef037d08ce21d823283df107422481ee84671074354816b021a041c28d8463057e0dca0dfc44906de10742a9881a80eb017400981bf046610741378075095e1044003829680eb01d4140c2770f7d08ce0038824837f112402e8013025609941b7841d0af60c4c18084e5037d079e20e81ee81db017400980ed03cd01d62e480750b1d079e20e814b0062079c09ac22b0f7d03b607681a106de04d2115c107005e0a040ba822582fa082c0b54135888e107409a81ef8aa610741c78877021a1e1a076c0ed104a079e018841d0296041c2e4858f00660aec120830f08d1070e20e88250ede17242c7810d10ae0b840bb87930752131a076c44903420dbc20e855301d906861ad851d098a070c0e88159887208ac05c40ed826a206a04fc47f063101de0e88390803f0b3400f403182b20c42009c79b013e00c43e980070faa004c03b827101da079c003804d0fa21edc3aa87d7023a11341548177044a1df203bc11300260c0c0f78007009a1f443aa81a70efa01dc2d2837503421f5c0f784130b0e11e43e887df0a621f620f7c007059d044e00387d480ef1f7c3e8834f0ef9004e01887d300d21f5400980690792013408987d10f6e1d543ed877d023a01dc1a882e702ee0c6a089c44d0f6d042613b87b6802700c43e9811300261f7c22582a70cc60c04030838f034e0d4c2d888a106be0d241f482e70fa1004e08982cd059d) (ReplayFast.packedGroup 6 0x3bc230403d80b6027409386a1001603b402081fd037e028403b834b056e00f202dc09d024e04ec0a5803f0016004402d8093045600c40fe80a10696018c1d280cb0b25018e008800b012e15fc03181b3054603441c140938252049c017814b00160acc115803103fe02e41a58071074a0fe41b0866080e315fc03e83da80b70274093813b0d4200fc0058011091a03b412c803103fe07f40f980a103460fbc1bd80eb0082092c2348189009e21ec02d82e30505010604e8070807f00fc020802b116a10340d08195008f05d411d812e808300fc0058011012600de20680bd000600bc01b80a1008e0ac41bd83ef0aca1b1a01bc40d000600bc05e8037023e04840208239043e05ba049c03f0296068404986a1017a077435880f30155024e01f81a1017a07740558253047e1acc092811b0471023621d81a1029600bc028824904861bc201fc03f01ca0aac01586a1024e052c04682af0bd2062c0ba823f012502360a581270d420374043c02b03160142039c02b00e601b4196808c80a305d41128170807f002c008812b01ca00fc205841b082e014404380cd01b6096c063868681ef02fc35840cd84c20604343408784b2097c05f82110bba1ac2028c02f019a0144130817d010d03360ec80bf01421aac0d1405182c6048c0c0824100a205aa01fc0e5001600fc040812b001604a401c81270276052c0088071045606fc01881fd0142068c1a583ff04961a342328189025a15c4299827d01970d9c151844b070501c60a58129024e1a8400880ed03fa07cc050809b03460ef41ff838503560334327403f8256002c0728039019600fc3508127055e17a42e8814b00e1032e095800b01ca04a401c81270276004406580f7006207f40d1887b07fe092c0c4868d08c903de06581270276002c2f480d9841600bc43d80cf0312075407980d901a60e2c12740cb824e04ec00880f703fa07cc050809b034621ec1c281890196163207bc127027617a410586a50b1903960e881c7039a01a40728121010e00bc17a40e580d2071c0e6822b03a20bd206dc107042205ac0be816e807f00fc3de40c7820e146c147855d08c500fe01f80af82a61efa04ec1cd038e08aa040c7c9088e1f0a01fc3530a6600fa038c7bd051e0c040bd875080c71db415286ea8073074426284a70836121c1468038807f1d3c3d483bb0f4100e60db827b03fe1622016c34d1011009e0d2802901e21b2c072839d079e1b1c07b400b805a00e40058459082e009a005c02d00720044005841b013a105c20d803f03ca19e40dd81bd05d6071418083c4807f001c0ef4039807200b420b841b0016004404e81df0cf204c4026818d0dbe13d40a0803f034e06f201fc2a9075615242df4039805a106c0058039007e00dc1518407026202dc0de403f882e106c33c4039805a106c0058011013900b60058479005a09cc086814b00660a1425384c502fa0e6c1578214805b002c23c8039007e129c262814b00c600b42878155032e041c1ec81f30971018e23c858700e100fe01c800b03ca0cac0ef4039821a002c008803f029600e425384c502fa04ec04080af00c6031c24180db0f21031e1518407016f0d1c2cd40638906018c41540af80c616ea040c4790ce212bc0af850f000208540f980b6807300fc0058479002202740988679054606f42df858b10b2214c1bb803902da1b7a031c40701b6020440e878b0b161694173827f067a135201fc28b001600c40a58135007e07440f685e8807f079412e815b02d500f63bc80a90f5d00e60a581a1041a145401e400b80d2002c1388039089e00fa027c2650f4d00fe13888a305e900e6005827100220d94001402783061abc02a852502ca041c1f780c7060e19ec0e3856f06f6048c09980ae801701a4140800b0056009c20d841700c6060c01c4027821a04d40138063094e07440bb804f0f0e20541738449007e085a027c01103721e343668827038a0a8c3e18301009e14ba0dcc44905ca15e410b803f0f15018e0138063102a0a7c40b406380c61a143e14063889215e4414809f0f15009e408881d103e1e2417581c500c60c041b0882303321af2005c281004e105c00581b904621e820dcc417027e060c08e87bd004a060c0b88189023a1494182850b104e0c9410a867b037104fe0ed813f102a1ba4413400b882e106c2058811103a208415186f306be0d84411800b0a1e0b2c202813b028210bc18383870a0e1d92013c281021a00440138489094e13140be813b054e0ae4408881d103e1e24031800b06c2208a153c14b00620a9a013c10d00220ad401382b9827e205441387a70f1a1b34374413f88920adc09f87a0856f054c1b58786804f0434408881d103e1e2403183610f7e208c1078026856b052c018825d054f07b40b5428180220a0403488048503004414082a70f3d0aae20688b4854f004434287ba85030a040c1811d0f750a064018305101211242aa844484d31efc1b5877a84cb1ea414f87a284631e9c09fc5790f49016e151805b0f1e04fc3b5405b85460d44379805b06c21db20f7c007100907a60c88804801b200c3cf8761001a201a0edc2e505ce1e32023c0bd008e028404d83bd0869070e33d816a80cb21341b38065109506e6182843708621d4a06ec1fd03b206e203fc09710a60d4c2cc80dd00fe1bb20dcc6d7055d)) (q (ReplayFast.packedGroup 6 0x6c02785fb064a016c01080c3012200dc33b804c809f0664041800110c601ac036404d85fe0944137840f04e2143c19a85ef097100de041808705fe094401b85e30162013c04681e0806f000407d86e100dd006e009801b007a02f403b823504e209cc0298059006e2044412854d0f7e1bd414e86c510ea045c00e403784de09c402b803d04e209cc42b807f0b4e013419f803680b300f41388273103201fc411405790060f1c407405384de09c413987a30f421e7c3d680d10f55013e06181ea8033021c05e804f00a6015c36985e103e60064044816080af021c13885e30d82006405080890ce5014e04a83cb0d8d013e05e826f04e208a400e83ef06fa0e042b482368037021c137840f04e2006c12b825904b6077402781d3012a1bc41b1824d097213340b08228809f006c0ee804f010e006c12c825b00a60584137840f04e2103402c805709510166043801b04b2096c0b081dd04de103c13886ab0451014e00d825700ee014c0a782c5050d014e00d81dd009f09bc20780bd0142026c35580e88037013c05180a5009e006c0b5822700a5006e00d800103b2030c058835f02e207e400e829d02ee0162045c03d0a3d01660e080770026046401e82710ace21d442c821705221a7a029c0bd04de0004139825f039e039c22d805301160162052c0bd073e05ac0ec80930405028e05180a504de09cc05e8569033e1654045c08b014f0ee417b40a5809e021c1378271014a029c0ec80bd02c208dc1f78336814f103c05985db097d029602780ac8147013c05180a5014e02b61b4836301fa02f4043826f04e20cdc05581d902c1029e20780bd046e02b41f783e1085d02960518177009e01dc043826f081e09c40008273015e05ac0b0822d0442034c1ea80d7073a0fdc1648337014a029c25d40af84de01dc1b7840f04e20764061809309760d8c19b813b007a086400940a3809e09bc2078271014605ac0ec80c3012612ec13a80ab06c603f404e83368147013c03b808704de103c138840d04be089c0b085a100af0dfc114404f8112013c0da8142809f006c0008170803709bc0008273009e02240d681af0036015c02983c1065e0bda027c04f04e605ac0d48008809f09bc207827103b2030c04984b90976013c22e8363013a09b419b409d83f21b1204bc03d10f5024e137827103fe080426984d1066d02460ff820105fd00e6000818b030a00e40b94021804207d40f982fe804308ec131816b04420082046c001048609140364087881a042c1ca4085807a0d4a040c4c503a20d6c14481590a3901de005807b002501d618f880e80e3097c07b4065831e02d40b581d7016a051c09b4063872a1ee2023c0bb0a8a137201ec069007a011c03880630fee011c01e806500e314340c9818f02d219fc09c805b02d606040b740658892018c3fd404780c60e5402383950fee018e01e800b00f60b7c3ea404d809a206a02dc2070641013e0ec829a808f11243fd4015802a01d2020c07b0d3d00e61118020806f112c1694033855202dc1b5403182ae0722013c803003e1d82010c0210cf9003e0148209045a1b2a006c4850f25002e0058011001a00c4008800f001a02343dd400d804e1034156802700160044007810f001a1a54349880f069a07a2006c027082e002c008800f075e043c34a8693101e00e404c8353069a0f94445859903de0032013c10d006e002c019800b006e01a401340378022003c01b87ba8073203c2238808806f00bc453800b0022003c0648805101e1e7c23e88028063103445a8036801f003c005812b045e00c411a803906dd00c600781a7006100fe0178062806300c4034804104d100c62ce800f801604ac007823506de074420d84a700720a340a585b5018e0682007c00f055604340a58031001e00ac01f818b009e011c0d0404f801e002c0188033829600fc015823d02fa00ca01fc1c7055e049a019c18b02d603e40394031801e00c41e1818301c602140a585b3084500c600782ab001e052c018843b010d00c6007800b0062009e0a5802701e201cc04381670b6d00c60c8800f8062103415680310016004401b800f0062105c00580330f7a016c2fe813f0f7d00ce0078031082e106c01f800b006601c404981cd024208f2007c02f00fa003c0c1819f0b2a05c402a81b103860242007c031082e002c087801100ee020402781bf06a6042400780370ec5013e0408077006200fc0058011006e105c20d800b009e04fc0cd8065001e1d92040c0770062002c0088081006e024e01884170836002c3b18813102a206c1948816810300c40178417083600fc0058011006e01c603883f9074a08cc22a8447105d01c604b807106a2079a03ec02f030208140b94077805e071c0e68063820e0142018c03100d21ef402d8041801600f6171881f088e2092018c08d0296002c0088031007a1a8409480410f7a016c17187be80b702bc3cc40418d620304020864f04aa09ac18783270145010601985ff0146199c1d083f107a21ab201ec031007e00f43de81d10016013c05783a507f211541df403d80621ef4019800b010201f43a84031801600bc04e81270276016c01e8031037e21ec06780d9031207542f481fd01361b540ba40318252049c0da86a1005e002c00882b301da00c40ff81fd0172026c1ab83bd06120bf416d855707e2) (ReplayFast.packedGroup 5 0x5bc02d85cb052a0fc4457401d80ca003a00cc00f002a063c0e38442802b0e54007c7b9003201a43fb800f06020c14345879c801f003c00a87b9003201a43fb80230f9a014402282e7009e0a7400e87f902ba141c2d1806f027621d42c1400f801e1d7400a8013003201a43fb879d060a1ee401180ff0ff5003e00a87cd002a1ee401e8069001e03c401785fb0332019c348820b00e6139c05d832505320c540b580d50ac2000c2ec839d081e0ec42f94015802a00f420d87b9003201a43fb810d00521e7403e803f00621e0c3f98039008612144004043807a106c08680290f3a011c3c14029807a106c08687b9005e0664033804302fa00c40144015802a00f63dc803d04de1ff423f8023116a1e74023c01900d21fdc13387fa807b1fcc03487f700461ff400c803d00be0e3c400811d041e084c3ff400f8afa04740d6810f001e011c0c3405184ee1fca00cc0830fe9005600c8014808f043c00b80628073017403b82e700ae169442c8305007210943af833b068a01b2014c029008d010e028802f00850196032839480bf11fc02f40838b3a1ee2021c18101bd007e3ea8755003e1f4a019c0330ef9008e00b878280030004001401788de02240438017061a038c01185690d8a020c0bf818502d607c40e586d700860bbc1ae40838ad20c342ca8083014d022604380bf01120814192816a811302fc04383b70cda05aa043c20b011d020e0cf83330b2901be017817102e60814083403d86a201ba019c03d0065020601e809e80bf00f402f407f807a0daa037c03d0d6901b601e80a880d700f42bf4059807a051202bc03d0aa1014e01e86f4809f00f4082404d807a1352022c03d0089012e01e854c809300f431a403b807a14da01cc03d09d500de01e8098806b00f410b4021807a215a00ec03d05a1006e00082ac8033105c14b8080802f000416b400590c20006206810d0002030c00280190002008400e826f0d8a15a40e5838107620d72002c01b010e005c13980050b7a1fda010c0010186027400c4005803200040f18017006a001406286130d8a15a407181fb00761854321864506f2087407040198036021c3dc4001810e006c3dc81a9000205ac044817f033d0006000820b048e05d200bc001002e14941928214802f00dc0618021002609bc01c81f303ee07c400e80170d8a0064024809b083e0b0c1de804b06ba123c026804f022218c40808610809f1834080861c809b183c08086248073030c12c8271016202ac1b686d306f615a407e4037881e0764049866a804300dc0618020806f000401c830b01e9008600d808700020bfc01b84e101ea076436b87b88037))) (q (q (ReplayFast.packedGroup 4 0x4005801308f219bc21e84b100661f5a010c01f002a0004010807b0046001c1da4023800204f401a809710ea062408a81770d5e1efc40f801700b21e22010c01f002a00040058112803f0a9400f806b003e0a941a288c6803f0d04152833b0115003e1758179001e17aa00ec2e7029201fa00ac001002200544018787003e00bc03c800100161f4c000807b004600842d38811003a206a011c0410001007e000800b072500761c7804c80330644015801d0032115c4024019803a0064015800b003e008c22b8074804b002c3aa807b0edd008e26f821b060200ac0cc82a108d1007e00e802b08ae009a00ec191003a002c00b8008803b064400c801d0eca008c3a6801f05ce01843b8402380161d5403d8024803b064400c800b003a008c0048685004b120c068807f0f25008e011801f801601ec00f402390360d0c3c3401d9022120c1b08049025602140258599053a0a4c18087bf103a02f405d815d04a6078436b401983221db40158457101a00140058019090a20e403d87dc8033208c03f8790802b005c3de400f895600ea000c015001e063c00c80250002060c0ce84d901ce00740e382c0803b00540c1800f024601540a34019801e005400c80b504f100662cf800f002a00640a68071003a095c0c08689001e00540c781930806) (ReplayFast.packedGroup 3 0xe641da8005003a0032003c001000600ac01b8339000e0644005801d0012003c00b874a801f000400e807b000a009a003c00300ce17ec1108191000e000400c800b0eca20740028789030e207c08180811041000e00a800100f601a4412805310ea1efc00d802f00061e242b0840f001e2084040881e801f000403d83b5103e01b41a5800e8037006c00b8750802b001c00a800100f6000400e80210046006c3bb4023803a11f400d87928043009423e874e800f001c1178765003a069c3a5401f803e0054010801d034e0004011807b004f1e4c0a8878c8047008c00f80150002002c00984b100fe1df2011c01f002a)) (q (ReplayFast.packedGroup 1 0xc00080110f7600bc00b807900061e14000807b101e00b44024003803e0004005800300261d540c880050faa00743be4003800201ec0018191000e) (ReplayFast.packedGroup 0 0x6000400580110fa2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16250 : (runProg 6 (evenMask 217) (s16250,get4 s16250 0) p16250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h85 h89 h105 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s16250 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7587 u25 25) u89 89),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1458 96),(R u112 Z2482 112),Z3880⟩,⟨Z379,Z1749,(R u49 Z2904 49),Z5480⟩,⟨(R u48 (R u32 Z793 32) 48),Z1977,Z3191,Z6148⟩,⟨(R u85 Z1126 85),(R u112 Z2279 112),Z3615,Z6956⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7709 u25 25) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1547 96),Z2645,Z4332⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z1820,Z2991,Z5748⟩,⟨Z927,(R u48 Z2047 48),(R u48 (R u32 Z3274 32) 48),(R (R Z6496 u25 25) u89 89)⟩,⟨(R u32 Z1203 32),(R Z2344 u105 105),Z3660,(R (R Z7119 u25 25) u89 89)⟩⟩,⟨⟨⟨Z275,Z7775,Z275,Z275⟩,(R u96 Z1602 96),(R Z2678 u115 115),Z4620⟩,⟨(R u75 (R u74 Z595 74) 75),Z1863,Z3052,Z5849⟩,⟨Z999,(R u41 (R u9 Z2093 9) 41),Z3352,(R Z6656 u118 118)⟩,⟨Z1307,(R u112 Z2389 112),Z3764,(R (R (R Z7438 u13 13) u25 25) u89 89)⟩⟩,⟨⟨Z309,(R u96 Z1649 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5192⟩,⟨(R Z697 u10 10),Z1924,Z3108,Z5996⟩,⟨Z1037,(R u41 Z2203 41),Z3456,(R (R Z6829 u25 25) u89 89)⟩,⟨(R Z1408 u89 89),(R u112 Z2437 112),Z3829,Z7525⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z7692 u25 25) u89 89) u118 118),Z159,Z159⟩,Z1502,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4012⟩,⟨Z391,(R Z1763 u66 66),(R u113 Z2924 113),Z5597⟩,⟨(R u112 (R u96 Z819 96) 112),(R u119 Z2006 119),(R Z3210 u118 118),(R (R (R Z6305 u13 13) u25 25) u89 89)⟩,⟨Z1148,(R u112 Z2286 112),Z3632,(R (R Z6984 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7720 u25 25) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1557 96),(R (R Z2650 u50 50) u51 51),Z4384⟩,⟨(R u75 Z548 75),Z1834,Z2996,Z5760⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2061 112),(R u112 (R u96 Z3309 96) 112),(R (R (R Z6516 u25 25) u89 89) u118 118)⟩,⟨(R u32 Z1219 32),(R u48 Z2352 48),Z3668,(R (R Z7125 u25 25) u89 89)⟩⟩,⟨⟨⟨Z283,(R Z7803 u118 118),Z283,Z283⟩,(R u96 Z1606 96),(R u49 Z2687 49),Z4732⟩,⟨Z646,Z1869,Z3077,Z5864⟩,⟨Z1017,(R u41 (R Z2104 u33 33) 41),Z3373,(R Z6684 u118 118)⟩,⟨Z1348,(R u48 Z2407 48),Z3771,(R (R (R Z7443 u13 13) u25 25) u89 89)⟩⟩,⟨⟨Z330,(R u96 Z1656 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5368⟩,⟨(R u74 Z715 74),Z1934,Z3117,Z6024⟩,⟨(R u85 Z1071 85),(R u75 Z2234 75),Z3491,(R (R (R Z6834 u25 25) u89 89) u118 118)⟩,⟨(R u32 Z1424 32),(R u48 Z2465 48),Z3854,(R Z7541 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z7697 u25 25) u89 89),Z185,Z185⟩,(R Z1515 u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z4072⟩,⟨Z404,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2958,Z5671⟩,⟨Z894,Z2018,Z3250,(R Z6320 u13 13)⟩,⟨(R u85 Z1186 85),Z2329,Z3641,(R (R Z6990 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z7725 u25 25) u89 89) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1561 96),Z2668,Z4460⟩,⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z1847,Z3009,Z5788⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2070 112),Z3326,Z6548⟩,⟨(R u96 Z1235 96),(R u112 Z2375 112),Z3704,(R Z7147 u118 118)⟩⟩,⟨⟨Z293,(R u32 Z1628 32),Z2749,Z4903⟩,⟨Z659,(R (R Z1894 u5 5) u33 33),Z3087,Z5870⟩,⟨Z1025,(R u41 Z2144 41),Z3393,(R (R (R Z6782 u13 13) u25 25) u89 89)⟩,⟨(R u74 Z1353 74),(R u112 Z2429 112),Z3794,(R (R Z7512 u25 25) u89 89)⟩⟩,⟨⟨(R Z349 u67 67),(R u113 (R u65 Z1701 65) 113),Z2866,Z5389⟩,⟨(R u75 Z761 75),Z1955,(R Z3153 u117 117),(R (R Z6060 u25 25) u89 89)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R u48 Z2248 48),Z3505,Z6855⟩,⟨(R u96 Z1440 96),(R u112 Z2474 112),Z3861,Z7565⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7703 u25 25) u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1533 32),(R u113 Z2556 113),Z4276⟩,⟨(R u74 Z504 74),(R (R Z1815 u67 67) u115 115),Z2982,Z5706⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u48 Z2032 48),(R u119 Z3254 119),(R Z6348 u13 13)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z2336,Z3649,(R (R (R Z7071 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨Z262,(R (R Z7732 u25 25) u89 89),Z262,Z262⟩,(R u32 Z1582 32),Z2674,Z4564⟩,⟨(R Z590 u11 11),Z1857,(R Z3047 u115 115),Z5813⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u41 Z2084 41),Z3335,Z6580⟩,⟨(R u96 Z1242 96),(R u112 Z2385 112),Z3759,(R (R (R Z7412 u13 13) u25 25) u89 89)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1644 96),(R Z2757 u50 50),Z5056⟩,⟨(R Z670 u73 73),Z1906,Z3101,(R Z5934 u118 118)⟩,⟨Z1030,(R u74 Z2180 74),Z3436,Z6797⟩,⟨(R u75 Z1396 75),(R u112 Z2433 112),Z3813,(R (R (R Z7517 u25 25) u89 89) u118 118)⟩⟩,⟨⟨Z356,(R (R Z1733 u33 33) u50 50),Z2893,Z5417⟩,⟨(R u75 Z767 75),(R Z1973 u118 118),Z3158,(R Z6084 u118 118)⟩,⟨Z1114,(R u48 Z2261 48),Z3528,Z6892⟩,⟨(R u96 Z1450 96),(R u112 Z2478 112),Z3868,(R (R Z7582 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R Z7688 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,Z1463,(R u112 Z2484 112),Z3881⟩,⟨Z380,Z1750,(R u49 (R u41 Z2907 41) 49),Z5505⟩,⟨(R u48 (R u32 Z796 32) 48),Z1988,(R Z3206 u118 118),Z6160⟩,⟨(R u85 Z1127 85),(R u112 Z2280 112),Z3616,(R (R Z6960 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7710 u25 25) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1548 96),Z2646,Z4344⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z1821,Z2993,Z5750⟩,⟨(R (R Z930 u66 66) u81 81),(R u48 Z2048 48),(R u48 (R u32 Z3283 32) 48),(R (R Z6500 u25 25) u89 89)⟩,⟨(R u32 Z1215 32),Z2345,Z3661,(R (R Z7120 u25 25) u89 89)⟩⟩,⟨⟨⟨Z276,(R Z7782 u118 118),Z276,Z276⟩,(R u96 Z1603 96),(R Z2679 u115 115),Z4700⟩,⟨(R u75 Z599 75),Z1864,Z3054,Z5852⟩,⟨Z1005,(R u41 (R u9 Z2096 9) 41),Z3357,Z6664⟩,⟨(R Z1329 u25 25),(R u112 Z2390 112),Z3765,(R (R (R (R Z7439 u13 13) u25 25) u89 89) u118 118)⟩⟩,⟨⟨Z310,(R u96 Z1651 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5309⟩,⟨(R u74 Z702 74),Z1925,Z3109,Z6008⟩,⟨Z1040,(R u75 Z2225 75),Z3462,(R (R Z6830 u25 25) u89 89)⟩,⟨Z1413,(R u48 Z2457 48),Z3830,Z7533⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7694 u25 25) u89 89),Z160,Z160⟩,(R u85 Z1506 85),(R u113 Z2508 113),Z4016⟩,⟨Z392,Z1765,(R u113 Z2930 113),Z5624⟩,⟨(R u112 (R u96 Z822 96) 112),Z2007,(R Z3232 u55 55),(R (R (R Z6306 u13 13) u25 25) u89 89)⟩,⟨(R u85 Z1177 85),(R u112 Z2287 112),Z3633,(R (R Z6986 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R (R Z7721 u25 25) u89 89),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,(R u96 Z1558 96),(R (R Z2651 u50 50) u51 51),Z4432⟩,⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z1843,Z2997,Z5778⟩,⟨Z936,(R u112 Z2064 112),(R u112 (R u96 Z3310 96) 112),(R (R Z6528 u25 25) u89 89)⟩,⟨(R u32 Z1221 32),(R u48 Z2359 48),Z3670,(R (R Z7126 u25 25) u89 89)⟩⟩,⟨⟨⟨Z287,Z7805,Z287,Z287⟩,(R u96 Z1607 96),(R u49 Z2698 49),Z4848⟩,⟨Z647,Z1870,Z3078,Z5866⟩,⟨Z1018,Z2136,Z3375,(R (R Z6720 u25 25) u89 89)⟩,⟨(R u74 Z1349 74),(R u48 Z2408 48),Z3773,(R (R Z7482 u13 13) u118 118)⟩⟩,⟨⟨Z346,(R u96 Z1657 96),Z2840,Z5371⟩,⟨Z721,Z1943,Z3121,(R Z6044 u13 13)⟩,⟨(R u85 Z1082 85),(R u75 Z2235 75),Z3496,(R (R Z6836 u25 25) u89 89)⟩,⟨(R u32 Z1426 32),(R u48 Z2471 48),Z3855,Z7545⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z7699 u25 25) u89 89),Z186,Z186⟩,(R u32 Z1522 32),(R u113 Z2550 113),Z4104⟩,⟨Z405,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2959,Z5679⟩,⟨(R (R Z905 u17 17) u50 50),(R u119 Z2020 119),(R u119 Z3251 119),(R Z6328 u13 13)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z2330,Z3642,(R (R Z6991 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R (R (R Z7726 u25 25) u89 89) u118 118),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,(R u32 Z1577 32),Z2669,Z4468⟩,⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z1848,(R Z3023 u51 51),Z5801⟩,⟨Z967,(R u112 Z2071 112),Z3328,(R Z6552 u118 118)⟩,⟨(R u96 Z1236 96),(R u112 Z2376 112),Z3708,Z7151⟩⟩,⟨⟨(R Z294 u66 66),(R u32 Z1629 32),Z2750,Z5001⟩,⟨(R Z665 u73 73),(R (R Z1896 u5 5) u33 33),Z3088,Z5871⟩,⟨Z1027,(R Z2162 u10 10),Z3394,(R (R Z6788 u13 13) u118 118)⟩,⟨(R Z1355 u89 89),(R u112 Z2430 112),Z3799,(R (R Z7513 u25 25) u89 89)⟩⟩,⟨⟨(R Z352 u67 67),(R u113 (R u65 Z1704 65) 113),(R u119 Z2872 119),Z5410⟩,⟨(R u75 Z762 75),Z1957,(R Z3155 u117 117),Z6062⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R u48 Z2253 48),Z3506,Z6857⟩,⟨(R u96 Z1444 96),(R u112 Z2475 112),Z3862,(R (R Z7578 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7704 u25 25) u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1534 32),(R u113 Z2557 113),Z4288⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z1817 u67 67) u115 115),Z2983,Z5707⟩,⟨Z920,(R u48 Z2041 48),(R u119 Z3255 119),Z6380⟩,⟨(R u119 Z1192 119),Z2341,Z3651,(R (R Z7084 u25 25) u89 89)⟩⟩,⟨⟨⟨Z263,Z7758,Z263,Z263⟩,(R u96 Z1599 96),(R Z2675 u115 115),Z4568⟩,⟨(R Z591 u10 10),Z1858,(R Z3049 u115 115),Z5815⟩,⟨Z989,(R u41 (R u9 Z2087 9) 41),Z3337,(R Z6584 u118 118)⟩,⟨(R u96 Z1244 96),(R u112 Z2386 112),Z3761,(R (R (R Z7434 u13 13) u25 25) u89 89)⟩⟩,⟨⟨(R Z299 u66 66),(R u96 Z1645 96),(R Z2759 u50 50),Z5137⟩,⟨Z671,(R Z1920 u117 117),Z3103,Z5942⟩,⟨Z1031,(R u74 Z2182 74),Z3437,Z6800⟩,⟨(R u75 Z1403 75),(R u112 Z2434 112),Z3823,(R (R Z7519 u25 25) u89 89)⟩⟩,⟨⟨Z357,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u49 Z2895 49),Z5453⟩,⟨(R u75 Z768 75),(R Z1974 u118 118),Z3163,Z6092⟩,⟨Z1121,(R u112 Z2269 112),Z3564,(R (R (R Z6935 u13 13) u25 25) u89 89)⟩,⟨(R u96 Z1452 96),(R u112 Z2479 112),Z3874,(R (R (R Z7583 u25 25) u89 89) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R (R Z7689 u25 25) u89 89),Z141,Z141⟩,(R u85 Z1500 85),(R u112 Z2487 112),Z3885⟩,⟨Z382,(R Z1761 u66 66),(R u49 (R u41 Z2910 41) 49),Z5508⟩,⟨(R u48 (R u32 Z797 32) 48),Z1990,Z3207,Z6164⟩,⟨(R u85 Z1129 85),(R u112 Z2281 112),Z3619,(R (R Z6982 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R (R Z7711 u25 25) u89 89),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,(R u96 Z1549 96),Z2647,Z4360⟩,⟨(R u75 Z544 75),Z1822,Z2994,Z5751⟩,⟨(R (R Z932 u66 66) u81 81),(R u48 Z2050 48),(R u112 (R u96 Z3300 96) 112),(R (R Z6504 u25 25) u89 89)⟩,⟨(R u32 Z1216 32),(R u48 Z2349 48),Z3663,(R (R Z7122 u25 25) u89 89)⟩⟩,⟨⟨⟨Z277,Z7784,Z277,Z277⟩,(R u96 Z1604 96),Z2680,Z4704⟩,⟨(R u74 Z605 74),Z1865,Z3074,Z5859⟩,⟨Z1015,(R u41 (R u9 Z2099 9) 41),Z3359,Z6668⟩,⟨(R Z1333 u10 10),Z2401,Z3767,(R (R (R Z7441 u13 13) u25 25) u89 89)⟩⟩,⟨⟨Z328,(R u96 Z1652 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5312⟩,⟨(R u74 Z704 74),Z1930,Z3111,(R Z6012 u118 118)⟩,⟨Z1041,Z2232,Z3488,(R (R Z6831 u25 25) u89 89)⟩,⟨(R u32 Z1414 32),(R u48 Z2461 48),Z3831,(R Z7534 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7695 u25 25) u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u85 Z1507 85),(R u113 Z2509 113),Z4060⟩,⟨Z401,Z1770,(R (R Z2942 u89 89) u105 105),Z5649⟩,⟨(R u112 (R u96 Z823 96) 112),(R u119 Z2015 119),Z3234,(R (R (R Z6307 u13 13) u25 25) u89 89)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z2295,Z3635,(R (R (R Z6987 u25 25) u89 89) u118 118)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7722 u25 25) u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1559 96),(R (R Z2652 u50 50) u51 51),Z4436⟩,⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z1844,Z2998,Z5785⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2065 112),Z3318,(R (R Z6532 u25 25) u89 89)⟩,⟨(R u96 Z1229 96),(R u48 Z2360 48),Z3684,(R (R Z7127 u25 25) u89 89)⟩⟩,⟨⟨⟨Z288,Z7806,Z288,Z288⟩,(R u96 Z1608 96),Z2736,Z4875⟩,⟨Z648,Z1871,Z3080,Z5867⟩,⟨Z1019,(R u41 Z2138 41),Z3378,Z6722⟩,⟨(R u74 Z1350 74),(R u48 Z2411 48),Z3774,(R (R Z7490 u25 25) u89 89)⟩⟩,⟨⟨(R Z347 u67 67),(R u96 Z1658 96),(R Z2862 u55 55),Z5372⟩,⟨(R (R Z746 u11 11) u13 13),Z1951,Z3141,Z6046⟩,⟨(R u85 (R Z1089 u81 81) 85),(R Z2236 u105 105),Z3498,(R (R Z6837 u25 25) u89 89)⟩,⟨(R u32 Z1431 32),(R u112 Z2472 112),Z3859,(R Z7560 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z7700 u25 25) u89 89) u118 118),Z187,Z187⟩,(R u32 Z1530 32),(R u113 Z2551 113),Z4172⟩,⟨(R u74 Z498 74),Z1796,Z2962,Z5692⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u119 Z2023 119),(R u119 Z3252 119),(R (R Z6332 u13 13) u118 118)⟩,⟨(R u85 Z1188 85),Z2331,Z3644,Z7001⟩⟩,⟨⟨⟨Z247,(R (R Z7730 u25 25) u89 89),Z247,Z247⟩,(R u32 Z1578 32),Z2670,Z4512⟩,⟨Z565,Z1854,Z3044,Z5807⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2073 112),Z3331,Z6560⟩,⟨(R u96 Z1238 96),(R u112 Z2377 112),Z3756,(R Z7166 u118 118)⟩⟩,⟨⟨(R Z295 u66 66),(R u32 Z1642 32),Z2754,Z5028⟩,⟨(R Z666 u73 73),(R (R Z1897 u5 5) u33 33),Z3094,Z5872⟩,⟨Z1028,(R u74 Z2177 74),Z3433,(R (R Z6795 u25 25) u89 89)⟩,⟨Z1360,(R u112 Z2431 112),Z3810,(R (R Z7514 u25 25) u89 89)⟩⟩,⟨⟨Z353,Z1712,(R u119 Z2876 119),Z5411⟩,⟨(R u75 Z763 75),Z1959,(R Z3156 u117 117),Z6064⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R u48 Z2254 48),Z3512,Z6873⟩,⟨(R u96 Z1445 96),(R u112 Z2476 112),Z3863,(R (R Z7579 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7706 u25 25) u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1535 32),(R u113 Z2558 113),Z4304⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z1818,Z2984,Z5743⟩,⟨Z922,(R u48 Z2044 48),Z3260,(R (R Z6408 u25 25) u89 89)⟩,⟨(R u119 Z1193 119),(R Z2342 u105 105),Z3656,(R (R Z7096 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7771 u118 118),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1600 96),(R Z2676 u115 115),Z4588⟩,⟨(R u75 (R u74 Z593 74) 75),Z1859,(R Z3050 u115 115),Z5816⟩,⟨Z992,(R u41 Z2089 41),Z3339,Z6592⟩,⟨(R u96 Z1245 96),(R u112 Z2387 112),Z3762,(R (R (R Z7435 u13 13) u25 25) u89 89)⟩⟩,⟨⟨Z300,(R u96 Z1647 96),(R u119 Z2822 119),Z5164⟩,⟨(R (R Z693 u10 10) u13 13),(R Z1922 u117 117),Z3104,Z5956⟩,⟨Z1034,(R Z2183 u105 105),Z3452,(R (R Z6807 u25 25) u89 89)⟩,⟨(R u75 Z1405 75),(R u112 Z2435 112),Z3827,(R (R Z7520 u25 25) u89 89)⟩⟩,⟨⟨Z359,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u49 Z2898 49),Z5476⟩,⟨Z774,(R Z1975 u118 118),Z3181,Z6096⟩,⟨(R u85 Z1122 85),(R u112 Z2273 112),Z3566,(R (R Z6948 u25 25) u89 89)⟩,⟨(R u96 Z1456 96),(R u112 Z2480 112),Z3875,(R (R Z7585 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R (R Z7691 u25 25) u89 89),Z158,Z158⟩,(R u85 Z1501 85),(R u49 Z2499 49),Z3984⟩,⟨Z386,(R Z1762 u66 66),(R u113 Z2921 113),Z5586⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2001 u55 55),(R Z3208 u118 118),(R Z6296 u13 13)⟩,⟨(R Z1147 u118 118),(R u112 Z2285 112),Z3620,(R (R Z6983 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7718 u25 25) u89 89) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1556 96),Z2648,Z4368⟩,⟨(R u75 Z545 75),Z1828,Z2995,Z5752⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2058 112),(R u112 (R u96 Z3306 96) 112),(R (R Z6512 u25 25) u89 89)⟩,⟨(R u32 Z1218 32),(R u48 Z2350 48),Z3665,(R (R (R Z7123 u25 25) u89 89) u118 118)⟩⟩,⟨⟨⟨Z281,(R Z7790 u118 118),Z281,Z281⟩,(R u96 Z1605 96),(R u49 Z2686 49),Z4720⟩,⟨(R u74 Z607 74),Z1866,Z3075,Z5862⟩,⟨Z1016,(R u41 (R u9 Z2102 9) 41),Z3372,(R Z6680 u118 118)⟩,⟨(R u74 Z1347 74),(R u48 Z2402 48),Z3769,(R (R (R Z7442 u13 13) u25 25) u89 89)⟩⟩,⟨⟨Z329,(R u96 Z1654 96),(R u119 (R Z2838 u115 115) 119),Z5362⟩,⟨(R u74 Z714 74),Z1931,Z3115,Z6020⟩,⟨(R u85 Z1070 85),(R u75 Z2233 75),Z3489,(R (R Z6833 u25 25) u89 89)⟩,⟨(R u32 Z1420 32),(R u48 Z2462 48),Z3832,Z7536⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7696 u25 25) u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u85 Z1512 85),(R u113 Z2518 113),Z4064⟩,⟨Z403,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2946,Z5652⟩,⟨Z883,(R u119 Z2017 119),(R u119 Z3248 119),(R (R (R Z6308 u13 13) u25 25) u89 89)⟩,⟨(R u119 Z1181 119),(R u41 Z2312 41),Z3639,(R (R Z6989 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,(R u96 Z1560 96),Z2665,Z4444⟩,⟨(R u75 (R Z561 u73 73) 75),Z1846,Z2999,Z5787⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2067 112),Z3320,Z6536⟩,⟨(R u96 Z1232 96),(R u48 Z2364 48),Z3703,(R Z7140 u118 118)⟩⟩,⟨⟨⟨Z289,Z7807,Z289,Z289⟩,Z1624,Z2748,Z4900⟩,⟨Z658,Z1873,Z3081,Z5868⟩,⟨Z1024,(R u41 Z2141 41),Z3380,(R (R Z6737 u25 25) u89 89)⟩,⟨(R u74 Z1352 74),(R u112 Z2428 112),Z3793,Z7491⟩⟩,⟨⟨(R Z348 u67 67),(R u113 (R u65 Z1695 65) 113),(R Z2865 u55 55),Z5381⟩,⟨(R Z749 u11 11),Z1954,(R Z3152 u117 117),Z6048⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u48 Z2243 48),Z3500,(R (R Z6838 u25 25) u89 89)⟩,⟨(R u32 Z1432 32),(R u112 Z2473 112),Z3860,Z7564⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z7702 u25 25) u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1532 32),(R u113 Z2552 113),Z4204⟩,⟨(R u74 Z501 74),(R (R Z1814 u67 67) u115 115),Z2973,Z5704⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2025,Z3253,(R Z6340 u13 13)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z2335,Z3647,Z7003⟩⟩,⟨⟨⟨Z261,(R (R Z7731 u25 25) u89 89),Z261,Z261⟩,(R u32 Z1581 32),Z2673,Z4556⟩,⟨(R (R Z588 u10 10) u11 11),Z1856,(R Z3046 u115 115),Z5809⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2074 112),Z3333,Z6564⟩,⟨(R u96 Z1241 96),(R u112 Z2378 112),Z3758,(R (R (R Z7400 u13 13) u25 25) u89 89)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1643 96),(R Z2755 u50 50),Z5053⟩,⟨(R Z669 u73 73),Z1899,Z3100,Z5930⟩,⟨Z1029,(R u74 Z2178 74),Z3434,Z6796⟩,⟨(R u75 Z1394 75),(R u112 Z2432 112),Z3811,(R (R Z7516 u25 25) u89 89)⟩⟩,⟨⟨Z354,Z1723,(R Z2892 u118 118),Z5414⟩,⟨Z765,(R Z1971 u118 118),(R Z3157 u117 117),Z6080⟩,⟨Z1095,(R u48 Z2259 48),Z3515,(R (R Z6890 u25 25) u89 89)⟩,⟨(R u96 Z1446 96),(R u112 Z2477 112),Z3866,(R (R Z7580 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),(R (R (R Z7707 u25 25) u89 89) u118 118),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1546 96),Z2628,Z4312⟩,⟨(R u74 (R Z508 u73 73) 74),Z1819,Z2985,Z5744⟩,⟨Z924,(R u48 Z2045 48),Z3264,Z6440⟩,⟨Z1201,(R Z2343 u105 105),Z3658,(R (R Z7118 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7773,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1601 96),(R Z2677 u115 115),Z4604⟩,⟨(R u75 (R u74 Z594 74) 75),Z1860,(R Z3051 u115 115),Z5837⟩,⟨Z993,(R u41 (R u9 Z2090 9) 41),Z3351,Z6596⟩,⟨(R u96 Z1247 96),(R u112 Z2388 112),Z3763,(R (R (R Z7436 u13 13) u25 25) u89 89)⟩⟩,⟨⟨Z308,(R u96 Z1648 96),(R u119 Z2833 119),Z5189⟩,⟨(R (R Z694 u10 10) u13 13),(R Z1923 u117 117),Z3105,Z5992⟩,⟨Z1035,Z2189,Z3454,(R Z6813 u118 118)⟩,⟨(R u75 Z1406 75),(R u112 Z2436 112),Z3828,(R (R Z7521 u25 25) u89 89)⟩⟩,⟨⟨Z360,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u49 (R u41 Z2901 41) 49),Z5479⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z1976 u118 118),Z3184,Z6132⟩,⟨(R u85 Z1124 85),(R u112 Z2274 112),Z3613,Z6949⟩,⟨(R u96 Z1457 96),(R u112 Z2481 112),Z3876,(R (R Z7586 u25 25) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16250 ok16250)
