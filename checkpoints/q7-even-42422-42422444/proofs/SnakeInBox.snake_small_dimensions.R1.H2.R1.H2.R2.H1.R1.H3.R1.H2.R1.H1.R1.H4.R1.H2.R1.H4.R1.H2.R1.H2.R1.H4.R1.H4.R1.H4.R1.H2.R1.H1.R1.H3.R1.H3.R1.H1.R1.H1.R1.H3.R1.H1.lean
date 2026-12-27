import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34500 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3440993) (lf 2113540) (lf 2113540)) (node (lf 1035927981531660455) (lf 7895990176750040891422) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127007083520135) (lf 639585921796259848) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063176) (lf 891797396399898650) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 6641530507245635469328) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 9371864818334892130348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756131049668) (lf 1062924287038291976) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856946257) (lf 882796794617561126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 6346382606463792283672) (lf 1237015) (lf 1237015)) (node (lf 12685058213) (lf 1044923633766301710) (lf 12685058213) (lf 12685058213)) (node (lf 119311441649815) (lf 675621316153491476) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754603065566) (lf 1062957272118689860) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 121506572230805) (lf 7600770212876601507868) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228309023) (lf 945847192018108454) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 747680009300525078) (lf 6376087639) (lf 6376087639)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 7822257243650597011486) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964745) (lf 675614718815289352) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722466349) (lf 1071941381897699354) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1207006484530167812) (lf 9371657637358869921808) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 97318524510375) (lf 8043744285419708792884) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 675618017618608142) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007735) (lf 7453367404769078444074) (lf 1007735) (lf 1007735))) (node (node (lf 963870386017198214) (lf 7379409281792660979736) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655833) (lf 945844442366623764) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 7231889370199221420052) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 1062958371496099910) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798358) (lf 7600833263271384809500) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 93469293887530) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 8781541974282720559126) (lf 17114587343) (lf 17114587343)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 32438747504683) (lf 9150512888952648220702) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044953874296258696) (lf 6272640657369000624136) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9298240007368016167084) (lf 7748515306650433257508) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600842271574581174410) (lf 7895981161854204739600) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781442908838841073806) (lf 88520216551438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436416017) (lf 765690009763528718) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445145505848) (lf 8707809052178392956970) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969714099905612644488) (lf 7822194189957278826520) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064422427) (lf 88520753365014) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626072629275) (lf 891794097865015316) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 1062960570653573194) (lf 3178765) (lf 3178765))) (node (node (lf 1319071) (lf 7896044218846057807900) (lf 1319071) (lf 1319071)) (node (lf 1614019) (lf 1071965573770756166) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1062931983217033238) (lf 1892581) (lf 1892581)) (lf 3506497))) (node (node (node (lf 9740205152083120300036) (lf 6346364587667236257808) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1053944579064422538) (lf 7896026211044618059816) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634004080183119200394) (lf 882780301943144456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735727) (lf 1062939679798427684) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 9371783738148436525072) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 1062938031873163272) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 1044913186661007374) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732084845) (lf 891820486546735172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120409073901723) (lf 7896125281440327368728) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 765702107411333156) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 81372048703508) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 1062977063596425320) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682631073957) (lf 9298140883638609985564) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412670172896167502018) (lf 1071984265468428392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 7231889373497756303386) (lf 15638257831) (lf 15638257831)) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 6124985639985762959368) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579047833768) (lf 909811795043631130) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 909820593553129611) (lf 7895909104260166680592) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1062952877965025444) (lf 7600878309163263246382) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523139655) (lf 74774710485000) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279994892218925104) (lf 1044926380800540710) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447049751) (lf 7526974227183351070744) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 88520216461326) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 693635714394570772) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056895) (lf 1071964471641882692) (lf 1056895) (lf 1056895))) (node (node (lf 990879889489084564) (lf 8855148809891132719132) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325111) (lf 91270270582822) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 8560054944608236683286) (lf 6376054863) (lf 6376054863)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 9150422816960100646942) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 7305604282303086018568) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873101) (lf 6272640672762163413028) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863553039) (lf 7379454313390888255504) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221927) (lf 8855401025763917086774) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 7231862345302922264590) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566549) (lf 882798993238163498) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759301653) (lf 8043492068447412797464) (lf 31337759301653) (lf 31337759301653)) (node (lf 8120639513) (lf 88520619098132) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 8781415872393642328084) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 1071965570885075014) (lf 3318163) (lf 3318163))) (node (node (lf 122606218076303) (lf 6862972507520915324956) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 1044942876494856260) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 8707773012386257649686) (lf 778329) (lf 778329)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 163831125213227) (lf 8855401012569777553438) (lf 163831125213227) (lf 163831125213227)) (node (lf 181424653697099) (lf 7231889363602151653384) (lf 181424653697099) (lf 181424653697099)) (node (lf 9298240007367613317292) (lf 882795695105933348) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973577) (lf 7600842263873569800208) (lf 1140973577) (lf 1140973577)) (node (lf 3288719405) (lf 725157614459142152) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157846528083) (lf 8560172033800502018062) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140754200232120) (lf 1044928580226449450) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1269787) (lf 7600842268271616311320) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091626) (lf 882794047985975322) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122610245066955) (lf 909808496508747796) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 111058594201674) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 945866983227408458) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1071939182606008342) (lf 1892547) (lf 1892547)) (lf 3195205))) (node (node (node (lf 110511187370117) (lf 6862873421732043227152) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 9150485872852442087464) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448843) (lf 891787501197901832) (lf 5436448843) (lf 5436448843)) (node (lf 131407411798191) (lf 90167873273892) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10182981059645553156100) (lf 9150485859658302554128) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16174686377) (lf 88519813840904) (lf 16174686377) (lf 16174686377)) (node (lf 117112149942421) (lf 1062927585304739854) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 909834884653596740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 981886983952629915) (lf 8855401009271242670104) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 945846092506480676) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 693636813906198550) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 127551537070184) (lf 3473689) (lf 3473689))) (node (node (lf 1368103) (lf 6862945487022662680606) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1071986464491683948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 765696606833295386) (lf 1908841) (lf 1908841)) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 7896026205547059920926) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 8781316786604770230280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 1044919783864991770) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167620113) (lf 6346391609265000529936) (lf 5167620113) (lf 5167620113)) (node (lf 25841409253391) (lf 8043618181331607306286) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 7748299121773691174926) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057856689) (lf 1062940779444273190) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252047979033116695) (lf 8855139800492854706200) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639143) (lf 738678859507204116) (lf 12416639143) (lf 12416639143)) (node (lf 972895731106496662) (lf 8560027921910960783380) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105599) (lf 8560199086184591867974) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 6346436651858344083484) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 891806195512819754) (lf 12819292335) (lf 12819292335)) (node (lf 105785658223678075989245982) (lf 765694408212693014) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 7896107270340352737310) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502125705) (lf 8781343808202534502408) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900154029) (lf 7305676355290286866468) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1216014783430656015) (lf 9297915697060171284496) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 105015105904783) (lf 8855355991966666555450) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978770998051014) (lf 738668412401909774) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 69827109511255) (lf 8707755008982864412714) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210772) (lf 6715371531134182948888) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 738678859641421846) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 7305793440084505690132) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 108859839397958) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104918) (lf 8043564128240474112028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 107762944999492) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 8560235088593331830806) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359035))) (node (node (node (lf 22541666164741) (lf 3539327) (lf 22541666164741) (lf 22541666164741)) (node (lf 102815948431499) (lf 9298140884738121613342) (lf 102815948431499) (lf 102815948431499)) (node (lf 129206509478091) (lf 765686711631298568) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856700463) (lf 8781559996377811468324) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87970662170760) (lf 8855220860888101011472) (lf 87970662170760) (lf 87970662170760)) (node (lf 3288702993) (lf 738678858701897736) (lf 3288702993) (lf 3288702993)) (node (lf 119861130453186) (lf 8560181040999756775438) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827377979483) (lf 1071950177990721578) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738740763) (lf 7527091320773662916632) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325099) (lf 1157540563290570778) (lf 12819325099) (lf 12819325099)) (node (lf 999920078253867210) (lf 1044916485330108436) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490065) (lf 1062964968565866578) (lf 3490065) (lf 3490065))) (node (node (lf 1315079681447600132) (lf 7600977378459460927516) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459212463857246212) (lf 111061479882826) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15638241477) (lf 82471560331286) (lf 15638241477) (lf 15638241477)) (lf 3162439))) (node (node (node (lf 6198790635083801870468) (lf 7895891089861657165840) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234853) (lf 7527055302971760164908) (lf 7315234853) (lf 7315234853)) (node (lf 7315497035) (lf 909801899707416584) (lf 7315497035) (lf 7315497035)) (node (lf 9372026984762366017742) (lf 8707628905994274553894) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525670533) (lf 7896125277042280857616) (lf 117108525670533) (lf 117108525670533)) (node (lf 1523892) (lf 738678859104550926) (lf 1523892) (lf 1523892)) (node (lf 990910679573102740) (lf 78073245368334) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754468700348) (lf 8707809066472044118084) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1946378261) (lf 6198817663272125448220) (lf 1946378261) (lf 1946378261)) (node (lf 12685058221) (lf 90170758971428) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 738672810045767702) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 129750560309356) (lf 3244315) (lf 3244315))) (node (node (lf 161631296618535) (lf 6420241643651337650206) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 17247944820) (lf 179225630408775) (lf 179225630408775)) (node (lf 128108608430249) (lf 7453367395972985421850) (lf 128108608430249) (lf 128108608430249)) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 9371765731446508404766) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 5682272789415183171592) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458493610) (lf 1062934182374506522) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5167751197) (lf 7526983229984559317008) (lf 5167751197) (lf 5167751197)) (node (lf 61026049810447) (lf 7822338317239982850094) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197523471) (lf 666610818363850766) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011597586608) (lf 91267384901670) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 118209782145159) (lf 6198817661073102192664) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292311) (lf 1157518572655034388) (lf 12819292311) (lf 12819292311)) (node (lf 5973385289) (lf 8560036929110215540756) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 909835984567877702) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 6420241642551826022428) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 1062942981353209898) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 8781532967083465801750) (lf 14967070879) (lf 14967070879)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 7896125284738862252062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 7231862342004387381256) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 765702104391434276) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198713999) (lf 6862963493724590800912) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 9150566947541339553850) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770998018190) (lf 8781397854696597929998) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528440393833) (lf 8781559999676346351658) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119307280507017) (lf 9371702677753190219800) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416524441) (lf 909815645481811990) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195803) (lf 8781532965983954173972) (lf 67626341195803) (lf 67626341195803)) (node (lf 3178761) (lf 1044946172144058442) (lf 3178761) (lf 3178761))) (node (node (lf 270367) (lf 8043600157037493141532) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 909835987185123398) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 8707908120375079010326) (lf 1810649) (lf 1810649)) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 927848737299611694) (lf 40134926016521) (lf 40134926016521)) (node (lf 837765199746654346) (lf 7379481348182792060968) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129207314800843) (lf 8560172030501967134728) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 1044925281288912932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 15944596496389) (lf 7896026197850478526480) (lf 15944596496389) (lf 15944596496389)) (node (lf 11879702701) (lf 891801246032773128) (lf 11879702701) (lf 11879702701)) (node (lf 64327672045637) (lf 8707809036785230168078) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523833435) (lf 8707755023276515573828) (lf 8523833435) (lf 8523833435))) (node (node (lf 1270064576834289691) (lf 9371765728147973521432) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124077) (lf 88521021751322) (lf 4094124077) (lf 4094124077)) (node (lf 990912328639266970) (lf 1071938083094380564) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293461) (lf 115456909148242) (lf 3293461) (lf 3293461))) (node (node (lf 99517145063557) (lf 9298113862040845713436) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 1062964971585765458) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 738675009471676442) (lf 15369543845) (lf 15369543845)) (lf 3293511))) (node (node (node (lf 7379454317793767399558) (lf 9371630615761105649680) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884139) (lf 8043618180232095678508) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629963) (lf 1044909888528777224) (lf 130306960629963) (lf 130306960629963)) (node (lf 9372026984762097385646) (lf 7748515307749944885286) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954848893111279748) (lf 9371873810140984098832) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 64324987297813) (lf 1157532865903755278) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 7231799298206673846292) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243663423) (lf 1044942873474957380) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 6241361947) (lf 6715326497336932417564) (lf 6241361947) (lf 6241361947)) (node (lf 4228341815) (lf 1157518573862993958) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 7231871356900223533078) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 130850071953518) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 6715398556030482104350) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007486189767) (lf 17247977590) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 882790197279359002) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 8043564129339985739806) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 639585922064695304) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 891797396534116378) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 6862891436130552741904) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907620) (lf 9298086849239174463532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129757137707210) (lf 1071931485890396168) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129856946225) (lf 909818391979180070) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650343447) (lf 6420169582758764707864) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058197) (lf 1062938032275816462) (lf 12685058197) (lf 12685058197)) (node (lf 122609976631495) (lf 7231817312605183361044) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754602934462) (lf 1062957272387125316) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 121508719730843) (lf 7822131141761518780444) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228243487) (lf 1044926383820439590) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 747680009434742806) (lf 6376087631) (lf 6376087631)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289447) (lf 7896044219945569435678) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 675614719083724808) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441600868396) (lf 84670315135002) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1171471) (lf 6346436645261274316816) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 8043618185729653817398) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 8781343811501069385742) (lf 113813078204559) (lf 113813078204559)) (node (lf 974931) (lf 7748515309948968140842) (lf 974931) (lf 974931))) (node (node (lf 963870386419851398) (lf 7526983234382605828120) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120639541) (lf 1044923634168954900) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 7305676346494193844244) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 1062958371630317638) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798350) (lf 8043555121041219354652) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 891820489163980868) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 891795197376643094) (lf 14966972575) (lf 14966972575)) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 1342104577880981547) (lf 9298086841542593069086) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1044953874296242312) (lf 7231871349203642138632) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855504637150434525356) (lf 8781532974780047196196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7600842271574581174406) (lf 9371720687753653223440) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 88521021857818) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965201) (lf 765690009897746446) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955257345633878072) (lf 8707908131370195288106) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7969822190145161576596) (lf 7895981166252251250712) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576050203) (lf 738678859909857306) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439179) (lf 891794097999233044) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 1062960570922008650) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 8043618171436002656284) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 108862456627270) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1062931983351250966) (lf 1925349) (lf 1925349)) (lf 3522881))) (node (node (node (lf 9740205152083657170948) (lf 6420151563962208682000) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 7600959370658021179432) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 8781541966586139164680) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507191861423) (lf 1062939679932645412) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10182836931263069331460) (lf 7527172381168909221904) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879686289) (lf 1071945231127920648) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 1044913186795225102) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329366109) (lf 7748542345840383574084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120409073868939) (lf 9150503878454858579992) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094009373) (lf 882795697723179044) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 7305604289999667413014) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 1071984262851182696) (lf 3326231) (lf 3326231))) (node (node (lf 1026915284316102788) (lf 9371927859933582409756) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7822338331541218279556) (lf 127554154299496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 7305676349792728727578) (lf 16040911047) (lf 16040911047)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 8043591150937750011934) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093634) (lf 6272559592575707807752) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052578913616040) (lf 909811795312066586) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1946296325) (lf 8043483056850111528976) (lf 1946296325) (lf 1946296325)) (node (lf 1433647) (lf 7896026214343152943150) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 74774978920456) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192107241) (lf 1044926380934758438) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1252030385236410391) (lf 7822122132363240767512) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 65424767508519) (lf 88520216494094) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917878962176198) (lf 693635714663006228) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056893) (lf 107760059318340) (lf 1056893) (lf 1056893))) (node (node (lf 990895282853224602) (lf 9150296715071022415900) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 91270270599206) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 8781415873493153955862) (lf 8523604047) (lf 8523604047)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 9297996769550045495326) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 7453178234893030866952) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 747687706016137252) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 7527028265980833103888) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 9150548930943806783542) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491847) (lf 8560027918612425900046) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727597867093) (lf 882798993372381226) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 48929945346069) (lf 8855148807692109463576) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 88520619114516) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 765693308298412052) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 1071965571153510470) (lf 3326211) (lf 3326211))) (node (node (lf 122606218043535) (lf 7527055294175667142684) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 1062957275004371012) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 909809595886157846) (lf 778321) (lf 778321)) (lf 3457327))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (node (lf 163831125229611) (lf 9371909846634584522782) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459003467) (lf 7305676339897124077576) (lf 181425459003467) (lf 181425459003467)) (node (lf 1957999) (lf 891802893958037540) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 7822203192758487072784) (lf 3288473609) (lf 3288473609)) (node (lf 3288719377) (lf 725160912994074632) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 882783600075374606) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058409375531192) (lf 1062942978333311018) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 32437673631771) (lf 7895990173451506008088) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 891801247240732698) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066907) (lf 909808496777183252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 111058862637130) (lf 3244303) (lf 3244303))) (node (node (lf 10773132750418941878276) (lf 9371783744745506291740) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 11953868503918762827780) (lf 1044946175029739594) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1925315) (lf 1071939182874443798) (lf 1925315) (lf 1925315)) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 7526956208386795044880) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094009387) (lf 9298059825442386935848) (lf 4094009387) (lf 4094009387)) (node (lf 59928551710789) (lf 8560199052099731406856) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773452495) (lf 90168141709348) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235077) (lf 9298059812248247402512) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686353) (lf 725160913396727822) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573217476) (lf 1062927585573175310) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 114852675792886373586534460) (lf 909834884787814468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981886983818403978) (lf 9150548914451132366872) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107373) (lf 1044925284308811812) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 693636814174634006) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 1071986461471785068) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 7379454321087469649950) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 129753177604204) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 765696606967513114) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)))) (node (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (node (lf 57727112241161) (lf 8043600158137004769310) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 666607519426314248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1044919784133427226) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751185) (lf 6420178585559972954128) (lf 5167751185) (lf 5167751185)) (node (lf 61026049810471) (lf 7600959373956556062766) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 8781316789903305113614) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731837160) (lf 1062940779712708646) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615582834823) (lf 9150287705672744402968) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639127) (lf 747686058761961492) (lf 12416639127) (lf 12416639127)) (node (lf 999917878962077846) (lf 738671710668357652) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105597) (lf 8707773038774536716358) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870935) (lf 6862945485923151052828) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 909820594022334506) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 7305793441184017317910) (lf 14967070935) (lf 14967070935)) (lf 3227943))) (node (node (node (lf 882795696851320965) (lf 3539321) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 6789194545579406164104) (lf 8043681222930297585694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 693629117190586376) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823949) (lf 7453250307880231714852) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1216014783430770703) (lf 9371702673355143708688) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131404458746027) (lf 9298077849736501100602) (lf 131404458746027) (lf 131404458746027)) (node (lf 999912930287337614) (lf 6272640660667535507470) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69827109511223) (lf 891806192492920874) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210760) (lf 7379454317788934766616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 747686058896179222) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 7748515297854340235284) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 8707908148962381332554) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104910) (lf 6862999529118679597084) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 107760797515844) (lf 1548465) (lf 1548465)) (node (lf 1827037) (lf 8707809041183276679190) (lf 1827037) (lf 1827037)) (lf 3473723))) (node (node (node (lf 40133852209157) (lf 878304192388087836) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167038635) (lf 9371927861033094037534) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813212455051) (lf 7305793433487435923464) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826438094895) (lf 909817292467552292) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96767761850510) (lf 9297942718657935556624) (lf 96767761850510) (lf 96767761850510)) (node (lf 3288670225) (lf 747686057956655112) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 891790799330131982) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 93466408157226) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1270046982769180699) (lf 7896026202248525037592) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325083) (lf 1044923634571608090) (lf 12819325083) (lf 12819325083)) (node (lf 8191345281055680184474) (lf 1044916485598543892) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522833) (lf 1062964968700084306) (lf 3522833) (lf 3522833))) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 111061479899210) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 8781388854094412939290) (lf 15638241445) (lf 15638241445)) (lf 3211591))) (node (node (node (lf 7379382255801213173892) (lf 8043465042451602014224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 7822203208151649861676) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315497029) (lf 8707809033486695284744) (lf 7315497029) (lf 7315497029)) (node (lf 9372026984762366017710) (lf 765703203903062054) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 7896134284241535614992) (lf 117110136348821) (lf 117110136348821)) (node (lf 1523894) (lf 747686058359308302) (lf 1523894) (lf 1523894)) (node (lf 1761367) (lf 78073513803790) (lf 1761367) (lf 1761367)) (node (lf 1153060608667254972) (lf 945863681672626244) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 33537051025429) (lf 6346391615862070296604) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 90170759004196) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 738672810179985430) (lf 16980353243) (lf 16980353243)) (node (lf 3277083) (lf 129750560325740) (lf 3277083) (lf 3277083))) (node (node (lf 161631833489447) (lf 6862963501421172195358) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 10805526644) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506789388489) (lf 7748515301152875118618) (lf 132506789388489) (lf 132506789388489)) (lf 3424597)))) (node (node (node (node (lf 172037) (lf 3309935) (lf 172037) (lf 172037)) (node (lf 101716168335525) (lf 7379535385880762466334) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 6272568599774962565128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1062934182642941978) (lf 1941613) (lf 1941613))) (node (node (lf 1206988891270283268) (lf 7600770206279531741200) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 34637770711055) (lf 8043708253324154880046) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 7748308128972945932302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 974965) (lf 91267653337126) (lf 974965) (lf 974965))) (node (node (lf 819742003801809030) (lf 6346391613663047041048) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12282290327) (lf 882794047583322132) (lf 12282290327) (lf 12282290327)) (node (lf 5973385241) (lf 8781397857995132813332) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431771) (lf 6862963500321660567580) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 1071950180607967274) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 882787998121885718) (lf 14967038159) (lf 14967038159)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 8043699237328807100446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906121) (lf 8781388844198808289288) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307497500845) (lf 765702104525652004) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6420178585566483398790) (lf 7379472327789397770256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 9298140900131284402234) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 747675611388231694) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393817) (lf 909820591002435626) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 101715094446217) (lf 6420241640352802766872) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622825) (lf 945844442500841494) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694859) (lf 882786898610257940) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211529) (lf 1044946172412493898) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 7379535384781250838556) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 945864784204152902) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 1044917584707518486) (lf 1810593) (lf 1810593)) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 5756068777307456864272) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 7600842277067709333544) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416439435) (lf 8781532959386884407304) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192090799) (lf 1044925281423130660) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004497941) (lf 7896044212248988041232) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702697) (lf 909815644542287880) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 945833994858676238) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833403) (lf 8781541999571487998020) (lf 8523833403) (lf 8523833403))) (node (node (lf 102814874558603) (lf 8043618169236979400728) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124061) (lf 88521021767706) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1071938083362816020) (lf 6241869909) (lf 6241869909)) (node (lf 3326229) (lf 115456909164626) (lf 3326229) (lf 3326229))) (node (node (lf 125906229469349) (lf 8043744272225569259548) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571875973) (lf 1071972170840522834) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062977070777794724) (lf 8781397861293667696666) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342663))) (node (node (node (lf 7379454317793767399556) (lf 5829873768000938803216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577765) (lf 7527172396562072010796) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 8781713103371979554824) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372022478413690945710) (lf 8781532975879558823974) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519273109) (lf 8043744265628499492880) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11363716799950966136868) (lf 891801246435426318) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426780905495) (lf 8559964871516177481748) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634747998) (lf 1044942873609175108) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6241361941) (lf 6862900449926877265948) (lf 6241361941) (lf 6241361941)) (node (lf 4228341807) (lf 882796797234806822) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 7748380190965030502422) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 8188248180) (lf 3490077) (lf 3490077))) (node (node (lf 127005875314855) (lf 6862972508620426952734) (lf 127005875314855) (lf 127005875314855)) (node (lf 113812943986823) (lf 5460875831733246869512) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803241) (lf 882790197547794458) (lf 136905372803241) (lf 136905372803241)) (lf 3342687))))) (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 8855220868584682405918) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393151111) (lf 5534689829625983565832) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855486620552901755048) (lf 891797396802551834) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 7379400270195359711248) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877965025450) (lf 8043744281021662281772) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 129757137707204) (lf 1071931486024613896) (lf 129757137707204) (lf 129757137707204)) (node (lf 111225898279995991998988336) (lf 909818392113397798) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47830836387863) (lf 6862891440528599253016) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148056213) (lf 1071945231530573838) (lf 12148056213) (lf 12148056213)) (node (lf 122609976631447) (lf 7305604288900155785236) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061708313116862) (lf 1071964471239229508) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 121508719730837) (lf 7895918118056491204636) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341871) (lf 1062940782329954342) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 747680009703178262) (lf 8523604059) (lf 8523604059)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 8043618172535514284062) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 6272586614173472079880) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639371844329504812) (lf 84670583570458) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 25840603766799) (lf 6420223621556246741008) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221931) (lf 7896107283534492270646) (lf 131403519221931) (lf 131403519221931)) (node (lf 131406606491851) (lf 693632415725469710) (lf 131406606491851) (lf 131406606491851)) (node (lf 1007699) (lf 8707746001783609655338) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 7600770210677578252312) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 1062938032678469652) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 7453250299084138692628) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 1062958371898753094) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550765582) (lf 9297933718055750565916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 909834887673495620) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 891795197510860822) (lf 17114587295) (lf 17114587295)) (lf 3260715))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 1342104577880981547) (lf 9371873817837565493278) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1663051) (lf 747672312853348360) (lf 1663051) (lf 1663051)) (node (lf 9298240007368015970476) (lf 882795694703280164) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7600842271574514024582) (lf 7379481334988652527632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 93469293944874) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 765690010166181902) (lf 1728595) (lf 1728595)) (node (lf 140754200363224) (lf 1044928579823796266) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 7969822190145161576584) (lf 8043555118842196099096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67624193450011) (lf 747686059164614682) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439131) (lf 891794098267668500) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 1071967769908330570) (lf 3293453) (lf 3293453))) (node (node (lf 1319065) (lf 8855274910680699322396) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 108862456643654) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1062931983619686422) (lf 1876163) (lf 1876163)) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 6641512492847125954576) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288703019) (lf 8043681228427855724584) (lf 3288703019) (lf 3288703019)) (node (lf 8634058124478159274122) (lf 891787500795248648) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485263) (lf 1071946879187402788) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981046451145187332) (lf 7600959357463881646096) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16174686381) (lf 88519813791752) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785989) (lf 1044913187063660558) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329366077) (lf 8560199085085080240196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 837756402579759242) (lf 7896134288639582126104) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107757) (lf 891802896977936420) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 8781343815899115896854) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 127551268618344) (lf 3408153) (lf 3408153))) (node (node (lf 1026919682362613892) (lf 6346436652957855711262) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412634141899923931268) (lf 127554154315880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 8707628899397204787226) (lf 16040911015) (lf 16040911015)) (lf 3260747)))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 6863008537417445982238) (lf 57727112241189) (lf 57727112241189)) (node (lf 7896134315035445444742) (lf 7231790284410349322248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 8707809043382299934746) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521797) (lf 9371648630159615164432) (lf 5167521797) (lf 5167521797)) (node (lf 26941189316623) (lf 9371765740242601426990) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 74774978936840) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107185) (lf 1044926381203193894) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1252047977422454807) (lf 7895909108658213191704) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 65425170161703) (lf 725162013311025172) (lf 65425170161703) (lf 65425170161703)) (node (lf 8191327264458147414166) (lf 6125057704176870785044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056889) (lf 107760327753796) (lf 1056889) (lf 1056889))) (node (node (lf 990895282853224596) (lf 9297870667660967264284) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819325087) (lf 91270270631974) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 765694407810039830) (lf 6375989279) (lf 6375989279)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 9371783745845017919518) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 8559982879317617229832) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 747687706284572708) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1215997190170869775) (lf 7822176171160722800656) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 96218744414351) (lf 9371909859828724056118) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 8707601871202370748430) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 882798993640816682) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31337759285257) (lf 9371657641756916432920) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 88520619147284) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 765693308432629780) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 108859570946118) (lf 3350935) (lf 3350935))) (node (node (lf 7010483411371519295630) (lf 7600842270470639566876) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564849) (lf 1071964474259128388) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 909809596020375574) (lf 761937) (lf 761937)) (lf 3506479))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (node (lf 102816082665643) (lf 8855419026968287068190) (lf 102816082665643) (lf 102816082665643)) (node (lf 181425459019851) (lf 765686711228645384) (lf 181425459019851) (lf 181425459019851)) (node (lf 69826572574799) (lf 8560199067492894195748) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072136) (lf 7895990169053459496976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703087) (lf 725162012505718792) (lf 7583703087) (lf 7583703087)) (node (lf 117661972979906) (lf 882783600209592334) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153058409375531192) (lf 1062942978735964202) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 50029859676187) (lf 7896017195049270280216) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107371) (lf 909815645750247450) (lf 12685107371) (lf 12685107371)) (node (lf 122610245001371) (lf 8707809040083765051412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 111058862653514) (lf 3293455) (lf 3293455))) (node (node (lf 1315075283132653572) (lf 7527172387765978988572) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459208065542299652) (lf 1062960573539254346) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 128658297356482) (lf 82471291879446) (lf 128658297356482) (lf 128658297356482)) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 7600743184681767469072) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315234859) (lf 9371846801737359360040) (lf 7315234859) (lf 7315234859)) (node (lf 5167996997) (lf 909801899304763400) (lf 5167996997) (lf 5167996997)) (node (lf 131407143362735) (lf 90168141725732) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 117110136316053) (lf 9371846788543219826704) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856885) (lf 725162012908371982) (lf 12550856885) (lf 12550856885)) (node (lf 8117540287063797563540) (lf 1071934784559497230) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140754468831452) (lf 909834885056249924) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 981886983952621706) (lf 9298122867041077215256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107357) (lf 1071946882073083940) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 7231862349700968775702) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 1071986461874438252) (lf 3522841) (lf 3522841))) (node (node (lf 1324087980348211239) (lf 7895963155152276619294) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 130852689199214) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642281) (lf 765696607235948570) (lf 66528037642281) (lf 66528037642281)) (lf 3457359)))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 8855256897381701435422) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 666607519560531976) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 8781713113267584204826) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020136453) (lf 6862900443329807499280) (lf 3020136453) (lf 3020136453)) (node (lf 34637770743823) (lf 9150485876150976970798) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197556239) (lf 666610817961197582) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731837104) (lf 1071947978699030566) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 118209782161559) (lf 9297861658262689251352) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 1157516373631746068) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 738671710936793108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105593) (lf 909835984165224518) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915351) (lf 7379454319987958022172) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 945849391041364010) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 7748515298953851863062) (lf 14967070927) (lf 14967070927)) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 9150485867354883948574) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 693629117324804104) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091597) (lf 7748398213060121411620) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96216999387275) (lf 6420241635954756255760) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 8043708259921224646714) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071970524325265550) (lf 7231871352502177021966) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523800663) (lf 891806192627138602) (lf 8523800663) (lf 8523800663))) (node (node (lf 84628054252200188107194376) (lf 7895963151853741735960) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 765700457405693974) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 8560172037099036901396) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 8781695125257353756746) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843072142) (lf 6863008536317934354460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 107762945015876) (lf 1548449) (lf 1548449)) (node (lf 1827033) (lf 945838392905187350) (lf 1827033) (lf 1827033)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 981891931620196380) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 7527046293573482151976) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314784459) (lf 7453367386077380771848) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648379043718479918) (lf 909817292601770020) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 96767761850504) (lf 9371729694952907980816) (lf 96767761850504) (lf 96767761850504)) (node (lf 7583703081) (lf 765700456466169864) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 891790799732785166) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 93466676592682) (lf 8389615675) (lf 8389615675))) (node (node (lf 1270064574955225115) (lf 8855256894083166552088) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12550758555) (lf 1062938033081122842) (lf 12550758555) (lf 12550758555)) (node (lf 999920078253867162) (lf 1062930883705405460) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 1062964968968519762) (lf 3178773) (lf 3178773))) (node (node (lf 95119098552453) (lf 8043708243428550230044) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 111061479931978) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 738675009069023258) (lf 15906676933) (lf 15906676933)) (lf 3227975))) (node (node (node (lf 7379454313395251101828) (lf 8855121781696298680336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577771) (lf 7895990184446622285868) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849541) (lf 1044909888126124040) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855513644349823500462) (lf 765703204037279782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283269) (lf 8043708236831480463376) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 765700456868823054) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 78073513820174) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243729007) (lf 945863681806843972) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 51129237069845) (lf 6420178592157042720796) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 141298251022372) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 738672810448420886) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 130849803501678) (lf 3293467) (lf 3293467))) (node (node (lf 161631833538599) (lf 7527046288075924013086) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 17247977588) (lf 179226167328839) (lf 179226167328839)) (node (lf 132506789388457) (lf 8781532969282489057306) (lf 132506789388457) (lf 132506789388457)) (lf 3473749)))) (node (node (node (node (lf 303109) (lf 3342703) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 7527109338470707314718) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 7231799291609604079624) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 1071941381495046170) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1207006483456327684) (lf 7895918111459421437968) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 61026049777679) (lf 9150512897748741242926) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 8781325797102559870990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1007733) (lf 91267653353510) (lf 1007733) (lf 1007733))) (node (node (lf 963857191877664902) (lf 6420178589958019465240) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015642742935) (lf 891801246838079508) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 747678909923115028) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 1044943972986585158) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 7379472334386467536924) (lf 34636696838159) (lf 34636696838159)) (node (lf 516157) (lf 93469293838378) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 882787998256103446) (lf 17114587351) (lf 17114587351)) (lf 3506473))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 7896134291938117009438) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044953874296258756) (lf 738665113464373256) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127393965) (lf 765702104794087460) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600770206283894702214) (lf 7527046280379342618640) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 9371927876426256826426) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 747675611656667150) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393785) (lf 909820591136653354) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 119307280490633) (lf 7379472332187444281368) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622809) (lf 88520753315862) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 882786898744475668) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 8781713139655863271498) (lf 3293449) (lf 3293449))) (node (node (lf 270361) (lf 7527109337371195686940) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1044943976006484038) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 1044917584841736214) (lf 1777825) (lf 1777825)) (lf 3440961))) (node (node (node (lf 9740061028098951421956) (lf 5829855753602429288464) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1053937981860438154) (lf 9150368779262130241576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634058124478226456770) (lf 882780301540491272) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132507192058031) (lf 1044925281691566116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 8043618164838932889616) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702673) (lf 945844441561317384) (lf 11879702673) (lf 11879702673)) (node (lf 64327135043605) (lf 8707908115977032499214) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243499579) (lf 891820486144081988) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073885339) (lf 7896107267041817853976) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107771) (lf 88521021800474) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 81371780251668) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 1062977063193772136) (lf 3211543) (lf 3211543))) (node (node (lf 99517413499013) (lf 8855419025868775440412) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 115459526410322) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 747682208457998362) (lf 16040927463) (lf 16040927463)) (lf 3424585))) (node (node (node (lf 10403045515) (lf 6198808649475800924176) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884133) (lf 7600977387255553949740) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464516) (lf 1062924286635638792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 882796794214907942) (lf 1974385) (lf 1974385))) (node (node (lf 954862087250813060) (lf 5829873772398985314328) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622757) (lf 909815644944941070) (lf 12416622757) (lf 12416622757)) (node (lf 119311441748167) (lf 8781325800401094754324) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 1044942873877610564) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280084) (lf 7379409283991684235292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 891803996489564198) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 8707610882799672016918) (lf 16980353229) (lf 16980353229)) (lf 3359007)) (node (node (lf 100617059360903) (lf 7379481342685233922078) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 6051171642093026263048) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 8560181047596826542106) (lf 132506789159081) (lf 132506789159081)) (lf 3375457))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 9371729702649489375262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486173319) (lf 6051198663690790535176) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150634525732254580904) (lf 909811794909413402) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 7600761199080276983824) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674276) (lf 7379517380278345973806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 1071931486293049352) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 909818392381833254) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47832447000599) (lf 7379400274593406222360) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 88520216444942) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 118211661586583) (lf 8781343814799604269076) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708313116862) (lf 1071964471373447236) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 846764701413228692) (lf 8043492070646436053020) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8523341855) (lf 1071947981584711718) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 7231889371298733047830) (lf 6376087583) (lf 6376087583)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 8855274911780210950174) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 7231817306008113594376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639378441399271468) (lf 84670583586842) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43432789811215) (lf 6862945479326081286160) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524477583) (lf 8043744286519220420662) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 693632415859687438) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 8781532978078582079530) (lf 8121131061) (lf 8121131061))) (node (node (lf 13745439023113) (lf 7895918115857467949080) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639529) (lf 1071945231933227028) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 8560054943508725055508) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 1071965570750857286) (lf 3293443) (lf 3293443))) (node (node (lf 87421577519247) (lf 9371720694350722990108) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 945863684692525124) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 891795197779296278) (lf 778333) (lf 778333)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 163830319906859) (lf 8043744273325080887326) (lf 163830319906859) (lf 163830319906859)) (node (lf 1486237360290627659) (lf 747672313121783816) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298226494919463764140) (lf 882795694837497892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187857) (lf 7527055287578597376016) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 108862456733766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 7748515294555805351950) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754200363192) (lf 1044928579958013994) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 7969822190145161560200) (lf 9371720692151699734552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67623924883483) (lf 765700457674129434) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733373595) (lf 909808496374530068) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 1071967770176766026) (lf 3326221) (lf 3326221))) (node (node (lf 1319057) (lf 9150422815860589019164) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 108862456676422) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1071939182471790614) (lf 1925351) (lf 1925351)) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 6715299469142098378768) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 8855337967672552390696) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 891787500929466376) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 1071946879455838244) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645284720644) (lf 7896107262643771342864) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879653521) (lf 88519813808136) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785941) (lf 1062927585170522126) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658288700) (lf 8781560013969997512772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 981871590655615114) (lf 8043744270026546003992) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107741) (lf 909817295487451172) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 693636813771980822) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 127551537053800) (lf 3424537) (lf 3424537))) (node (node (lf 1026919682631049348) (lf 6715371534432717832222) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670170696942895236) (lf 127554154348648) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 8781415875692177211418) (lf 15503777959) (lf 15503777959)) (lf 3293515)))) (node (node (node (node (lf 106661890015364) (lf 3244397) (lf 106661890015364) (lf 106661890015364)) (node (lf 26940786663433) (lf 7379517371482252951582) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 8559955857719852957704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 1044919783730774042) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020136465) (lf 6198817656675055681552) (lf 3020136465) (lf 3020136465)) (node (lf 34637770743847) (lf 7896044228741662457902) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534087) (lf 7231790287708884205582) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192074417) (lf 1062940779310055462) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1252047979033067543) (lf 8043483061248158040088) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 65424633159703) (lf 725164212334313492) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176150) (lf 7231862348601457147924) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1056881) (lf 107760327770180) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 9371657643955939688476) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 882798996258062378) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 765694407944257558) (lf 8523603999) (lf 8523603999)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 7600959365160463040542) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 8707556831907562078216) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639725) (lf 7231889378995314442276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1216014782356914191) (lf 8043537100045640073232) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 131403384971431) (lf 8043699252721969889338) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 738668412133474318) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523817079) (lf 8560181056392919564330) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945329673) (lf 6346436649659320827928) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 725164212468531222) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 765693308701065236) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 108859839381574) (lf 3416479) (lf 3416479))) (node (node (lf 8191075032088930599054) (lf 7895990175650529263644) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 107759924707361) (lf 1564833) (lf 1564833)) (node (lf 1056849) (lf 909809596288811030) (lf 1056849) (lf 1056849)) (lf 3391797))) (node (node (node (lf 40133315338245) (lf 3506559) (lf 40133315338245) (lf 40133315338245)) (node (lf 96218878664843) (lf 9150566932148176764958) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410416455883) (lf 765686711362863112) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574767) (lf 8707773020082839044132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015049) (lf 8043564121643404345360) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 725164211529007112) (lf 3288703017) (lf 3288703017)) (node (lf 119860996235458) (lf 882783600478027790) (lf 119860996235458) (lf 119860996235458)) (node (lf 8523849851) (lf 1071950177722286122) (lf 8523849851) (lf 8523849851))) (node (node (lf 50031738724379) (lf 7379517368183718068248) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107355) (lf 945844442769276954) (lf 12685107355) (lf 12685107355)) (node (lf 120410684874907) (lf 1044916485195890708) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 1044950570056351826) (lf 3457297) (lf 3457297))) (node (node (lf 1315079681179164676) (lf 8043681221830785957916) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1459212463588810756) (lf 1071967772794011722) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15906709733) (lf 82471560314902) (lf 15906709733) (lf 15906709733)) (lf 3342661))) (node (node (node (lf 110512261243017) (lf 7822104113566684741648) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 9150566937645734903848) (lf 3288703013) (lf 3288703013)) (node (lf 6241755211) (lf 909801899438981128) (lf 6241755211) (lf 6241755211)) (node (lf 140203773255855) (lf 7305676356389798494246) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516339626117) (lf 7600977371862391160848) (lf 99516339626117) (lf 99516339626117)) (node (lf 1491124) (lf 725164211931660302) (lf 1491124) (lf 1491124)) (node (lf 990910679573217428) (lf 1071934784827932686) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140754468831420) (lf 8560235113882099269700) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1286173) (lf 9371909843336049639448) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 90170758955044) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 8560027923010472411158) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 129750291873900) (lf 3162395) (lf 3162395))) (node (node (lf 1324087980348211239) (lf 8043537107742221467678) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 130852689231982) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361843598065704) (lf 7305793443383040573466) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277139)))) (node (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826477860678565896) (lf 9150404802561591132190) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535120453701) (lf 666607519828967432) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 1062934182240288794) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167620101) (lf 7379409277394614468624) (lf 5167620101) (lf 5167620101)) (node (lf 61027123585067) (lf 7600977388355065577518) (lf 61027123585067) (lf 61027123585067)) (node (lf 61029271330887) (lf 666610818095415310) (lf 61029271330887) (lf 61029271330887)) (node (lf 1153054011731804336) (lf 1071947978967466022) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 118209782210711) (lf 9371648634557661675544) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292327) (lf 765700457271476244) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 7231871355800711905300) (lf 5973401625) (lf 5973401625)) (node (lf 2105585) (lf 909835984299442246) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 8043537106642709839900) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 1044928582843695146) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 8560172038198548529174) (lf 17114587355) (lf 17114587355)) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 7600977379558972555294) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 693629117593239560) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 8781415881189735350308) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113809185431691) (lf 6715389541134645952528) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105872015) (lf 8855419042361449857082) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770998050958) (lf 8707610878401625505806) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523800631) (lf 891806192895574058) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 8043537104443686584344) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 891801246972297238) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 8707745989688981749780) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 1044946172009840714) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 7896026204447548293148) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 107762945048644) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 945838393307840534) (lf 1826977) (lf 1826977)) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 878304192522305566) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167055019) (lf 8043555127638289121320) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221707) (lf 7748515291257270468616) (lf 120410282221707) (lf 120410282221707)) (node (lf 1648386740299874350) (lf 8707809048879858073636) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1220629) (lf 7379517363785671557136) (lf 1220629) (lf 1220629)) (node (lf 7583703057) (lf 882794046778015752) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 8560199055398266290190) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727731871803) (lf 93466676609066) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1270064576834273307) (lf 9150404799263056248856) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 855787295844155546) (lf 1071945232335880218) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 1062930883839623188) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277077) (lf 115456640712786) (lf 3277077) (lf 3277077))) (node (node (lf 125905692598437) (lf 8043735265026314502172) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 1044950573076250706) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 738675009203240986) (lf 15906676901) (lf 15906676901)) (lf 3260743))) (node (node (node (lf 7379454317793297612932) (lf 9297843639466133225488) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 7527109346167288709164) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1044909888260341768) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762365821102) (lf 765703204305715238) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 810733705035423876) (lf 9150512881256066826256) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638464533) (lf 882794047180668942) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 6124994653782087483412) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243663455) (lf 945863682075279428) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 4093878299) (lf 6641539521041959993372) (lf 4093878299) (lf 4093878299)) (node (lf 16980091053) (lf 765703206922960934) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 6272640665065582018582) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 130850071937134) (lf 3326235) (lf 3326235))) (node (node (lf 100617059377319) (lf 8043555122140730982430) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 10805526646) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474212521) (lf 882790197145141274) (lf 128108474212521) (lf 128108474212521)) (lf 3539285)))) (node (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 128104447402149) (lf 7600896314765679738910) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 7748308125674411048968) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 1071941381629263898) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1207006484530069508) (lf 8043492064049366286352) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 91277957943850287122137102) (lf 9371873826633658515502) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 675618017350172686) (lf 122609439695047) (lf 122609439695047)) (node (lf 958547) (lf 7305793452179133595690) (lf 958547) (lf 958547))) (node (node (lf 963870386419859607) (lf 6862900447727854010392) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 855785096552431766) (lf 909815645347594260) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901657) (lf 747678910191550484) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 1044943973389238342) (lf 3219847) (lf 3219847))) (node (node (lf 52228882882575) (lf 7527046286976412385308) (lf 52228882882575) (lf 52228882882575)) (node (lf 516153) (lf 93469293854762) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 882787998524538902) (lf 14967038111) (lf 14967038111)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 8043708244528061857822) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 738665113598590984) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298240007368016167116) (lf 7305793448880598712356) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600842263877932630150) (lf 7600833256674315042832) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 88519813898248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448785) (lf 7231889366900686536718) (lf 5436448785) (lf 5436448785)) (node (lf 66528306077753) (lf 909820591405088810) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6789122479188201341064) (lf 7527046284777389129752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 88520753332246) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 882786899012911124) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326217) (lf 1062960570519355466) (lf 3326217) (lf 3326217))) (node (node (lf 270353) (lf 7600896313666168111132) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 1062958374515998790) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1153043565163249824) (lf 1044917585110171670) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3473729))) (node (node (node (lf 9740205143287027277828) (lf 6198790635077291409424) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1053944578930204810) (lf 9371729708147047514152) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8043708269824413548682) (lf 882780301674709000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735759) (lf 8781713118765142343716) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 9150422809263519252496) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 1044923633363648520) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 8781695092272004923406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255135803) (lf 891820486278299716) (lf 8255135803) (lf 8255135803))) (node (node (lf 102815008776331) (lf 9371846792941266337816) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074925) (lf 747687708901818404) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 81372048687124) (lf 8389369947) (lf 8389369947)) (node (lf 3227927) (lf 1062977063327989864) (lf 3227927) (lf 3227927))) (node (node (lf 810742502202318980) (lf 9150566931048665137180) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125908377182341) (lf 115459526443090) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 747682208726433818) (lf 15638257863) (lf 15638257863)) (lf 3162443))) (node (node (node (lf 11476787339) (lf 6420169578360718196752) (lf 11476787339) (lf 11476787339)) (node (lf 846773498580123812) (lf 9298077842039919706156) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960038027460) (lf 1062924286769856520) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856946281) (lf 882796794349125670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087519248516) (lf 6198808653873847435288) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416622741) (lf 945844441963970574) (lf 12416622741) (lf 12416622741)) (node (lf 119311441748119) (lf 675621315885056020) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186097745982) (lf 1062957271984472132) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386186389) (lf 7526983236581629083676) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341883) (lf 909818394999078950) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 8781397859094644441110) (lf 14832738461) (lf 14832738461)) (lf 3408159)) (node (node (lf 819750800968704134) (lf 7600842271570151194654) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 8781289765007005958152) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835670185) (lf 8781541976481743814682) (lf 136904835670185) (lf 136904835670185)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p34500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430619f8535217f11c41368bf8a17b106c1e65001843a078a5fcd00104912fd65fc869b17e93ede46388ef01562262467c8e5113e02ac46748e5814e02a4501474b93fa239203dc191016600047db874a80f301ec0018078a1770b8c069481b8f22206a383c5970e0d09167c28244a1730c64179838d023542de2b885be8d0f1c3c34350b58af21bc20c6c1c3031942ce1269046a1630b8c14250af877e0bf413f50a186ce1ba2835c02b0ba241aa08ac115065e4282856c5d507c942ae2ea83e8a15316cc24150a78a46166c2df50a58c1a19ea851c03d01750ef61da85bb077a1bca7f5c0011fd6054a3a7c3290a3e16c43a78130a143149c0a1509f804e003a3ccc79903e50f9e1f183e70baa120a84ec2ad04c1426e18d82eea11310ac84443278636048a10bc327042d42662ee86028ea3201c3a850958a0e04727c5c3c3005610b41f24abd8bbe110a4f1c42d00ed272e30b85cc931f2af44f189cb02a2263a55ed095145a053455e478387863e2a39bc7370f05425e2f68327200f401c3445095829e052c5295093868e09224d3c5e30ce1230e4d3888d0132230a4d3c0910126269a848c02b09e1423e265850ea11b01fc007508b8bb20f9a3cdc8230f351d9e41787668f7b1ef41d350898ba21802843c5d30b991dae403876a904302044105085822a406a41ec6ad107941a62e38640909316c43a7c767105e2002399c7330e9d1df6424877c8fe741a43f94fe39fc61122841c087001d41ae21c83e49f2f0f443d7d06b039d1d4e03f8f968e5f1cdc3a942fb8e5e1ebc17d508180fa208601f800e8c930f3483581cc8c8b1ccc410460b8c92170c32246098c161704304507f845e078a83ec3d3090941ee042800ea0f30fcc83bc3cf20eb1f1c3e8507381ae13c2838c2d709861a2241ec3610dd520ee41e883aa0df00941e887cf0f0a0742836cff103e541ae3c587cd8ff21f32834c82f107d1db639b876c8cf30c1c17746778cf2171c33b506786aa0bca832c083001d418e03e816c8fdf00043f788190e4541862f18412a0bf069c0b3505d8002018c39c8718a0b711b413380c911793f7603088358f1e1ce641a87388f331e647ee83f294f3023c53c50598a0e104a82bc0450825415603e800e9f270be47c9415f871a057c0d946cd8bf61b324d2d05506ba0d644d2505593360d944e444138786104a1fdc00f07f60f0421f415b82b6003a829c33505dd41460fb831ea0571c54815504f83860db41c483be8317070c0c5504d866a0cbc177504b8bb20792824c0a9014e2472823c2d9050941161e9843e8bef0f4c2bb847e8be317c42fb85cc8d331c5c34c4925924a02944a45043852207b23ddc7bb074d2a4e1c882f2945f113c24149fd945e02a405389fc945f28bc0528a92a08308cc11e85e1040d40fe1e083e6a06b40d41d3503d87260e34179477b83a608f239ac77b06961cd43da43fb87860fec007482d8e6e2022398c731105940ee199832d05dd40e630985cc8fe320f43f848058e6a20142d85037838615ec0c550358f72211e42488468ebb20dc3ae477190521dc2819c5d107cd40c61558260a05f179c2e6502d862e0bca815c5ff0d9940a6170837103a609fa813c36b05e12dd65b98b75077d40961b882e1077d11f62eb85d908f904fe0e2813e962b2c4c58a83bea04707040e2891896f32ddc5bc83be8f4b1dcc40c87a4a0431a6c72943d587aa173280fc52d2035407618280f696332c5c58c83be8fcf11243f38248828b07142988144a03707140a2501987160d5a0d6c1c1071a06b280bc5e30b9940560598793202720a43a5501186560c7a807c5d90b9940361e2861708c91ec642487b08fcb0f1c3f2440b8786102a805c3091ff940263878687200f0e9c41088230f7d188e385870f0c451f9627484ce8e4b05643b987250fca1132802c3c10856102a3f5c8490fd5400e3cf880d906a2032800c7e708953ffe3d082469ffb0cfc17947958f2a1d8640c87608fb31fe43ec4ffb9f7211327fccfe904951c8639080009fef0a441254ff5806a02f27f9c1f1039e3fc67de878e9fdf006c7f6cfcd00023fae7db87708f53063c0ac472d8e5a1ea27f4c7a70e530004393c7290e4d3f9e2268fe58fce092a7f1cfab07e13f8639687989fbf1e641fa8fdd8e5a1f6a3a4c8370e913f6e283804502453f66015800e9faf00ac7cb4fd5831e048a3f1c8290fc51e3601281d08f0b1cb43c6471b8e361e140e84fd383a23f467de879e9f9f05c400d80a09f3300047cc81d08edf05c400d815701d21dbc3aac8350ea93f360b8815681eb03d40074fcb806e003a7e4c03704753f1e21586009f8b0a4c1234fc3853a07d27e0c171003603a27dfc00f04a2079a7dec8350f091d0641a87409f77112c7dcc0010fc63ede41487209f6b00940e64fb388d600942258fa907991f9e3d387918ff21f9a38fc71f0f2207ba7d2c71f0f223e941794fb189223ebe2268fad87ea3eae7c787e09f531f7c3e3c8350f8d3e9e13182469f4b0c240fa4fa38e3e1e440f84fa1861e07ca7cfc03d001d3e760e78f9b80023e663c288350e313e5e01a800e9f2b11ac1e84f93804207427c8c7a704953e3e41b87d28f4720a43d14f8d9f0e092a2e5c5cb1f17141c2684f899efe3e1e0fa8f858f423e0e41b87909f0312441fa4f7f8526092a7bec3f70879) (ReplayFast.packedGroup 6 0x1244224517ba2f61f528dfc527028d1eee41d87baa37b11ac1e891bb889646e626991b78a6a133a8dacfe9049146ce0b891b1814246be3a18720a35b0c1417851ab89e646a626984cca34f174c8d2c5dd0b9944a61319128a347006c39351a1878e41528cfc7230ee605528cec1b10189466e1b882d9077d46662f1840e96a32d445a783bea32f3fa4123519585ca1a528c9c5e1232530b620e8c2ca327087c1015035a06a1bfa8c8c0310bb21a6417482e503c5463e136809ea31b174c11784330c09456e8ad87e8a317170420751898bbe103a8a8c43922a1461e00c8720a30b1c848b487e3221d460e8c18019002a343a8c1cc390046301a8c0cf9b039945fe0fb8608a2fb0cc436447898f1245ee3d18248a2f30a2c0fa51778ba210ac1f2517589a645ce89a83d0a2e3139c267510f882a443a8b7c53509e613428b6c33b0d9145ae73c8291198d0c562f08314a2d344d41e64315844e0c541025167802a1c8a8b2c5e10552458e1118202a2c31b24304511b8f46446a8afc04722851d1e3a387cea2bb0c3c0fa515b8e5a091a8acc02b085a40fa8abc3290f8545562ef842b081d44261059108a2a70a64123515180561c5a8a1c5df2285453e24883eca29b005c394514b8f020e9a8a4c5350899451e2438faea28b0a440fa430d9f0e091a185c30d06161f0a8a1c42b0821450630286010676149629286c8a27f3f44123513d878217442e6513b804e01da89ccfa9089144de0c08032a26b1f1c0005133867e3fda898c01b0e5144be29a844aa25b0a44123512b88460fca894c20903c5449e2128c28a24b08740ef4fad89263eb42245123824e0054890c10f0ec21c8a88fc0150e3944762ec9024a2370cfc124482b905620ec37351198bca0aa488bc219040544561c981b4a227005439451118192027a887d049081d44361748698a2170854884c0170399441e39080010f463ef487dc24903a220a619f8828a1c70aec10150bb8192004c3908743013d42d618d82f2a167091c104828b040542be09b80f8a143201442750978bb200c41f45049890e1122812c03103cd278e03e8f9e924b1c447c783f291a310b441ec03b00e520de2388448905f19d433e862490530bd4178482389260fd240cc685101f19143fd42d585aa425a404c371215d201e04290fa8ca7194c46843e787820f9a3a7c1bd0e9d200e82489249003021487147ff8056278a3fcc70b21411c56386883c8d9b1c5436647b786664092361c70d0d851b0638686c082fb06ec0be46fd8e121bf237fc7090dfd1bee38486fa8d131c3c3444135837a04d2098c1bd026104ce0de81328dcf1c2c37346eb8e161baa374c70b0dd11a1638786848f03201c3c0471d8f6e1c723bbc7b70eed1d8e3db87628eb71edc3ad47478f6e1d1a39fc7b70e7d1dd63fc87748eb31fe43ac47458ff21d1239ec7f90e791fb641187ec8f57208c3d547dd905e1f723b9c8190ee51d5e40c87568ffb20a4407474390521d0a39dc8370e7516c640485b08ff7200c2d847c1900216c23dfc7ff0b611cae3fe85b08b231fec2c843a78f820e9a38cc7bf074d000638c80008e3b1cac00047118e3a00020d0c1b90341068e0dc81a2819b06fc06641a583720692383c7110e0d1c4e38990b4a15b071c85d508b8062422a855c3c1215941c61b590b2a0d70f0485550598e1e41c2822c04520b140ce294904482bf07040af4717878240ca06ac1c701a903460e380d087cb0f041f240d3838e034a0c4c1c30311061e0e1818688c30f1423041b5838206d20d8c1c103611a5e38b86968d2b1c5c34a46938e2e1a4a1f1c3c107c50fa61e083e8899b0f1c26643e187820f82208c3c3082110361e1840c881f0f0c20744cf878e133a268c3c709a111761e2845c88cb0f142324147838a051a0a0c1c50281050e0e2814288bf0f1422f4463878a118a365c7150d951b2638a86c88d8f1c5436346c58e2a1b120d7c1c1035d06ce0e081b28e0b1c4438247038e221c0a380c7110e011bce38986f28de31c4c37846ef8e261bba376c7130dd940361e0906a822b071408a482d810e40323e1c3a70b6220b43e147b98f720e9a3e2c3a70f8a1f0a882c5e3095e440e0208412a18b069c8314e6f80fa4312163c29d053239ba160c2c1075a0b1a880c2ed01ed43fe017800ea13b01fc84e50fd81060d5413050fb878a11940b080c4864f010c19350f9a0ea0fca87bcfab08991c8e3918000a1eb0ab401f8206a0ef41dc1f850f3804a0f3a878d075079903be0778306a1df07cc876c30905dd272e1e289caa1d701fc0625015a02a07d23a6c7f90e9943a60138fca9f2f00947cb50e789f60fd247cca45014a23e247bca41014a23da7ecc0391fb1439610981f2a1c7153c23250e1804a0f42075c00f01d6047286fc039001d437605480ab113929be53785eb14c9436e1488fa6952b0fd451acf8f0f4123a651a8a95014a23a2868d0d107e9205e4148816a1b33e0c3e450d7818e02f286ac54108991c9e00087270f2d434e00e81cca19b00f486650d18faa1bd441488170cad433e27b90c8a19b069c09150cb89f643261fa87d380021f4c41b871ca18f1bd432b50c5807a069c06250c38fc2195c40ac83710292fd6243844c97e33f7c0fa4a0597ea1a8434e8bf08d9f1b3c55d48d18c9a23440538a04917329dc4cd80911171)) (q (ReplayFast.packedGroup 6 0xcbc102530d86660cac10240c389ba109435c83cf261a17ba060c0c10012030a995c34f077d4ca603e81a7218a4c9e0b293258aea0632991c4330076103a990c89d020621c298fcb7f061e2ce2143c2ef06d20bca141c28307660a1a98ec5cf23494c6e24990c8a6330edc1d8832b262f07940ef85d70509145616b84c30d0d144628a85b50a214c561e183c50b3612ca989c0a507060692988c32d05b607dc11d530fa6220bcc0d6c1ad071a06cc282930ea6230e4c94e81b3261f166426847138a52148420845598bce011c2ac85570b2a140c209427d8b6612da13dc27d04f60efa1bac3750e254c363e6880aa61702042518460a613104c9358676a60f179c023927908264c162918442a1c700fc2f290e2a60711c422553018c2612a4230431d80860c74103475b8eb61f3a97fc12701c54bf610e80290072174c2f0919303ca400410283910656281297dc7d507e14be62218410a5ef000c0ec8202a5eb0974002800925ea080a938c5e524e14bd62e081e2a58f178410f85d3066e0cc496381e4a5e70b7405c80d2a5e309dc24252ef8b2e1c0a976c61707220e2455952eb8b420e52974c6710cf60b7c34c52e78c2e4b0c416840f08264ab62c992aca5cb09dc2eb8646a397167c8e552e38516097296ec0090006097c12e81e303ce4b5c1b492dca5c3185412e513988da44e41e852df8c2e488c12e92dd87160b6c1df52db8afe063296cc57b03194b5e0f3833303c54b5626884cf0a42144a3bbc7770fd149e60239278a5a7032403052d18052087496552cf807e179415d8206a59b15dc2df52cb83c60dc40f252c9843e17840f192c780060812962c04708254b0e0438460a583400410e85c10409449601491248e7f1cfc3e752bf883a0f3295ec039044a07fa8e6c5e723994aee0938062a57316542cd84d0a56f09841b5825ca56b0a8417482e50406002412e52b384524782958c6150bca19ea957c2eb01a54ab629190b6a557125422652a78bce011c95352a98ae211fa953c20325420982952c475085216fa951c0870c2e179c0238ab304064a8612e8389065a4a6a94fc2612536097294ec393022e167c0da52238c2e488a94dc2e106d60efa94cc4dd079d4a5e10f85e10c0d4a1e01f9286a52b0fdc259529396622b34945c1c7038a00e49455291968a05c4589528b80524a2a947c1711595485e0e081c5242d4a360e081c306aa0592945c21d00e14a260e381c1250d407601681c3038a4072943c2ad01754a1626b83d0a5070824940c41500f149fe01780f892cb070c0e280f88c83071c0e081c512ca21c405389268afb190432183750afa1bc293ec66324f70b7c34b52798bce103a93bc5c70b821a5c32047638ec61f6a93ac52124e7166c2df52718ce64434101526f800600447c7873b1f060fcc03181f309e604941848120a4db0e342cc8161036148d606a80d105ba48d2847c521211d409e1b89026a0570cec815526b8b3a0e52934c0c3017e167c08b839300fa06c21cac3950e05267630b826104ba0dac17182888dd711dc37548bb933a024404c88ba933b26740498884a4cf0bac06a52658c56196c34a415f8b3e057a931c5d303c149862ee868b0ce9497e2bd84cea4bb15c42bb84cea337139c07f80f9066a406a502ca05233542de50290b6a14f28148534809940a20223dbca050f6d413e502904e8b7f28142df43bf940a0efa349c6970d260b7c13ac27504b9496e27983eea4b3119c2438460a4af2aec5285255829a27223d7c0250f5e0f3a929c4a308c949461c386fea477163c1c387c295632614081890c93ef274c51d814b155d18863108ab0933f48ec4cf49f392e627dc0a789f2a49f029c052915aa49b00c40f1524b868e092a87bc54121ed49261e09214a48f13ec187879893cf279c53081051261491610481f095772aec0a589e0a487020c0b6524184d2441a91fc31f0cf148f62a083471fcd48ee0a689f4a47309b48ad5237863e0bba908c021242148d603f825ca46700941e65231808e0812917c53508b91ff63fe8624a45b082414591e0a457010c1015229806a4682913c20b0f314896042854f08c528b63688a2ca447021c12f4ab3810e0982310c6210c3e2aca910c6e50f853f8e2498fe2a43f011c208521d84da091a90dc6af0df9400601490008e6f1cdc2d85219841a07c290bc31b02354856018800ea427004c7f4521185f2073a907c7c70f3d19260128648a41b121c5f8520b8612482617a82eea40f18342e6515ba2b61122902c6110b9947968f28684a4070644059520180ce02f28ffc20d03e547f614e81f0a3f700ec20851f98076427a8fbc46d079928560ee82f092ab25540828a14a3eb02ec25b51f38e4e07ca8f8c7db23df004c38e51ed8e7e1f6a51aca35048d47ae3cb91e980261ca28f3c2ed03cd4796322884ca3c708748f0c0390405477e00f841b079a477683a83f0a3b7175c2e646f98c1a19ca375c60f08c11afe16b84c306ce15b40dd8843104a1ba437586850d121afc37c83a6a3b30cc436551d785ba034a03bc009000a034c06882e700ed06260c4818b06e603f28eac57b06da062a8e9c56f0aad4746040800ea39f00c41f251cd808e081a8e5c39703654726294852108152be657b8af90b7d471e3e983f0a38b10543024f8985e20bbc19f83091f11470e16e80d4a383) (ReplayFast.packedGroup 6 0x1eb4412877d0e5e0a7c3439313019a17b408181f300961c9a415c1950b6e0ebc38281c7038605344418587123e192c33789bf014e2394415879b138d20ae28f882a91cb070c1da85bb0abe1bcc4e4482b838e070c44184c305ae1c3c2de81b7100a1cac2d888250fd61cbc343849d019a17a42f583eb009211044dd4349838607041c389e0832b07040e18349144a065455b882b070e0e0c4c7858b152120ae0e183491386070451283bb032a2adc34a83bd15760d9c2b6864b038a256c3cd8ab90a3e0ca481581c711ba1b3c0db882b131e163c37f884f10a220143e284bd05962ad43318a9090570eec34a81c711ba070451281b70b16197c5488ab50596163425e87c28e9f163c928419b90561b0a0cac1c50692256c3cd8ab92056070c4e181c711ba070451281b7076a16ec09888e482f305e43e1413185ae147c19483670e9e066c0ca83a70ed604c23a7c3670ada130c16b851f06521f0c0c981710e9d40ae1a481c1144a070c1da85bb0e162392527c1c1144a0e045058aa291cb1bcc55d46e38ed614749de4349838224a4371814b0692147c527879b8b7a0ee4364476983820de45058a1286930704371814b038e227c1ad8929036e070c1a489ef00aa0b4c19290a1131e2394526870f20560de45098a0b149e17b419282d300aa07040e183b50776023c0b889f3026a0a243b481c90f36085a815c325205523960e381c1113e06dc1dd86950cbe162c51f80c1140612f4472837b15824e92850c929064a071c0e0814b113e0d6c0db870906fe40ae0b8933a86930704371814b12520d2419083291426293c505c5bd22f90d260e081c306920dfc4f0d3b5131d1ef62db83af0e09162e1dd86610d290d26371814b13c2071c0e0889f0d9e06dc0e183b50b760eec1a482cb05ae280c5268695277e192c3318661146628fc4c784c10b161bcc37f93ab21410d26371814b13c2071c0e0889f06b624a42de81b70f7a1d9c9de8a33069240ac52743498dc6052c0e08929038e227c0db89e106b61ef43b393bd14664efc52687b90f621f1442283b50b761bcc371835b02961b3c0e081c3076a0eec9d58a510ff21b9c356861f141627cc0e98281047e0d229dfc3bb0bfa1a629dec057277305c409a49e183821c3c3868a4d2752293a371c1c3076a16ec37186f313c14cee02a82d3267604d24efc04908811b8e0e081c3130e0df4494835d2772277c194851f0dc520ce32587048dc71c2c0e181c7111607044c386cf0b6e06dc1dd83af17d61c0c4c7858f0dc617a434c89dd05ae19fc81a46e38382070c4c3858f0e16071c44581b7277a277416b84c30f8a1f0c41986e30d854ef60e081c3130e163c38581c7111606dc1dd86950c961bfc425884f10a21cc43e286c305961b8c4d888050cc612f44ea53b9925216f41dc86cb0d9e2fac0e181c7111607049dc89dd0c3a187c4fb89a327762ba402b8055139e17fc4cb53bb8b764eec21c8484a777071c1da83bb038a01e41178288a773070c0e3888b038a4ea42fc8997276f01e402a8ae8a76b16dc1d787028d9f16dc1d787030d9d4ece0e081c302a2053c36b898ca763071c0e0889505ae289a4e3c1c1038628a40a689c6a4ab07040e19254a75f071c0e08895098612f4513865f143d247e0e081c3038a24140a6891e826305c409853ad93be052c52753ab829615b452849298382070c0e289290296243a9d4c3bb0bf61a62367c1c103861b3c4c753a5819a1ccc38c46cf8b760ed437993a527461b3a9d3c1030642452c0d253a58382070c36e86d324ad4e8e0e081c30da2495692a8a2aa743008c07083d0a73f14d4232539d85b20a229cdc34f05e14e6613381cc8b93172401a9054837706ec0df809aa72f0ab410153958c2a19d232ac2990ca9045e08b859f03614b0e30b92c2a7270b8c06a539188ee118a9c7c615056a09829c6d061255a46627e9cfd304914e2e0c8810a86df1bc41b7938986020bc29c3c571090547ee21691faa57f006495f5385892a3fea9c1c3552359417e002905ea7030d5491145a58b4a1c0a9bfc0290ea54df62a784d0a6f70ac415183bea6f30bc419582f2957b16d42098abd08194b7630885d725b943de24890f71f0149d692e84d124ea133a9bbc4e10e2d4dd63098464a1170f0484553738dd616542315371808202f29b7c5df08561744302536d843e1812869c27121a54dae3528bc6a6d301e4039802904692ab62f282af0ce92aa60e381c107760ebc06080bd007e0afa524c1c1038a2aa4524810312d1292e0e081c5155a292c081896ea6cf13cc08e53658236047c022850aa6c71a8c5845361807a02f29afc4f509ee2cfa9aec5bb227a17342e784849feb071c0e08ff4a69b4d345dd535b95ba108c5eb53598b7a071c0e2807100f200ac21e5357838e070402084a301794d5657f854f15dd4d4e20a8072a6a32c2c34e8b06a69f2d7434e8b58a69b153c5a5534b95d21a7457253498d422e2a7f8cff103994d1e1058648a68b1b543135343969610745675341959a082c598533f886608d284ac1c1038a42525cecba10d3a2e725e8cbd50d3a2f4299ecb91083a2b523bcc17d03421df43bc4af98b7a16dc2dd8af909ae2bfa99dc7670f794ce62c7838703454cde1b386e6a66b08142de85b70bce144a999c0a515e14cc639d8710a65f109420d8ad8a65b))) (q (q (ReplayFast.packedGroup 6 0x1afc36b8ab88df71afc0e081c324ad1bce1dd83af04be096c03f82c48dcb3f043aa80008daf07040e193ac8d9f1afc0e081c3154628340a689b48d8707040e2800302391b062ee913c8d7f07040e18169269d1af60e381c1147e23d40528a9a8d77183434585dd0ce51ab6306931c8d5712a49ba467f81922b3a335c3bb075e0af42f282c28ccf0b5c342466585ae130c40c45ff8a3e455a2fcc50f111116a63d8834a8b173ee42244195838607040b48195269d14763518b5a884f07041da85bb0776120c14289f48693125414c915a842f085c36b86d314a5085e5168a2483370a2c0e381c1090e03040cd41d7808202ea0cdc0a915dd06562de83b9038e07040db81c3076a16ec0e286cf032a066c0a8814f11fa21ec0eb89890e1e0b5c26182170692192c9da898f06fe1bcc37f898d109a211c2af86450e561a1c28f85e90d96262a1a4c217038606540cd8151038e07040a7887b03ae262426182d70e1e071447e85bd07720ed42dd86f30f7a26344c7855f06ba0dfc1a4851f0b150d260e081c5038623f42de81b70f860c84194897922fa262a10bc195038607042db83af0b0a263c38281c3032a066c0a7815103820ed42dd821706ba1bcc4c64217833606540a8814f0382070c2c2898f0b062604337897506f6192c0e288fd0b0226143cd898b065216a40e3887b03ae262426182d70e1e1b3c2de81b720120e9c2f485eb0ed625f41fb844100922f1c09a83ed00361f4a0ebc1950336053c0a881c103860eec34a81d70b0a160c4c7865f1301075e0ca819b02a2053c1a481d70382070c1dd8699077a26341ae855f0e1617a40e3887b038a23f436785bd077206dc40285b10f82210c3ce876d0fba1b9c10b897d00ae109c1e4851d0b171b244c5451d838207140e188fd0b7a16ec19486ab026a41cc4c14217869207040e183bb0d320ef44c685e9038e21ec0e288fd07720ed42fc93bf131625c419486ad00aa0b4c10b8977026a072406b8306869307040e281c311fa147428f897d0bf2262a0ebc19b038206540a8814f03860eec34a83bd131a0d74385864b038e21ec0e288fd0d9e06dc2d584bd098226044be86bd0cc617e44c7897513160dfc16583292069066e0ca86cf038e07040db81c3076a16ec1dd891f069225ec44a858b0f36271c194819b0b56130c25e8a27143e1a5435e86630de6192c4c789fb24aa0e1416583672069066e0ca891f0f36271c28f83290b1607040e1834912f615840e38895036e066c4c785850b621db40eb93bd0502286c02a93bf13d1075e0ca891f0f36271c28f81b70382070c1a4897b0ac2162c0cd898f0b0a20144218831109e0ca436783b50b7617fc0eb864b0dfe1bec379839d0d721b9c92a45ff8d5e1b020ebc1c1038e0d2444a8195123e070c4bd879b138e147c2c58561036e066c4c78585144e201436783b50b761bcc0e081c3131e495435f867f17dd066e2db83af0e0a162c0ca891f0f36271c28f81c103860d244bd8561036e075c2d8876d100a20c419481c7112a0eec0cd86990bd20ef436192550d564ef451086bb1435066e0e083490bfe287c325858b032a247c3cd89c70a3e070c4bd8561036e075c2d8876d0e561fac40288250652071c44a88570b7a0ee41dd8a272762066c34393bd050217b450d804913d208f422184410bb20fac2f1849d015227ec33385cc8bff192c2c58195123e1e6c4e3851f0382070c1a4897b0ac206dc0eb85b10eda20144128329038e225442b85bd07720eec35e86650cd6289c9d8819b0d0e4ef42f68a1b13d20a04024823d201e110a140c76d2771075e0ca879b138e07040e1834910ae1b3c1da85bb077614dc2c18a1f0d7a289c2ff87bd0cca19bc33586f317d62f545f392550c3e2acc2f689f30b9a27a40eb82808c3b07041fb84a1143617ac5e545ff869207040ca8583143e1af42db83af0e0a066e2f483490382289c0ca891f0f36271c28f8329038625ec2b081c7112a1b3c32585dd077a145492a881f06ce20ec0cd87f90d561ab430e861f1442282450e85ff13e51af61dd865f0d29162e0e08349076a16ec385858a8d7707040e38895038625ec2dd809120fa28722fcc3bb0bf21a622ffc3b50b760eec14484850ba6074c1e986048b171bcc5154349876a16ec37986bd038e070c0ca814d11061aec4e284c305ae07042c5898f0e120d242c3891f0d9e06dc92a855f17d62fbc30f861d0cfe266c4de8be70bfe271c194851f0f86201437288310d8517fe0e381c311064eec574805700aa26ec2ff89928d7b071c0e18195029a220c35d89c509860b5c0e0858b131e1c241a48587123e1b3c2de83b9036e0ed42dd864b0dfe213442786450d0e17a437992550abe201428f86cb138d1aee0e081c30b16263c3848349038e06540a688830b0e247c36783bb038a1a5434c864b0bd20ef437f92551096213c428855f17d61cc435d89c7275217e49db89928d77071c0e18883036e0ca428f86c3100a1b9425e87c5137e0b2c33189a88b170d240e381c3032a053444185870b7a0ee40e081b707761eb44e286950b16197c1de89a9137e030447292550596029425e8b030e162c243648b07138e1aec35e92208f5b0d240ca85bd077220ac3de87ad0d92271a3d6c64b038e070c0a688831352029426182d70e1e161c48f81b70a3e2394402872b0b62) (ReplayFast.packedGroup 6 0xb4c30d82810dd2064c41f876702650e7e0e1855f0aba495431a89bc870b01541698325864a16c439780cc8503071c0e188830c3606dc2d684bf137a18e431a89a524aa1f1442286e882f31afc0ca81c70382070c44a897b02f20e7c25f84c3143a1f04513417983820e144f4813101961afc0ca85b7075e05e49d7870482f3247c0e081c7112a01540e1897b0ac20ca428f870d0c3616dc0db83af0502209c2d88583143e0e8c0bc8a26874717b482c43858382071c44a86bf032a070c1dd838527620b4416589f313f618e450e84bf073e0e943308696870b032c0e081c312f615840e3889502621afc48f83290a3e1c340ca861b036e0e8c4c78585093a286c29b8581073e12fc26184bd143a289c50f86390c6a49f44f9925513f60d8c37483850f750e7e35f80cb0382070c4c785810b0a25ec2b08131123e147c38681950c3606dc1da85bb100a210c1cf4581876a16ec37893a28a6f07040e38895036e17a42fe8536893b015c26082810b610e8e06581c1038625ec2b081c7112a04c435f891f0652147c38681950c3606dc1d1849d0bd20e9429bc79d144d0e962db83af074912760e081c312f6071c44a85bd036e0eec29b8a270d2e0e9c32593af0cc2287c39585b113f61fac3b68281015212749de804907d6110450d45378c3616dc0db83af093720cc33243a383821afc065891f0262065430d85b7075e16ac29b85830b02287c51183a3074e289c38281c1038625ec0e388950652147c2de864b0c3a199c41288270dc60a044ef8a1a874f0eec32f8696874707042d5861b0b6e0ebc2f483a30d12289c1d2c68b0e090e8e0e08539038625ec2b0861b076a16ec40f883b073f1fe41bec6f124a904c635f80cb0262053c0e0814d0f3628a2098c0cb0d7e1e6c098434583d207040e183bb075e028c14e82c512e9093e00f9172826307040e189c702a2262a065c6bf0b7a0ee40e381c30262270c445824f05a60b5c4cb876b01961b3436b40cb8262093c0e181c71116032c1698997059626c41d281c1130e071448783b9075e147c1a281330202040c82889b8868b04c412787ad0df6070c0e3888b05a2268c0ca86bf13860b5c3b5863913a615a41d1861b0eca20ec1cf86e8864b06440cc88490265032e0e181c70196222a127c7d3049d0c86220823b047a179c8ed424f8642070c09886bf0382071c44586fb068a15a42b289f713ae0e7c127837d064a03321bec1c50386243c0e3888b00ae012c4e7916907a62eda192c1c30262270c37d835d0e1607044c3837d038a243c2de83b9036e1d4419283a6849f126c0e081c30d7e263c1a2839f02621bec2b289d70ad227dc4c381c7111621540ca85bd0b6e16ec1dd83af0146064405280a7168226c44ea85af09720b0c25b8045212a488c127847709da032487487308b5f04c40e181c1130e071c44580a713aa02944d886bf0936263c1cf83211386065430d864b0cc61d3c8f2876a8937070c0e08131130e071c445849b13aa16bc05289b10cde1ef22d7c1310386126c4ea86fb068a15944eb81c10d7e15a44fb85a713860d743858321130e0df40e2890f038e222c0db93a71372282c36b83290e320e9c3998781019a06940248057020a273c4ed83f72065126e0e181310df60d142b289d703821afc2b489f70b4e270c1ae870b0642261c1be81c5121e071c44581b7014e4e9c4dc8a0b0dae0ca438c87330fda03340248057139e17dc819844507d6126a1a2c6fb068a0e7e2db83af0382070c35f86fb0262270c3698703131d0d160e1813113860d7438581c1130e0df40e2890f032a186c2de83b9036e1ba442287c5064b0ca436486d68643070c09889c30382261c1be81c5121e071c44586bf032a186c2de81b70b5e16b425f84c3097a27dc3b589d50c7218d437d89a5068a1ba442287c5064a0c84194899713721b5c2fd91d8868b1afc2db81c103860ebc3698217931e05e632f870482631afc0ca861b038204c4494814b0fba20640bc839f068a1da436b851f042e1bec9d587f9108a0a0435f8131029607040e3889f12521f7440c8179073e065430d8345042e4eac37d87f910861b8c51988410c8a0dec50183791426012402a89ef262217a42fe90590ed5085e35f8131029607040e181c7113e065404789f30c7a085a40cc1c703821afc098814b113e0654387870b0ed6294431a8216901f198438247dd838e070435f81310296227c16b876b032a070c16889f30c72085a0bcc6bf026224a40bc851f0f361b5a0bcc1c10d7e04c40a5892902f20c841948a1314161b5a3e9c3b50b761bc210bc091147505e60db813106b61f4c3e288450e3219140e381c10d7e052c44f81950c3616dc0e183af02f2169c047809113e627dc31e86390df61dac37486671066085a3e9c1c703821afc098814b113e06540e184bf098627dc3b587c18c72023c4f94131838e237453c81c711ba065409882d70f8104c63ee86fb038e23740ca81310f832adc31c87d282631c2c3e081c711ba07144ad81c1144a1afc0ca861b0b7a0ee40db81310dae1b2c52785e920b2209c3e2832114161b3a3eec1c711ba065431e87d381222aba3e0c1770d7d1ec616b84c3200d1eb60e181c71116270c35f819505a20b5c4d186370ed51e76261880f20b11dae0e081c313ba052c526473195d22b9c37a8ae28daf)) (q (ReplayFast.packedGroup 6 0x1eba368d2ad08c91b3e64884dd19b5051680d81450a4e102a366c0f7203e03fa35fc4d509ae3252344c4670d0b10548b445ff85263e220dec1bd0bfd199e384923a837f06fc3d840c38032030a332c38926550b5638682d48643175c19046618bc64c2232fc08725bd1936043899c8c6f4a9c8e642178bba085a1a2c64b068918d600e93988c5f0cb498c461d88ee4dca2fdc013222117de9c992348bd74a8c8e645b18ada4cda2d7c03f272d08e63079390846f08e41db82368b5b185455645ab886a4dda2d3c27725b9169630692608b0b164c847458185b249922afc0392581156e2e992c88a6f01fc944451f80fe4a1a25fc5d3252d12f615792b0893b0d54921449b8bbe46321d3c3c710010e9601d87fe859b185c166438f871e1c1a08bc393022d0e8e03f938e8743011484a439f81024d5a1cec5e725890e6e2ef9322870b0e6c2d243818bce487a1bfd28b25f90df6041928c86f30e3c97743658c2e2aca1b0c5d9239d0c560218314864b119c23043218c2209dc0f081e7000a00a412e931105dd0b4e00c8425079d0b4619c8142859b021c2314281878640ba10bc68b0c05065e20d9232832b4c34177419389320a745f84179869a4dea0a8c4fb07e5053e2b986f0826b0b6415e4133859a1a1a098ccd119be124466b40d78b6e0ebc2ee8704819716dc0e081c3075e065430d86bf0196035c0a78151026a263c09981310b4e16ac2c189810fa626341ae86e91082191438281c3038e070443d864b0cbe199c4c44133876a16ec37893b2826307040e186bf026a263c09880cb01ae053c0e2815111fa147c0e3887b0e1a065430d85b7036e0ebc0bc839d06f625d410b8133131a1ba442188050986203c4c44133832a04c438686bf0196035c0a78151038207140e188fd0a3e05e409a898f06f225e41bd8975042e0e840e3887b0c3616dc0db83af02661fec322819312fe024c0cb89f2832704cc30d81c1038618d4316863d0326262210bc1c103860ed42dd855f0de226320c9c1c3038e070443d83bb075e0e8c34289710c9607dc37982be82f307040e186bf026a263c09880cb01ae053c0e2815111fa147c0e3887b0e1a065430d85b7075e05e4413819313e60d6416882170b5a157c2ae898d12fe18d44c488330d09085e422861b038206dc0e185b10dd204cc4c641938386071c0e0887b036e064c2d884bf098625fc31c8988832707040e1821682f304c435f80cb01ae053c0e081c50386054447e8329038e21ec3868195036e064c4f98179042f157c2ae898d0c7a25fa0bcc6bf0386070406580d702a206dc098870d029e071c43d81c511fa0ca40c989f3026a263c28f81950c3616dc1d78179131a065e31b849b1311064e1ac82d10f8905e609886bf0196035c0a781c1038a070c0a888fd0652147c0e3887b0e1a065430d81b706ba1ba43e2884305ae0b44402898913e612fc31c897e826b04c435f80cb01ae053c0e081c50386054447e83290a3e071c43d870d032a186c0db86dd0b0a0dfc09a898d0abe0d743748843108a20143e284bf09860b444bf89890c7227ca09ac0d706fe032c2c286dd02621afc0a781c1038a070c0a888fd0652071c43d870d032a186c2de81b7026a15742ad897f130618d431e898913e60b5c1ac87b10f8a17a42f5885112fa1bfc37e83d30c9a1ac421e898107ee261209ac1950d7e032c06b814f02a204cc1bf85850dba04c40e081c5038623f428f870d036e1cac423921a8267070c0e381c110f612fc261897f0c6a262206bc1310d7e032c48f83290a3e1c340ca81c7036e070c0bc8587029a220c06b89c505ae130c099899b026a0c942af855d24aa18f44de41358386032c35f8179029a04cc4cd81c71106035c4e288530b0e04c448f851f0e1a065430d85bd077206dc1dd804900aa015c4c989bb026a4954317863d137a15743ce85e9064104d606586bf02f205340e1891f038e220c02a8993009204cc4cd80d7138a130c16b858702620ca428f870d032a186c1dc81b70776157c3ce85b1026a17a43e2823d06c2074c4d941338d7e032c099855f0fa64952099c1c70386032c35f8179029a220c06b89c509860b5c2c38131123e147c38681950c3606dc1da85bb0cca192c099837c826b04c435f80cb123e147c0e381c302f2053444180d7138a130c3868587036e16c439781950c361e742f48329070a264c16b819707060e0406689a90d9e012498841338262147c0db870d06521afc2db81c103860ebc1b2923b0e0a263a06bc1c70386032c35f8179029a220c2c38131123e0ca428f870d032a16dc0e081b7075e0e7c0998993032616c4402876d1086035c4cd82d1050226f431a821724aa269436887c3131e0e0c38286611351035e1cf81c70386220c48f83290a3e186c1dc83b5077618dc92a87151366074c18380d7026a012402b823d0bfa26ea140c1c70386024c4414217873e186c0e186390c6a269437492548327032c35f8179029a070c0998993038e220c098891f06521c340ca81c1097e12f426089bd137e26ec31c85fd13360e9c168898f070e16041404133832a1afc065814d073e071c0e188830b0e04c448f83290a3e1c342db81c1036e0ebc1c284bf097a26f44df863524aa04cc3688216826705340e181c7110606dc48f8587073e0e1425f89bd0c6a495431c89a500aa) (q (ReplayFast.packedGroup 6 0x26ea3cdc6150f35085e2e782168c3b183c30e48d1805623423b2c5df0ec91bee2ef86faa42f010c90b5221838a070c07c8b12a43f0f1402091d0a43710bc85b5083878a420a152c2a5077d01b602385e700d947e6032889ea3cb121422f51dd894246628e7c425042a4b4a0e6c20d03994186250906091cb078497b81e28a6f00fc29b88e48f77178411487baa38b3e6c88451b1878647e2847c047211d062e80d85b9031546361179187805207928abc07f04bd239603f88e48da3020425180410da1423e1cd84330452009c8474821878a2082881c4a322051a2e3458600a0e73e3c7c183f120e607c2894c46d22e5199e17a8666a2230c3c8a2424583ca079c1048263048a07c2887c60705d21a52882c01f0e3942ce30786130d2942861848ff092ef1e2c3cb8976a12b1e5c8fe4fa39f461c42847c20325e601d283ec59d0e01151e307854680db12bc882806d260a103a83ac5351f9941ce10491c49923008c6484f4f85ce08d2494c9290d163d3a82ec2630c8541663938fc2a0a31c9c8a250358862103270ac127021d37966f282931c2940be2a980caa0570064394501f832205622a3c49f0b7e11e42a38462a01f11b41338bf8839b41b40e64977841a25da804c79703e5401e1a38ff69fe306447c4cf890e453ebe184811e8da3103c3688412949b064452687229f27007c3944f898ec204427acd28b1eb120ee011883a9eff0a4c39487970f4e3dfa368c39f09461b44985473f8046109410982d30e7e4aea4d8c01f13613dfe123912903e13d761a38e4e9eb715042254f59a5a2478c10e9001040a079416c8391261a0efa7abc4af07353d4e9868a049e9f12bc15d8661259d1da630987689e7f09243d19186908f211c7ad4845908a1a6c3508f589d9749140f14e8f8e4e4572744c49519a1393e7f48f7e9c97392c2e98f1c9c9b08345574e2f9fd23fda70bc0191bab10948b44dbb882a134c1e74ab785160c248e6475b804a1d6a4c3cab7130d1d6e17c84dd0eb5337e13482468eb711b43ad4cdba16618d266bc425024e085482e4cd1853201ea648c42525752d0676585cf1d892aee3f191869573339c2e78ce0956f11ac54d4ab58532092a056c263011e097414580ac95670cfc7f54aaf8e4e47f2556c4ad0b7d2a8e3c58a9b8f9a1e44887923295231e5c0fa4a798e1a3ed23a3c271004611cc0b8874707a1260e394898294a71ff41e84a518d463572527c299232d24a688284af05764b3c871806d125249a2036d105095e0aec96790e324d201b42074a4d8ee6056251fc391057928ce2328a3308c106160c280fa947749b48754a33889e49e4956839c945b108c093821300c528ae10981f094531a6c7a94a2785d60ba403a4a2588d6288601184dd22e5287e2498ffa943b0e340d84a1b841a4602509c4931f5d2836279882292f325e42e885d51eb9282e72985d71e7d27ce4f985d70b9e3962504cdd50ba6383a501cdc10b9e36ea4fdce8f0b9e3a224fbcecb0bae38e24f9ce610ba63d724f4c9f30bae27a24f9cf330ba6393a4f7cd550b9e353a4f4c5cf1c99278679b85cf1e7d1d6e7e0875b07a1277e00f89dd883645a24ebce610baa39124eac26d0491262e0c8898a8e8f1d1c050495b8042256a4e9c01d04ce3e624e7cf510baa3bca2d1c5a3036127261388f98938f383c2e78e16938b3d3c2e78f50938705c42398271236126fe1068634937b37542ec8df69377007400d8d0e937308347f89218936b099c7c949b385f21b924d8c47322e526a600f8e2e934b007c00d8d209347007c00d8d3e933b034c038480787460ad425488069337135c26a8d54923f247c72c499788e642f24c9c749015d263e11d81de931b0a7403d498b89f604424c4c46722d1261e134878b0f4e42cc7da49838f4e44b24bec499219125ee134912c92f33bfc2e78ef892ef0734386921892b70be47cc492985ce227a48fc5d91df123d62e185c125d123962e185c1055a43d42d792a1213923761048070913f080c103832d0479220e0398071082a082432448579e3a173c7904855802a107494c4853883a0fc2168c2d100e921460fb884f8a6201c23fec7fd0f9521361a391b4832f106c8ee81969097107483b48498d3a3bca423c69b1eb121167ad869d1ead210e16e83be907f009410a883b824e1094169873f00c520ce00b8021181920c6149919690571a6433a4827a26a0b4a1cbc39703611fbe29e84c98fde1322412c4f707e5207e18882068a6304fc0a1853100e920662ca91d2901f170c1a882f307220982402c34d06e2097a400c3350a4e406a3ffc2a904011fee18882008ff3148427846678412073a0dcc1b90ccd1fb624f850315791b3e20e83f28d7f1afc36747dd87121f723f5c5c10f891f761c591cc8f8b13f438984cc8f8349cc23247bd8b6616d427847bb807208123d8c32f02851eb626687ad09a11ebe0e281c301ed1eb62b784f08f3b13f421783808ddb15cc376479b855e4ada3c0c2c304051db695c84b28ed70abc1014769894211949c684608ecf0a4c90c4765808a10bc28084108e9f15bc2bb84628e33170c2e0842f0be616fc2cb86708e2b106c1f9470d84c64b8a385d27508c91bfe1e8907507e91bf62b785be8df700ec21984108de714f47dd46e986aa0bc2371c04508211b760e281c301f62baa36bc41d0416) (ReplayFast.packedGroup 6 0x1b2c35c934b084a2f943508be694b316f41dc916094a3092457a49fd837e16ec1e4847f078a0ed41d7800f20f624ce22b88e986ae032a35cc3b9077608ec35c81bc8e1f0f148ed41bf88ce06fc35fc01f22d11ae61d781350ada2bcc5808213159115b60e381c113f90ca62de83b90d96071c0e08ac915be2b9c57286b911d106fe1da83bb050a09fc8e886dd079216f423385bb08fe18c41e28263277e01048ed8409203a1eb49de80010e8245cc35f8a510bf62b720dec1c70382070c0e28a67126627ac4ca8a6b14d222a452c870f05ae0ca42b6836709860e0c0de81bf0b0e1634537844f14c5474623385bb079211fc1da83bb050a18c431c86dd00060f1413f826323a2074c3d793bd0d0a0f242dd847f078a474410f820923b6000c3d793bd0012119c2db83b9038e07041dd83af0bbe177415f82f105de0cfc184831f214612e49dc874b03e61e5c3c987cd0f460f34124933c8e972df4569874b15e547462de83b923b645862ef843f22c11b7623393c30db92f8e1e291d0978712a415f46dd8b7a16ec1e484f1003e0eec1da827f0dba1a1401481c7038a01cc03c803b045e45cc38e84dd0f9e2f0c85e8be28dbb4a2c01483b9038e0ed41dd83af038a2c5c58a91690e5210543cb807300f200d410481d30dba0a440f853c387760ed480e827ea78313c426751dd808e47729dfd32f15be10745de53bd8032008c56553bb978a1a6c5e1474b893210743a553b98b6e12e41e485bd087e071c0e08bc115c62c1420e89fd93fa1d2c46280ab112d1d2e0e381c10e954ede2db81c7038200fc05d80bd057612c29dac535067e032a9d9c0bb0182010425853b1a7622f0457d834917214ec61dc81c1076a0eec1d781c522b62e6c5bc8af5166a125414e8fad129204144ff515ba7622c1457982930922456a9d8c4930692456c1488b869107071c0e28037110546362e9918ca3a300d48e853af885a10ac11d51bfa37e4bca9d6c2fd05dd4eae2e88606a75307ec17753a785e6010c1d6838b21724a8409b9040a74b106c83c53a3a63a050a9ccc03120964a6c0f353978b2e13429c8c4d1099e14842cd8512a71f4a8410180470a254e3628987aca6ef000c0fc81dea6e7020406253578a56133299dc207007208f2102c20505b6081a99bc221054e4782995c0470552080c1748660a64719cc25587028e0f1c14383859d09a14c76293852d099903b629680ec9efb148c7be507f85ce03522bcc5d320fd0e4e29085790b7d06be1c98121035d4c6601b811aa0f70f1483d53138bae078a988c5c10b8e18fa421c2e104fd20e61c888428b5316a441c530987120c7a8eac5d903c5056e0ad91d4a60b0b7412e52fd80fe0d5487e82f1140a097a88bc2730456078a7acc5e71eb1421617684d1099e03cc0b4816b00fa4a7281bc37303193cfe1b992d88227044c0074df1865e37c2771c32f21093b2e00d87109d0f084c211924699230a4c0f8496380063b2a41dc2a7222d20d639e87cd00c60f3c09284d301f91b1e8728213106a324209fc0f7206e03f2061c13f01863a1a0c3c33f05e104fe0188eed005231c40018bd505de0bc41888317027e09ec41d8f43232611cc70b8f3a827f061c84d8029005a0bbc188813f1e9a352c6388daf024e00c477681e124c6175c7a58f3b0d8e3d0c24086b908e6258a41dc27b20e1061e0188eed005231c40168d4b0412087c79d81871076426c6d7418789ba3d2a061c2ef05e2030c6d78309030e3b8c9824187805231c417782f1018636bc0168d4b024e0cfc0188eed04c64bf41db832f030e09dc79f8ebe9c17177c2e6418786d63bb46a58f4309020a1423983551c16061c0b88908a5fb0e2418492fca60b00c4776802918e200b46a592631e963cec39fc4dd0e7d030e1c4830900623bb40148c71005a352c84d83131d0e3d3477192fd24c63d2c79d821301854bf60148c71067e00c4776801117aa098c13d836b1e860efc23982731d7e09243d087a71f061d143e681f3231e01641e64ee3802208248f94df18a4e4212159d12322ce0c243ab82ef05ea039a076c0ed02850a9615982a48a7f37c4771853d0a7e3bb2771cef70a823b8a6f8cdfb1be614ec6f852f5862e0c6c0d850318c2e021c1a89030a5e7010c08d52ef8ff2133a825c03120954b9618b81fea4eb1d3c93a52df8c224b9296ec571089e155a969c00504b94b4604392cd8c2e0972964c31100864ae417748e585422392962c0450ed14b063f092bb902a431a808c2f320220bc295cc313066a046a288c5110a1e148c20752b18cf619dc2ee8698a54f05941c982f291cb086447245a38176168c05f52a3851218441305289807e07fa472c2732512171c2e188e4a543010c18d81fea52f0d540418258a51b0d44381528984e60a8497a528787220b7c1df4581843e174c0f281e1000616048c940e7824e0054073468b8b9e1a2a385c5c70e16118a93ac5210f8149ce2b785210b2616fa932d265207d49a6236844aa4cb0fa495684cea4c316542df5257a07e0f9429092cc94a3135426b8a50a4ab14fc52652518416442438681f0a48b0bd412e82ef05160c240f6524384ce260a91dc5d31d89489e20e92269253178c4944547810a151a516c0151459265e00f8996837f1c3c0df508f8bce423a7acc0391eb148d600a92ba900f184c40349bb803e))))) (q (q (q (ReplayFast.packedGroup 6 0x3edc2368097171e2a7601883e5082a471a31cc5b7075e18e242cc859092616dc0e081c3076a0eec1d780a513020a140488639146d21662498858952f00dc0394859838e23240e189ad0b6e0ed41dd83af050a024454b86398c721c0c33b434983ae192413185b70772071c0e183b507760ebc0e284b1057e2aa41a48b9317362de45c88af514c60a744d688c90192024456a8b3d1fc600a49a943498b6e075c2588aa907760ebc15f8263038e070c42c8349167e2f045c38b0509260a4454e4b3f86920eec1d782bf038e070c5318b3f15e60a4c54e4b3f87760ebc15f81c70386299454ec9ad0122232242cc5b709622ee45bf8bcf15fa126414e885915390d268ad8afb06922f0259ec3bb075e0afc2db84b10772071c1da81c517262e6c5bc8b9115ea298c9d8829d1fc600dc4a488c900ae2b5254ec1c70382070c0e28bb916fe2bf424c829d130626b44a488c913fe0c3406c804b02062c7c56d90e916711c7e38f87a094db2ed43518ba683af075c315c5b7076a16ec1d78a6c83af18ac1e18649076a0eec54e8b3d03ad2a7631583c30c920ed41dd8a9d170e2cf62f18a8c96630f0c2f18a88953b192480e862b0786098c54e85e3153f2a241da83bb05092a760e381c517362c9c4c18023002a2eb44688ae2951b0a14544c60d23b529be0e381c1095e4dc20ebc1c703820eec1d782bf160a01f40eb4a6d86ae23a62ab80ca8c5729b4315807d075e0ed44748a6b86ae404252dcb9f0d462e52474c5b7076a16ec1d783a10aa623a2315c2630c56192480e8a5b14d529b6131862b0c92407452d83bb075e192c15f81c7038202ec535caf515e620c65758293048e1e847c187a7038e0714889883119222b2400888dc94b700ec0208ac915ea2bcc57580151061194e32483b50776476c142462b8c960f0c32483bb14b6194c34b91950bbe18ac8ed4a5b94ca16dc32580a3096e0eec1d782bf04c607040e280450742046c1848a5b05e20cfc53386bd14d63f0c5bf8b810a762e32535c7930f46090c5ce4a6996fe2e0429e8b4494cf16dc2dd855094b70c24532864904c6071c0e281dd03a601c452d82470f421e9c7c1879105da3f0c0658b7f0a6a4aaa329c3af0b6e192c3828a65014612dc1dd82bf0b7a0ee40e081c5063e194c4a489ff153e2a240818b3f0d661b2454e4a6587720ed41dd83af14c9296e2db864b014612dc1dd83af057e0ee41da8b9315aa2de424a829d14b5194e1dc83af063e071c0e084950ca62f4c98f8a8c94cb0a6414e8b7894b7071c0e289491192015452d48cf967a1a6c59f46bd838e070446786bc94c7124424a8afa94b32e5c2128ad4931b1e8c0c3c1870491257e14889b891db2e0434f8b888e1f121c7fa46dd8b6e07040e185bb0d0b15440b34649876a0eec13f41bf8b6e16ec1288083205d035e0df83c90b764bc4131846701ae0ee41da83bb075e18ec5b7869d16e918ee01281c7038a03d41049180837b12641fa40f58d0a01e206bc1bf037a185c1e283c90b764bc41318467038e07041da83bb051218ec07a80d70a3e1b740e381c10a3e481414085e1277e192491982150f961d0c38740d780320ed41dd8289078a0ee41d78233131a2dd490280d71baa2daa06bc3c90b7a071c0e286ad01ae177c5b68b71087e2d9437a841d14da23b402a895e931b26344fed3491719263600c826323891c3e2fd8b0081eb06f407a844f0e1d1f260e381c126c11c3e1e485bb037e4bc41da83bb051218ec0de83c5240a2b4431c8617010e1c3c56883b9077608cc569802507921ca44bb8a5915bd1c3e01283c908ce1c3c56f9307265e45a2387c617078a17849ae46dda1762bc235cc6a115d118f657d8a4d166d0ca630b83bb06ca0de495841bd879216ec23f40f5837e20b424381c10386032c1288167049a0f242dd92f104c6119c2de83b9038e0ed41dd82890c7618f431c80f5073e147c21f8233037a1ae419441bd87760ee411983c90b7a10fc0de86b994b21812203cb7107db1a8c5b441bd87760ee411983c90b7a10fc0e081c3277e06f40cb864913d62654532814d168506f65b593471705065e10a821316bd03d607a882d090e119c0de840709aa0ca485d8af11602065c57d432995a22b7c0cb8ad8837b0f1490240f58c3620b40e083c908ce071c05d90830066272c19480cb0382070c0b383c9210600cc0e380bb105a0f1407a84cf03790ca62de84d50792110c0088487038616ec0e280fb09a613ac26884f308064efc19483cb0f921f2c7c7874307da17ec57d44d58b6e177c2ee84b8837b0f2484180331396004419f84670b7a0ee40e081c30b760eec0e284eb01f60bd4176811b208207fc52c84430d961ae42508453277e13540de832916d2082c5c046b9890e0ee41da83bb075e114c26a8bdb17022d444c68b3a89ab1ae45988b3326822cf426a8f968d73000439c86b924aa2d0c56791cf16a51ae685d8ae888a74d8c57f41bf879207040e183b50b760ebc23f81bf089e114c065863182ce0d5a0dfc1bf038e07044fe8005017a0eec1da827f03aa1b7414286390c6216ec1e4847f0b7a1ae4387866b14b2179c22193bf0ada4d4235cc3bb076a09fc2dd83c908fe0f14142863123b606fc0e381c113fa001405e83af026a0ed41dd82850b760f2423f827f03aa1b7431c863d0c3616f41dc8a590886) (ReplayFast.packedGroup 6 0x74c26884cf09e6134c0eb82c796561a6c59441d785664d2a09ac007242e192480e81c9026a075c9498aed16722c3459b8b3b092600549af90c883af192480e8007242e04d42de85b70a2612cc94582c703ae190657386a315b9075e27c901d0c822c7c575849303ad190627c81270c82114a27cc4f709f62f72163cad915f62f1458e8bbb024e13e432041358b7a001c90b85b70a26192480e928b04c6134429a8a3515b22e445dc8b1d002a0b1c2f281350ca618aa51ac649203a16f400392170b6e144c2688535251628d453284fb17a62b9c5848b2b092600547fd4a65800e485c4674a358b7a001c90b85b70a26134429a8a3515da284c59c4a358c9240742de8007242e16dc28984cd09a212cc29a84d325161c3c3208a1312b32b6c0938b1e8e1f2b241598aea83a719240e9870f05e120c641893bf1745254e2f28a88904b2bb4564912315d50b1e57d93851781075e00990c880a301445e540d9843e178410040518b7a16dc1f58423096611042b6404d92ae254c35889588017071c0e28051009a219a003c649203a075c0038009000a07140e380d900e2074c178833f04c60b1c5c8800b16390b1e0eb800700120b1c00281c5038e03640388a3500e61054104882516762e049238bdc904b03643248007000a071400481c700e208bc163901d03ae074c51a82f1067e01cc20a8263104a299459a800b1619299627b90ed069120965bb8b3322f6209251ac5bd0b6e07040e2850b023903661638649203a001c0eb82630b6e0ee41da85bb07760ebc06c8b7f16ee2df458a8ad3002a1c7439487e90f4e092419f80cb0a6a154c226807d1307124c57940d9858e192480e800703ae098c2db85bb01b22e4458e8ad9002a1ca44c187a715f6092403e833f205d036632481d7000e0b1c80e800904c616f42db83b9038216ec1d781c501b213bc51a8441211620c4285811d063e2cfc179833f04921e843d38f8f0e520fcc9de935f174d28d60068649076a0eec2ee8a8c93ff08240e990ee932b16f41dc81c703860eec0e2823b08822b64442890700aa2652418d3bf1752108c56b43498772071c1dd81c5041208ec9a98798858f0b1c0038009000a18ac8d09350858f001c00481d704c607040e280a3058e046c08e830909e62e741a4880316fa284c41185350faa446c065434990062dfa163c1d70b6e0ebc00385bd0a26404426881630111036600381d704c600241a481c1038a036408e883109e62dfc5bb8b8716fa208c5328a3481b3071c0e085b709620eec1d782bf018200241a48a63167a0364163829105322e1a163c009000a071c0e081c5048e252446489ff0f423e3c1f883f5082a015c0828073159903661dd83af057e070c0e28bc1058e2c744d6894901b2293a531cb6f1772298c5e04b6f892612645e74b3d87760ebc15f85b7096207040e181c517262e6c5c88b35162e124c53289ad129227fc06c8a9f820a4322418c1c1038a046c08e830909e6200c5cd81931721200e89687ef9f0a45121a4c1c7038216dc25883bb075e0afc060834915e51c3e0b1862a86932c144188af4826b003454f400783ae16f42db81c7038207141a48135000e00f485187c90cd219b408e8b3d0a15001e00383af076a0eec1dc8649203a2c540eb8b7d16ee04d41318b33171613ec32e833f04921e843d38f8f22260fd43878ad28cbb0ebc80840078c56075c0038b910c92098c329c1c10386407458e8165067e002e12491310f4d001e09a8803069219241da83bb000e002c01a87ef0c56194c59a8ad5203a2c5c00a87110e7628b45cb86ad0509194e0e081c302ca0cfc29a864904c6071c1da83bb17f2092423387a70f220a1422685d70c1a121c06087d30c7e19743294b3f966a2b545cb8e87173d1fbe0e081c3048b059c315400783ae04d440183490c92098c0e381c1038602ec05e828b0cda198c2438669167e032c0b3833f203a194c2e2800707820f1c3f78243048a1e840e98f8f20e64d641fa83f126be4d6a3f7cb35168e2c5c5c78b95004613dc26b87ee967f299c59ec3c70ca52a76145920c900704d40eb8649038e07045dc8b7f10062a7414580c10176121c01a8adb16722cf480e8b1e967b447c3ed90e717a52a7609a8b7f172619247d387a10f4e3e0c0f88209203a2c7c0e381c522261ca456d8011006a01c2401cb9304c6071c0e090a30f920a2c2438fff0c7307040e28f8f1f060fd40fa84f31f5d04d64018afd0c722dfc1488263048e200c57e863916fe0a440eb8bb90b6e12cc1d78135069219241da83bb0f423e3c7c1914503e2082454e8adb04262f2c2d28284953b071c0e081c5005201e40388415006e0fcc59c8975820e042448e48038c72075c2db84b3075e04d4324880326a1226e19f816490b307040e181649007098c0e381c1038621642498b7d225a0a443d387911006224c43f889b089614d40a681671695226e13180971305200e14884930382070c0e28803014e25d44c180d9203a2c7242cc8591136260422487e301161c824c0c091113707040e189ad014a260242cc263038e07040e183b50776232444d888705222df442c8467050a175c2368097153a2dea42cc1c103861f9c19f814b02ca2d1231cc1d70b6e12cc1d78135069219245c98b9115ea21645c884930386071c44381c1076a0eec14285d70c72)) (q (ReplayFast.packedGroup 6 0x71c0e0834308ae003c7e5811915a60c3406490dd11e5015604a81c50b7a16dc0e0936507760ebc90b82bd00a20f1402a800f08ae116c1a186a315fd0d0e0e381c1038604d47db834314e2023c4d54343814a02a451b405587760ebc90b82bd00a2071c0e081c3008a00dc08c805515ea2b5418680c921ba222446088f30132113c4784055838e0d0c57d8ac9061a0154460824104ce09b446d8af110da2c0a02ac1c51196250c02b80550f31232e0e1824104ce09b40478af116062704436c5d723cd0c360e381c306190d0e0e381c305220c364d788cd011e29d204ac1c50b7a16dc0e0936507760ebc90b82bd00a2071c5cf8b8b16120a4404a803702322cd45734095a28a1e5c14883c50386003c22b845b0e5204d41868095135501462db85bb00a215420eec53508961134243813480a3485c0e085bb038a0e841a18bb916fe014401e811d023613cc2658309152e00145328adb0026249420a841d07ce2e92028c1c1242e0e841a18bb916fe2e4c1e38007038e0eec1d781c50eda0af457e829103ba13cc436811b061245145f887970f1e1e4c5b787d91f7a1e8c1f9841500a2238c014807916ce082431a405195fa0144356921d179921b600383c707420d0c3b683bb075e485c15e8b7f17262bf414881dd099613cc5dc8535038e070c0e28003006e259456d8b370192218c43f80dd1195077657e8bb9038e07040e2811d006e2b6c02880c903ba23249c386ad16dd0d0e1d08007242e14d41dc81c703820ed41dd83af038a0d0c5c88b79153a1db415e8af5092604d42238b290fc213cc7c78f83023e04741f88309006e07cc56a805900b621b254ec3af07720ed490b83bb16f20e845c881c10b76071401e811d023613cc2658309152e00144b28a65162e2b5400d8925082a10741f38b8e86870d0c54e4a91a2622a4254ec3a127750d0e47c81c1038a0d0c01e811b0612047426584f307420f1c90b8535038e2a5c0028a65153a451c0604a9d8b760eec1d7828b057e07d43cb87930fb21e443d183f3089610541f38831243a11b43568baa952f00f40e381c121462a7405e48f9a42e27f21a1c3a10382001c90b853507760ebc0e2876d057a0d0c47c8b7d142613cc08e803715a6004c50f48f98a6a2a5c47bc7e10fd23e0c46ec72d08d345148058ff6868723741d083c70a6a04040db8afb15822bbc2348af7011211b41a1844b15d61f7c80e90e90f8e2bc4564841d2465146e26990e088df008c38e446987422bec5778ac1020206dc5998aeb068714d40b8801b0e3a1c8439187e90ee21d5c225844d1f9a05542378469091e0cfc1a181a505e21df417a872b1f82146c07148dd87760ebc90b82bd000e4d442db83af03821c0c1d0876d078e485c29a85bd0772071c0e181c511ba059419f8b050d86047c7e58309167a2cfc2498fe7052223e45c586b10d9223da59fcb7d0fdf1fbc7fb4b3d838e284c5be8b3b95b20a4459ac0c911992c161d084f314262df47fb87a70f222a5e09a844a91bb16dc1d781c10e060e843b683c7242e14d40e185bb038a00140048163023a046c17884f309960c2417a80f911ba11fc54b88e303ba284c56c4a978a6a16f40e381c5082a10fc21e8071045e17f4104867714c611343f087df1f1e3ef45828b65174629ee01281ce91bb0ee41da85bb07ce237484b830691bb105429a85bd038e0714233938708961f843f48f8f14f6110446e8f831f1e410c1f98b7c94f7105421c86ad160a2c7488f8ad893d7175432348a9838e070445480a713d5260e4c18b7e939b4ef458d48e3838e071454b48bb838e070c45d89cd11c6023c53d4b05966a2bf48a78b04967316dc2dd80832106155a59bca13163d2cd653183ee9667070c0e284e924fd2ca624988231f56111a58ac47721552c362f0913c8dbb0a2c1488b9501064b3436e4aed95fe2b745c083eb0b7a0ee40e383bb17ae4d6c220823b0426032445449ad8772071c1dd81c5006e4da21a2cb7d178216dc0e381c307760ebc57d84b9058a0a741a2887f014e26b2566c4d7159610945914abb88561c5a552c1c7038603240b88880951b02140b24a65838e07140388073041210543cc4349838e0714015807100e610e41a44a35806e04724c0c0050b6e07040e185bb019605942a9495d8b6e071c0e084b30cd202ea45fc46d1441109e2dd8483000e071c23884490fd21a1413688bd249e109a342cb1700361c72329c471052248e20eec1c7038204d40648fb6826b071c0e0813503ba192404c8891015622d2324c1c70382070c43f80ab10f507760e081c30126029c0488972826b2604061c1c7038622fc04c8886801b16dc0e081c30b7600341e3868480a32b6c0288bb8800f1924003928b038e07040e18135007e194c315807d234202ec05e816502ce00c41458487067e14d40618fe7089a2b5455d8b8e818704d43158653000e00fc32491a103ba2f4c35080c2929f07040e28a35129e2484084895c946b28d45528105141d28d608381031461194e09a85b70382070c2dd862b0aa2074e03e8166826b192400385bd0b6e0ed41dd9217026a0f0c0e9850f073a12dc4a9828483af2bf485d8ada83a7001c09a85e7008e0f0c32483b507760ebc0e98203151a0b0a0eac3b9076a0eec1d78b1f1fce2c620e9ca65000e04d402383c30c92407494581d5001e) (ReplayFast.packedGroup 6 0x3ef42768ad3052222d44f889990122493a276c2670b6e071c0e081c50192224c2fd910b1122218445180ab0522119c0618b8300b612cc21588ba88fb066c0f783b9038e0eec0e280370056238c0388439242e08d2122c19b03de18c400381c707760ebc5c98afd16ce485c133801d057a2dfc148889313722b6c5e5802b0872238a0cdc1ef0c62001c02880cb067e071c2dd83bb075e11fc90b82bd033609141a184870ca611f45c98b7f15b613b45b3447d88da11f2329c1c7171e2dec56b8b6309db0a44449447d87760ee411981c708fa2d7c5688b6105220324463447d8772071c1da83bb075e11f45bc8ad504160324455447d84ce1f9a122c3bb077208cc2dd847f000e2b245788af315ea2bf457b8267041611b452a419b87760ebc90b82bd0b7618c423f81ef000e0144065833f038e07040e1824515e22bd457e8af704ce403c2368883117a29c44cf87e7000a059c0cd4245838a07043188037023a01441dd83af242e0af42dd847f03de001c2db81c30686121c98a84b3096e0e841fb88e3135a001401386ad02ce23b41228b4d163e2e945e48bcd16ce135c3a342458b7616f42768a6d14b611b4329829117b2266c54c41efa42e2334318800700a2032c19f85bd038e07042dd83bb075e07141228037263200a44718071045e047418484151efa082421e82ed0742079c23e81ef01460af41a141ef838e07049a880c1051627f40f787970f261f343d188d704962e4a46bca6d003e47da122c63100a207040e188d7048923561dc83bb11a9236e9e0850a91af18c4003805101960ee40e083bb038a0014004811b05da23560f381df0ba608ea466c631000e014406581c10386071401885d903ce0bb408d8009048922560b88b1c8c73124c1488ff70c721e8243fc3b90776010c7e441978dae065c5c1486d977a2f9427a8bd68c63014406583b5075e18c404283568edf0ee41da83bb09aa08ec98b44d589aa421a318c051019607041d781c3076a18c236bc20b04262daa02ac6a3170101460e381c107760ebc90b805100aa00f404090a3178602f202ac051242e0ed41d78055098a0e842a7835705e60c243b7887f10da00dc08c86d690db485c0288055098a0e842a783af076a0d5c17983090ede21fc4368535112a4d5457a8b0b068e23345648a650022009c7f68aea919b234c4668aea91a740745998af1244e2bda44ac05510fe21b490b8051098a0e842a783af076a0d5c17983090ede0eec15e83c5112a2354007845708b6234c8a287930f46436c1a148d395aa004c46948d58a9e0ebc1da835705e60c2400888d3838e07040e28729124a43243cb81f503e6451405580a915aa016c42e489590fe21b402a921700a213141d0854f075e0ed41ab82f306121dbc5328011038e07148f99283124921fe4368055242e014426283a10a9e0ebc1da835705e60c243b782f105ea0eec15e83c50a6a2bcc5bb8b45171a0d1c43f84cb0232225456988d31f9600a44e98b5e91a7071c0e2800508ae116c0389029068522561a388952442233600a8fec912b0d1c008889511973fa492548958022071c0e088cb112a02ac86448cb802202a4864487f838e07045478a23014a236a436d21700a2015426281c10742153c1d783b506ae0bcc184876f038a13cc08e80370dae21b45c5476f97224d3457d8bc7068e2cfa36bc54f075e0ed41ab82f1099a0dd426982f50b6e1c0c1dd82bd0ede2b545a386d716662c5c00986e48daf133426982f50b7a2e3c36b8b61203a1eb23b7c54f075e0ed41ab82f306120bc417a84c50a6a21fc9aa8ac916160d1c460876f15d5230680e8b3315e21b5c57b487f8a9e0a448a287970f261e8c7fb887f23d22ba243fc1c7068e2b3c06488d30da62352436c3af076a0d5c2db870315e62ddc5698b45171a0d1c2de83b9038e032447086b10d92237a02ad2170382071402a84f3023a01144368b81171613d45be486d838a070402a84f3023a00dc0228009023e0c2490b886d111221fc5cf84f51721222658484f515f521fe0e281c109e6047401b8045023e0c2443f8ae723d6451243fc4f5228a47ac56c486d87760ebc15e8b9515fe2b7414891450f261e8c436887f049521b60e081c32266059202ac3bb075e485c15e85bd0b6e071c0e081c3076a16ec0e2805500061b0c08d850b061221b44688029004e13b413f88ed11122e5457f8b2116d20a441338a73127603744cc48898022222452d486da42e015400188ed0382071408d83090022296c436888915b921b60e081c500aa000c08d8309000a00441dd83af242e0af40e1886d067e0594444887e9127032413388b491131a8c8288b0890ff0ee40e381c103860ed41dd83af15fe2d4414880c910fe052c449486d83820714001811b06120044436905115fd21b618486a30fde2c2202ac5bd0b6e07040e2805506124d9204ac1c70382235c54380a5141d01561dd83af242e0af402a845300a20ed41dd82850b6e16ec04a886d20f61552436c60f04c6002401b84610dd6119c06b90bb15ad02560e285bd0b6e07049b28051078a485c243845b001e3f2c022811911da02545f8829114b502560e38b3b172101560e285bd0b6e07049b283bb075e485c15e8051078a071c0e1805515e60254227845b001e3f2c08c8ad301920c3644488c1013223c204ac3c5242e))) (q (q (ReplayFast.packedGroup 6 0x23542ec88e315ee14fc1fb86bc812b006c58e400b8b7a16dc0e081c500160c2498c9365032611f404a4217804200941a44193838207140058309023e13cc1644119a03a2ccc5b14095838207140058309023e13cc492400b91f20254122805106fa16dc0e085bb038a002c27986c3023e047401e811915fe134426684d303262bac00a87111f0643940fa81f316020a2c104820b15e2155c2e981e505da0d920c9c7af05ea230208cc1c50382002c279811d007a002404a8049042e091490b83eb0b7a0eec1d781190fb60fc424384930932064c146829b058a0c94576887f088213d410988a8864b0ca4028429b848a0fac028837d0b7a16dc2dd856d088217a427a855517b64dd45e4428d891a16240e281c10b6e071c0db83af002a1ca43cb81f503e60a2c146829b015602a4108864910ba1c0c0ba81730a2e228438487c28327025490b8245001613cc08c87db07e2124c24387cf038a070408e803d0012047c361804907d601442de83bb075e10fc2b6828b058a07d430a8f83064a064c00a871083272c848d48192864b121c024921700a20ee41dd901d0f5e08cc17688a904be082c5b38b6301ae11820c9c9cd16362c7c19283ca823307140e0811f0d8601441be85bd0b6e16ec7f0911f21ca07d40f98fc30516082c2c384d109ea155c1b282ed0f5e1eb2005c095009209141f585bd07e61e643ed821304163f840fa800b0232064c88f8363087e13d42c3cb69203a2c821b1c1c70382239c0528a3082330d8c08c8afe801702541f987db06c60fac2de85b70a16002c08cc8d3223e2baa005c5bd07d616dc28583f30fb63f840fa828b012a1e641098363009201440c9800b0232447c27a843f0ada1db484180110e3913d60288b33164e0ca4591400b812a002c38e43298c2a1b0204ac24507d6485c02885bd0382071427a85870652047c98c84f315a60fcc0c987db15c63f8430a81f50516025422086318d8210fa2c3c3eb048a13d490b81c1038a161c5648ad30b4b00f49b383628b0f0f1c0e081c5006e04742798587002224922c3c1c5038200dc08e84f3242e01443a98a6515e513d62de85b7038207142858a3515b90ca60e081c5065213cc08e84ed806e4d2a194c217242e01441f987d50fb61dc47f083290012000c01b811915a613440c981f50a6a2b8c145861504c20cfc17687af1f9a2b2a194c925065211f600f801b06932b5c5998aca8653004490b8a65003e006c5bd921706922ccc5894217848a485c1f5805106fa07040e28b45169e0f1c10b8acf006e4c6408e830909e60d243cc83f306c629945a482090fa22bbc00893590f8e064c1e68b5708e61ab45aa4217848a01441be8b4f078e0fac0e381c1076a07140248013042e13cc08f811d099a0c24004803d09a62bbc19487970fb21f341f8848709262d34961846720662d741e58b490dd62d543778b5901921b844754329a42e01441be8b4521ca07cc7e18328842f085c028837d242e2d141b18aef07e61f6c7f08245169e0f1c3cc90e503260ca61058b5316ae2d0c30a91a6842f01441be9217168a0d8c57783f30fb63f843ea90130fa21ce400985bd077207040e2830902360bcc06480610412084c10581eb16a62d0c05885d3090e124c24c86c912c62d345ab8217049a0ca4416436380a207040e2803d00fe2a5c184811a848b07140e085bd07d616dc262850b023a00f49b28309242e0144122836309ea22245c580130e22471c7c184870926126487281f517a62fb4436828b105a16941944363848a0b268f883f2848b07140e085bd07d616dc262850b023a00dc3528ae88487000c81f41ef890e496a0d0c0b10e1a026a0cdc2b50961014602885bd0b6e071c0e085bb07760ebc0e2819b007a047490b81a103de428c15f8a6f0a160f1c26790e921223f2a0f7c0510196066c90b81a10382071401e811b05da04740f785bd0b6e0ee40e385bb0776001447180710f5e08d4219843911b5074e0e081c303a506860e081c5033600f408d830900a2032c19f81a105160b241218f8d15a5090e4fe82c907760ebc0d082bf051607bc1dc8233038207140cd803d02360c2402880cb067e091400282ed0f5e090c58891311f21090e133820b0e3e090a122c1c1038a18c40cd803d02360c2408e84f303de001c02881c302ce1f245378a97090e2d94133820b04890b261dd83af03420afc14581c1038a066c01e811b0612047427981ef00a2032c1dc83b516f22b545b082ed041607b43cb82c914de2a5c5c842c9800a1ebc8988b16834307040e2819b007a046c184811d09e607bc02880cb07720ed41dd83af05da06845bc8ad516c2082c00991f28343071c0e080c1090e06845af8ad1002617fc8648b6d095e2d920d0c0cb067e00740d0424581960cfc0e381c10386295c4f28991114602440a687e71699066e0f7805101960cfc23e819b15922bc457a80130343099c8da419b88fa07bc318800700a204041dc81c7038206dc0e183b507760ebc0e29217057a08cc0cd8ac516f22b545b0820b019222bc43e885f111e2294451856106c605342c382c905361de40d0812d2295066e1dd81ef077211f490b8233075e0af4122819b0c62001c02880cb067e071c0e284ed16be2b4431c829101922d94452886300b61b5c21588c489db071c0e081c304ce09243d3879f0e8a) (ReplayFast.packedGroup 6 0x70c2dd8555151a15421f9c1c10386059a1f6c02721bd0e8627c90c886c7099c45c4349859a0d5a1a2c7a710224d14124432584ce091a167c00b119d0b261e18615202d0a3601885d903c6046400342898c8e182c2e786968423173c902420f803a3e620cdc1c10386066a0dcc1c1038606e20e5c54f03a506fe4da82670f1103760e381c3038a219406e8880837301f40b2419b8a9e064e042816682eb10548454173805e1eba0a5c957020a2aaa029c1c70382071444b805310b9046613b9312812b0ee40e383bb038a08ec11a803b005201ca030c72912ed016627484cc80ab002c59784fb16b501462db81c7038202f40cd80ba80934074565400b8092002c20a80510d86238c9a54051809213b427988f90092002c20a81c70382071408d830900a22b9c4718079004e082402a8b2a80a307040e2811b061223e404a8059001610540e3805100c201e4104805480c3012435c405180a2185418485b7075e1c0c47c8049001610540e383b50776071403081f303ea0824145807915964074568820d15be1aec144825d04b6001417687ae80c3014430a88f90092002c3cb878f0fb23ef408c8ae915961a9456e83c707422ccc56c883100c20fd42ee8ac9090e124c9ae92c315b504660058415242e16f41dc81c7038a238c03c89ad005200ac01382090bba2c4458d8fb50d9209c43458b24812b01240058415012a1a8457488e3004e468c59640958382071408d830911f20124005841500a2071c0f98fc303ea08241458079159201fc05d405991f201240058415038e071457188e300f2009c1048b2700ab468c0f940498026002c90b805106fa071c0e181c500aa2d14024805900b6025442d81192521012690b801300aa012447681198016485c1d08b3302e5012600583bb242e0ee402481190466052c028837d00260154948417396fa10745bd4119a42e01441be801300aa01240058415203a2c4c948814b02322df420e800116f61d043aa83612116119c269809d00ae039202ac05502e60124005921700a20df42db81c707760ebc0e283a116964d0c211806116922d4c577832916ae12e41628499053a252402b88c882e70154028837d0591052e0e381c3038a21f402b88fe823307040e2804502360e841e1800b082a485c028837d0b6e0ee40e385bb077608cc11d85df0ba6103c2aa80cb05da3efc4e585cd000a095c30a91f480ab01541d0809503820714022828c812b002c028837d0b6e071c0e081c30b76071402c805b10b621740a6855510e50156005805106fa16dc0e381c1038616ec0e28055012a0164108805b0426083c42d885d029a052c43988690aaa4a3443c858f070e04645b2811fa03a225208cc709001606dc20e8421083e047c08c8b1b165a13d437a8b2a823f05d40b987c2812b0eec90b83b900920254119823b038201442e9800b082a16f41dc83bb038a3e8c394828b0f2e07cc4ff83090236002412e92e10d92171c30886950c01025602a800b00a20df42db83b9038e07040e183b50b760eec1d7809510fa223c0a5814d0e52229c45787970aae185c94688b3023e2d945b88b750846107437a8b6b16c61b045b6411f8b6e16ec028837d038e070444781c310fa05344578555038a217c0058415203a225420e81f30612047c26588ad2116037458d4095801607040e181c500ae23fc48c8095203a22547d18061014a05c4575409596ca3e8c030933280ab002c10583bb242e0ee402481c9046601441be85b7038e07040e185bb012a015c43e888f0e52053402a88ae812b01441be85b70382070c2dd81c511fe2464394814d126e01562ab8617010e0152030c1c1038a169202ac0510f161e5c0f981f106120a2c12e82632412072a005d217012a06e480e800b032601545be81bf16ca03240304055832602540dc901d242e004c064805517162dc4030c20b2662018202ac193012a032400981c1038a011408d8309074206e480e9217059e0154105829a859f0e841f6429b9fba07ca0c9d2170372002c02885bd0b6e071c0e081c5053600f403f90a3023a046c145830903262df42858b3303ea2e8c7c98796853706e480e80950016485c0e081c515f62bcc57880450026082c146c28d023506e614d83a10372114c14d8193808a0f0c028807f0326003a0dcc29b074201441be81b9059314745a741b985360e840dc8b210d462caa0dcc29b012a00540e081c5008a046c08e83a100a20df42db81c7038616ec064817110f6216c4428001025a04bc1fb87390e82221c030809b013a12ec16784672586154c065888b251a0bb42ae888d154a0d7c0dc429b80162c7490b800b00a20df45a5817116fa071c0e081c505362bec01e807f2146046c145830915210a6e90b80950092002c4ca80510b7a071c0e180a301920d1444286150c610a3618491f2812b025400593ba812b002c04a81c7038a0e8432088d100a20df42db85bb0aaa09145d3916908ce11b41668bc8848b1a8c3528bf6832700140e081c5008a04741d083c300a2071c2dd87c921460fdc201839f1302093412b88bb0b9a0f7423f4095802202540df8193003a2b420dfc01d16c9064e02292170772071c1dd81c511c64cfc03840958022485c028837d0b6e07042dd81c5203a007c04a83c30742011408e811b2106003c2a9807f037e032c176825503ce)) (q (ReplayFast.packedGroup 6 0x163604092c3155113d60d1801f0e421dc47c98797220a1f6c1c182cd03ba162c8bc858c859b0b3427a458d8102071c0e080bb006a0b3c1cf853502ae163487383f1083a2b9a2c6c89515b240741058b648b17068c00f82cf0e421dc41c1839f03ba0ed41d7830905e60d5c166853502b2042486493ba8b13007c1678b47168a4b0c24387290f2e16241cf8b4b0102071c0e081f5051602ec01a9343238d0e0e1c1934e8b130c3c5ad43838346007c00681dd059e0ed41d7838306ae2bd4065850b8a6a29321c1c1a303ba0b3429a82cf003e29349a841a3976e1a745d8400d834608fc0ee850b070618ac5d2800d15ee074c29a851d838e070438e8ff90fd20a2c22684870181003611f83830c5600340d1850b03ba14722a9c1c70382070c4fa89730122224228ecff905220a645bd8bad0bca46d4133826d16c62a245d544d581563fe21c1c1a303ba135457b850b1ff20a2c14c851d175a121c25083831745142e00d801d163640745b14383859e1c743ed838289ab071c0e084d5007e00d45bd8ad700263fe41458293018212a45d644d5859e0e7c5d18081038e070405e80bb090e0a2c12587a11f1e0e0e8738bb48347077426a850b17a208fc3158007003e11b48da81a30aa615b20d1c46d0292007c0e381c1090e068c0e980c10a6a0a2c7f2926883473fe456082cf038e07040db81c504ce09941358af1203a2bac1c1808f10d6068c44c4383859e07040db81c3038a25fc48481a3870616340d18129229515b60e381c311de29f404789d08aa7121c2c5450b89aa08fc003801f03ba16dc051850b05160a441a18487096612dc2f1855308da162a2a9c23f000e16f45bf80470406082429f8b672516464c56d8bcb0886109445d453f84ce1e2431a4517838607144808091127d135600f81dd1ff20a2c28b801f03ba13549a8851d89760d0a26ac01f090e1474250853f052213542a9455d9776066c5a544d583ba007c30984a10976145c1e2871d0e521f6c3d3824904ce09b426a8b6512a62efa26ac487059e439c5b885bd251610fc45d84d51061154e1678b7d0e3a1f6c8738b8a8a7f145c9a8451d8516145c00585bd0b6e0ebc38284b90a3a0a641498b0b15e6179c8e6804706122c2437a853f203a4a2c8c9882509e64be229fc23f038e070c1da83bb04fe2bc44618267150114765f786a117d9145e00f81dd0b7a071c0e08081073e142c14580c10176121c254803f006a10fc28b829315c62f0428dc41d238d145e5be8ad3083a22ec1f8826322f5142e00f8ff889eb0ed41d780cb03a60d5a25dc2632369123614c8ff8842f009c07c420f838e07040e280ab015221720eec33f0196107c179820f000a002459c8217033606e429a848d03ba007c5e88fb924d107760038309059e16f41dd8b6315ee2e9480e8b1b0f5a006c279871d22461fa456b81dd251628fa246c33f019614d420f820f000a002459c8217033606e4120800705e60bc41e385bd038e0eec1d781c508422bdc5d2801d04ce1234225844d03ba11c42438493147e07dc1618bab174649e403886ad0885123617a871b0fbd11f6306901688430094144c267220d09060e181c5171e2e4c236844b0fbe1fa43e38685203a03e428d8b60842f0cfc20f80cb041e00140048b390b6e16ec179830905e20bd429a82cf07720ed41dd83af0aae09040408289168e2bd400f871d1fe213b43e784f302e2133458c84d3203a085c7cc809921c10a2619f82f105ea032c29a82cf269e0d1c585801f09da05c4596901d13a6085a107c33f083e0bc417a83c7019616dc0e081c3076a16ec1dd81650aae11f480e86f1097609fc10b8241041e0fb44e9802515aa40ac7cc878b04e2073c5cc82150c1e0a243568b96841f07040e1833f02ca11f480e84bb042e090401282f10b6e16ec065855705e60c2417a848d041e11843098aa913a61082107c2cf0382070c19f841f02ca11f425d848d203a085c120802505e216ec2db80cb0aae0bd429a8487041e274c5a38af5032213b43888f99011e264a120cb49176e0d1c5c7420f867e0bcc27a81c106120bc417a81c7017600d4107421796c22dcc1a38b42841f083c1208017042d0906394878b0f2e073c0fa820b04822b52144c3bb051113d61dd83af178628fa25dd01d0b6e16ec06581c1038605942ab82f105e60c2417a92c324460d94131828b097613d41078b6289eb007c394878b0f2e07440fa8b5e897716dc2dd80cb0382070c20f81650aae0d94145848705e60f1c16781c70a3e07f4007801126a201ec9a7447d8b6e16ec19f80cb0382070c20f81650aae0bcc184847d16922edc58d8347171e4b0c1b284bb05162a445bd447d8b6e16ec19f80cb0382070c20f81650aae002c1d7847d2586404425dd22304c60d940e081c302ca002c179830905e20bd41e382cf0b7a16dc0e381c50a3e07f40fb82af001e12e40088a150f5a13cc1fb8079104a3fc47cc8b4288fb0cfc0e081c302ca11f4246801f269e0cfc20f81c1038605942db85bb0196155c17882f50a6a0b3c0e384bb068e2fdc596817109da2c2c1cf803f017a2f1c24390ca89770b3c1dc83b507760ebc58c817109760e7c57a84ed8322467a25dc00b0b7a16dc28984cd09a61b92246cb77168a0d1c5c6447d867e002c1d781e92021108657a90591735107e06585b70382) (q (ReplayFast.packedGroup 6 0x67c07a8209048a01541be800d0d7a07040e1808502ce113c08f85dd1552178436b819b0346035c5c08aff0dba3e8a0cfc11f0bc20ebc02a837d0776003435e81c1038602140b3844f0bba2aa416186d70346066c20f833f14b616f421f93b91c9e1d2a08fc6bd01be0f14006935d0b761af40e081c300aa02140b3819b0b7a07140cf84eb01f200440018027023d067e0d1801f0d7a16ec006848500aa0df406f819b078a119c0cf907b0e5245a48b9819d0f16011c01d85cd159a29642eb8bd716d226fc5c0419f8d7a00340e081c300aa02140b3844f0336002c2de85b7000606742878412833b1af402a819b0292068c006846722d245cc0ce84d717ae106c2ae419d9646106c58e411f801a1af422781a308ce16f42219169081e4efa06fc6bd001a16ec04ac60f0909015635e83c5001a015408f860f012a177c9ae40ad8bbe002c2de85b707720eec364850f0c0e1bec1c08232812b037c35e8055073e068c0568b01003e16340b88b23012a1b0c0138415042d02560d182cf01be1af402a839f015a2c0400f8721202606442de81c7038207142218adf0192225c42e80af00b6121c4479279012902b606f86bd001a01541cf81a308ce385c0ce8415015a085c564801f0b1a4a3c056819e842f071c0e2883c833f068c0068467003e16248b940ad859e037c0d1800d08ce385c35e811f0c1e01541cf81c3038a0044002819f15921c848b981910b1a404c2698171159600b407d8ad105ea3e644e980ad15a9067e008819d082a0b3c06f8055038e071403c8029004e082404a92790702121c279819f00f62adc7f8419f801a1af42278055073e068c2338aeb15e21aec3c587cd21c2134c2678af8833b00340d184670d7d037e0d186bd001a007c1678055073e2bbc5618467038e07040db81c3038a1c7439487cf0f16085c567803b0c7a01e403982090052009c5a18b0f246643840e7863b0a32136c1af82f701be4e8413788fd10b6067c0ce84c10f8518f60d1800d003e1a2210bc055034600342338e1716a6177c35e811f0c1e0f149ae411f801a16ec2424055801a16ec24282cf00aa00340d180d7042e007c31e85d7023e078c0f08029005a0bd456c8b1d112a1b9609391670eae038a08fc63d001a085c02a81a308ce082408f8ad91c2e2ef410f86e51789047e0d1801f001a035c2de81c7038a15e4014843d00e600d457d811f0b1918f610b805516ca068c35e800d003e183c23381c7038a2f1437982090c7a2df48b4820b0e1918f635e860f178a1bcc104871b0f4e068c00f863d1722099c8498bc68e37068c0068467038e07143e6902b24661c369408ad88de7068c00f86e50c7a2e4431a8f930f1518f635e800d0346035c00585b7038e0704043922304ba147c157833f0c7a12e49cf46e5859e2df47c9830f2011085e35e860f001a0b3c02a81a301ae119c00585bd0b6e071c0e081c5042e1b5c38e87110e521f6c3e78f830f161b9428985790de6105403c820904521c6c0398009006a1c3427d8fa116be2bcc31d81910b1a023c44e471b838e0714167871d0fb61f3c379841500f20824394878b0e223e0c00280270e1a439c2438ff51f422bcc948858c8e1b00340d180d716e22e2c31a81f125c62e7a379c2cf03460034233923302a22dc22bcc0290af11b962de81a3001a1b5c233800b0b6e45cc26985130d861074572869f099a2b7236bc01f0345085e0d1801f0d7a183c00681a308ce1c743e790bd22d2068c3908771001a119c0e181c5277e45cc26986d717ae135c10b8b228daf1af400681a301ae0b3c267853508ae113c7fa8be71602407c19f834704be2e5a02ac1a3001a119c2dd8b4b090a015400f89dd16a5015635e800d076a0ebc02a8087126501560d1800d003e015423381c7038a1b5c7fa86e5045203d2372c1a30d7a003430783c501ae002c1da83bb075e1ab4162825d14d51b5e0d1801f26861b0e0d18989001901560d1801f090e2d2c02a90c88d7b16ec23f800c8d77484458341938382070c0c946b9859e121c867468b9f72111a342ca010206252a329c5a50c720244324c09910c118e60e381c3038a1694480809310b5163616787230ee616322a9ce4f05261c4419f8fa487070e0c2a945a5838607142d289088c630cfc7fc45a5838e071449f808f10d516360c88153276a13b22c4c4d312c90e0e0e381c103860e0c4bf808f11310e0e0e381c103860264049887a849f14d493441dd95fa1504585400d8b6e16ec0ee800d0aae068c00f824f169a2d742368fbb0a760e0c5a7424f83ba00340d185b70b76155c00f85890b1a093c27a86f317bd16360ee8bd08b1311b45e8453d859e14f45e4824117bd14f61678a4d24aa14f45ea424f899e134c12744f58a823eea120c5411499003600681dd04820df45c981a308da007c1c18535001a07741be8b93034611b422591050fd10e0e8ba84ce84830df45c98ba10b6e07040e185bb0aa22e540b3853b000a09020eec00d03ba0df40cd8a5a83bb068c00f800d07060e7c166858d090e077416781c70382147c5c890c909f62e7a1a4c5b7076a16ec1d7841f0aaa0d22166c081260107761c1858d090e077400681a30b120e7c00f87210ee20b3429a8157220a1f6c27a929116fa0fc420e8ad30b17009c5f144f587061634243858b03463e4c3cb84f503e5) (ReplayFast.packedGroup 6 0x291c06d8103154e0bb406b4051829601342db85bb0aae16f40058513075e032c268833f009214f416784f90c560ee40e381c1038607140ee851f063e014455889b680a3052c02685b70b76155c2de800b0a260ebc06584d1067e012429e81dd0c5601fc0288035038e070428f8a6907720c7c16784f9038a05340838a11124e227402b830f15cd036e1d785b70b76052c2ab80cb0c5616f4005804d0a260b3c1dc81c70382070c0e28967148e276c0818aa7063e0bb428f8aa101b62baa0a5c049001a0ed41d7825317ee2d6c390877104de2ccc595814b06ae2e7c065834720e9052e00681c704a62d6c1378b33165605c4026814b00921c843b885bd001616dc28983b903820ebc28f831f09a20bcc29a833f02ad09be129804d178a16dc02485bb0aaa2f7413786b91059094e350869b17e509460158be2842f124c224414b80922c2459581710b19041e02482cf09f22492056c1070295013600683c10b6e16ec05685d9009a173410b80cb04a2425c22a855684a30034056821701960ee41d7800b0bb20134179831f078217342db85bb0b0a0e7422c8556842f00341e080ad0bb201342e68031038a071c46885bd077216ec1dd825303c61b241ea80ad001a17641e0804d0b9a094c81283af05da0ed417b91cc809b002c2f3865d001a02b42ec8031077207140e388d10bce0eec2ef823b03c60f042dd804d051a001c1288483001e10041b0404d801a02b401883b9038a071c46885e70776177c11d85e30d2e0ebc005831f042e0e7c162834921061024026835e86930ed41d78356842f003405680310bb207140e388d107820ee41da83bb0612085c179834907be068c2e6823b08120ff40f1800f06c209441428477000d0f7e1a483b90b7a02b418486c905e6003401885d9038a071c46885bb0776171c12981e307ab4ebc11d83610c0242cc314848286930c2417980ad001a17641da83af239a0a0417bc25706ad085e184800d015a17641e083b5075e085c2f391cd05e60d5c12b85cc842f0bdc2f183b9038a00340e388d107760c2410b823b06910bde00680ad006217641dc81c5038e23441dd8309042e08ec0f185b70b760ebc382869707960f7c1af864f05ee0afc162824d073e23a21a4c00d015a00c42ec81e3078217341798253876a0ebc1298356842f02b480e800d006216f42db85bb0bbe10ac55d840b06c213bc96e84d0815b071400681c711a2002c2de85b707720eec10b850f069208cc21e80ad020f041c1674349880e16dc00585bd042e143c0e2800d038e23441e081c10776147c2f3804707020e748af889f055e12dc30b83d5069110f62db800b0b7a143c0e2800d038e23441dc83bb075e0c7c119814b015b065c2e8842b0159065e0cb8adf15a208345694407842e09ba0a5c2cf038207144f3410782960424083902282970b3c0e081c5126a040c4f6404d8b7a0ee436583af0b6e1c14167804d14962a2c5558a610c9e17b45f0404d8b7a0ee436583af0b6e1c140e0804d13f2286450b864f0d622fb2026c5bd07721b2c16781c5020a052c02689310bda2f921afc2cf038207141af895514910bde16781c1038a0bdc34243cb859e0f2c5c343df859e07040e28a4b0212041c49643cb861e2fb21afc2cf038207145248109020e24aa17bc2cf038207144ba426f876a0ebc1ab841e842f071400681c711a2002c1da83bb075e085c2e3826f06ae18ac0659011073e184c22c80470586455444f426f842e170c2e3800d166607140e388d1001616f42db83b9076a16ec1dd83af0c2a185c30886950aae032c26882570d920c1c7e382ef047a4e3c18f4217801a2ccc1dc83b5060e00340d18b33038a071c46883c100160ee40e083b507760ebc17882ef06ae0c2418f851f0bce011c140889f0516095400783df07b6133493c84f3090e002c02482cf0e4220948098ff10cfe02c20d1c5df2279037e00685d50bb201245cb8b7716c2037c50d419f801201ca0cec0491ff505ce0158752823f012497f82ce81eb11dc307863e81bf099c1388b9881af05cc006408b8a1e103202ac5b7038e07049d94053882a491c584404f892a1122025c30f16110126006800b0b7a16dc0e381c501ae012400d8013203a2b2c46885130036004c56581c5001a071c4688b1d059e012c02784fb1655013e00d801315964a2c00583b9075e0c7c0e381c3136e022c46c404b859e071c0e081c3038a0424558808b2641012606b80df0036012c024800d009e2ccc163404f838a00340e388d1059e002c2de85b70a1a015480e819c809707040e280530096013c49040df81ae037c006801b002603d41e9811e833b2c7427b8b20823f13cc0e4800d059e071c0e2901d099a2b2c2c388d109ee2c7207ac1c70382070c07a887b011a25fa07ac1c70382025c045889881bf035c006800b0b7a16dc0e381c50036004c02a901d1596234428940d7803a003400d8b111666101a02ac1c70382070c44e808b1309003608f80550bbe0ee42f383bb075e002c18f82ef001a068c06b85e30b7612142e0869701be15f202ac6d701ea067c0ce80550d7a02141e283b90776407411e83ed0469067e2de80f5087a002c2db86bd00aa066c286800d0386107c0d18467059e071c0e28079277e253c176819f01f6134c89a83ca833f067407ac00d0346119c0e381c50dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1540428083000e00342798009228600140e281c711a2002c1dc83bb075e08ec8ea8197063e02b202ac4f3009a0b3c06581050146042406d837d038a00340e388d10b6e0eec1d78007057e015425b819d02e60ee41dd823b001a475407040db8146071400681c711a20ee40e081c30776178c028800703a608ec0bd91d5032e036a084c4f3073e04d40288108826b00340e181c7059e04140e288d109e601340e0805102e6075409a816683ab0eec34b83b9047600341da80e10bb21f4c8ea80f5050903861dd83b90476071c0e081c3076a03820b9c1c5001a071c46883b90382070c1da83bb000600c48a1823d01c3065c13f80db911e25c404789e48147071400681c711a201340e081c30776011c2f3838122be028c83080db210600c41eb8165113e09341c140db873e179c02381c5001a071c46883c107760ebc16181d481470e741c080470b6e036c05184b681b70e74006915f0702179c02381c5038e23440ee800d078216f412240cb838a00340e388d109e60f042de85b7019601440708173096e178c0e980db008e0e040ee82458cd20fec1ed85cc83bb011c2f181c5001a071c46883c10776075690a889e81b7001c06d41d3801a0f042dd85d10856450c00183e50d5a120a06dc1c5001a071c46883b903860eec11d80db02f7003402681c10386000c208816707b213345334173800e071400681c711a213cc1ce8173099a06740bd800307b210320cec5df200905ee00683b9038e070c1dd81c50476036e8ea80da82e707040e1804d14ce059a070c051019613cc02681c1038604240708164829717041fc83e4821300341dd83af0bc6128430986eb08160e7421582bd10550386026819b0386071c02880cb038a07041dd83af0586038408488fd10b6240c052845282130034167800b0772071c1d781c50296175430784770dd605cc084817b10ce0a0418f417b801a071c0e288d107820ed41dd808f0122145c4a8827f05da00c4140876e82e7071c0e081c510ba0244491414b871e0eec1d782c3067e07041da81c5077a0a140b9814b02eb023c48d417387761a540e381c510ea218443c886310ee193c30f8be882970ed41dd8285075e0b0c02481c5011e24ec39080a50f462942070c00d0386071c1da83bb038a08e4439890f050a038209ac5d10bbe10ac205844f07c9032e02880ca820f176492640cb838e070402084f3077629bc05d839f075e0afc1c080a3809a00341e085b70382070c2dd905502ce15441ec84cc809701340a4804b01464dac2ae40a380a20134025819b001a071c16781c511a20e7c229864101460324093800d059e071c0e081c3076a0eec0e2841f01962e545908587005e03dc80e826705da09fc45b81031121032e00681c3038a032c35284d324fe2cb2051c04d03360e7c22980c9048a01340cd841f067e070c0e281c710b600340248b9509762184136809917b211dc435404b809200341e085b70146012c5dc84b315f61c743f4844d0896298c028800708e204d45df866b01b9012e025805186fa0132025c00d00a22ccc0258b2d001a2ccc3508b2a8097001c0e2800d038e23440288b33059e012c57e89591726041c0e2800d038e234456d82cf16662564024800b019221c443087110b0a099c39d8b6702ea017a083c1c703860714487887301c3023c4a2404b859e001c0e2800d038e23440288b3300920f042db81c3075e1c7439487e90f161e5c02584cf09a61c0c159870f15ca2b5457389b5089611c4461911115a22b84398895315a5012e16780490e3a1fa4070812722460c2400380490e3a1fa416783bb075e112c2268467090e041c15e814d02960f2c9c2804b15e505360e381c3038a2434438808f1285052e2f1800d001616dc1dd83af0b0a1c0c85286770cf61a642e1842b07c1041e0e2800d038e234400583b90776011c1ce933522aa161484b823c81c3071400681c711a20f04564844b089a125457185e308e22b8406ec5d5240d028e0268051001a2ccc16781c70382071403e80a301ba23440208959017a121c0ce40dd809a06e419f8049001a0f041678bb9163a049c28e8ad902e62e42051c04d03720cfc02480a3177214741be8b908147013402881b903a601f4051800d166605242de83b9038e07040db81c3076a16ec0e2804114de02f405d838f01ba24344938871228625bc37886cb234249f43848387267225b44b5803112d21df41b3830705ae253419187b881bb013403e81c70382010405d828b017a121c0e981b914de0e3c19f80a3001a2ccc1e0800b0b0a0fdc2018107000e075482a814b001a422c59983b9038e070c1da81c510de216c070830701b9052e0268149038206dc0e2814b02f6023c48d8947128224f4384858f267214642608736829701340a4800d078207040db81c30b76071448b88fd1216241c31c87090b1e4ce428c84c109060f743be872b0b9a15943168914820f013403e81c70382010405e83f7001a002c0e98585211602ec0e288d103720ee40e183bb0a3e095c12682330346036e0cb88ff10be035e047892e8197012426440518b6e16ec2a8805080af1c843f18bf480a3013400585bd0b6e071c0e1850f11f6276c1be8007011e2a12026c04d27764d3c2db85bb0296155c2de800b009a144c06584d1059e13e419f80490382071429e805112ce) (ReplayFast.packedGroup 6 0x281206dc007216d035e00390a681a7001c40440cb800e1eda061c0070b7d02b600383be815738e434d8e3a8147001c2e084130b2a13343f586fc8133001c230846507a649cc2054093800e45540ce800924e61192047c00708ee175483583e1000a000c21584290c3a1da411c85bf0ae618fc323808b85ca1a5a02ac01f2749014e04086aa80a3205c3d1849905321954123867d20b90136040861c8097034c856930480930474006c32f028d002e003802b085a141c20684110b82052c81f878324ba13849304007809a0124167804b00fa0144005800709ee4c6c9b1400780160144024804d009601f4006800716661c743f4809308ce085c57f400b80a6002c9dd405380a2012438e87e90126119c824400b801a024c02581c50386001400380f907a62ccc004800b0b7a16dc0454051809a012c0428bd0800f0134025807d0106021400385bb0126120c024800d059e071c0e282c700a22e4c57e80531772234456d89590192218438882670e762d9c02e82090519014e024804d00961c743ed80850b6e0fac16380510106001c0048005059e002c2de81c7038a2f4c28984fb02a2053420a807312b10146028804d0096020c03e8af500921c743f4800d0b76024c04284830baa119c1e08449092a124c5cd847d17210146024804d009601f438e87e90e521e9c00685bb0126021424185d50106001c004800508ce0b3c0e381c10386071422584490a6a05a419f8249049609ac133826500a22bc4812828d05ea082402a8ac911a24a2c0398afb00a6260a02ac0490e221cec3918757059e049c08f808f00b901462c1800d059e071c0e081b7038607142458493052a02ac054820f10f604a4093812b0ac21f0c56388d1157d012e026837d00a20cfc025405190b20132025c5bb01260144241804900961c743f4846700aa14d4225800d059e012439487a70f2e0fac1e08b931ff209241338b67051a082404c895317a63e845bf4099972616dc2588aa9179e0a6457e4051809a07040e1889b001a024c23b804d0336012439487a700a20df404c4051801a024c23b80490e521e9c02886a5174227545f5409997b227545ca404b809a07040e1804b0a6a059a049c04d06fa028c9a8809901460134006800b0b7a16dc0e381c103860ed41dd80c3010a066c06b850d0a6a012c049828504fe1bac24380ad01b628e44c28091113902b60068361082a071c0e280ad01b6032c43840db89f20b3a065c1c3038a24340488960815b012416781050e3a1f6c1f74093809601241678383015a029c54f80928187002c2de85b7000e12cc1c180c3014e144c056c2cf0706038408281c703860c3204cc04d009207040e183eb009614d40b4833f015a032c04c8ff90a6a035c06d409987d6012c29a80d7000e0e0c02482cf0e3a1fa439487a7014a02ac07081050132036e5c9853b174102660e081c3009a0fac025853502d20cfc0e2800d038e2344167824904ce02644ac901d16cd0266262800b0b7a16dc0e381c3089202642fc40cb815a0fac025853501ae07040e1804d02d20cfc0e2800d038e234405180490196037c56d8ad51ff20a4406d40df801a2ccc1f5804b0a6a035c00380ad0382070c0268169067e012416780c901c2049c58b80df1ff103860e381c50b4a192431c40df815a0a441f5804b0a6a035c0068b33059e134426780db09e6134c1598b1e81b716dc1f5804b0a6a035c05180ad000e0a2c1a184b7070602ac0e081c3009a059c0048005001a2ccc1d784d107ee42ac1f28703084e170c2e892711709032e1f5804b0a6a035c00383830382070c0268169067e071400681c711a2012416785b7172a2b7406484d52662030c7fc84b705160a442f18b81239a011c101820900ba049c0b38b21000a4402056c3eb009614d406b81c5001a071c46880a31592032c0568afe81af064c02640cb95fa14ec58540ad809a003416781c7038a066c599800715d6049c32940a38382070c026807d02ce028c53380a30a6a003459980cb006a071c0e080d7090e030414580ad067e001c0e381c50706194c167804b00921ca43cb804d00fa0fac9db8959020607d428e8b7681af001c0e381c50706035c32940938b4a024c28b40d78092012c54f82ce8187070c2b680c3012602444d040cb809a028c29a804b015a0cfc03e83eb276e00341e080490b6e071c0e080bd017612c4145866d12ba44f42e68ff901bd02b60dc804c8147013403e80550a6a0b34167804b009a01f45548487039601241d0405587e60132025c04b277613cc0268049001a0b3c0e381c3038a234402a80050106021400380a307020e7424380ad020a0e0c23383d301f21a2c4ac40ad809a01540428083000e071c0e081c3038a02b447e817510b902b627980a3073a121c1c08415009a01540428083000e071400681c711a201240e180ad10b6218438e87110fd21cec02f8099088e2b6a056c5b7009a01f4042839d096e121c0418007001a00248a181c5038e23441dc83bb015a08f40e2800d038e23442dd80cb0c722cc424140ad8b6e013403e8085096e121c2f38083000e00240e2800d038e23442de81b7038616ec101923124fa19bc05680cb121e245c48089110c72058c1c384c30906241430d91d906b20b5448940cb80920244047868b03ad02b600381c3038a035c47f40a3809a)) (q (ReplayFast.packedGroup 6 0x37da371c5e30dc51ebe2cd859d0cf51e5624c84931e79107e290841e8ce3166c2ce86708f130ecc15f477d99f6084c67b477b8716037a379cc1902e230121c3c2e10ef50e0e1c186f3070d1de62b885930185151e2b285468edf09b42fd476d8cde152c06147698fd21cb43ef8fbd04d243ea3b2c5930a2616e42ab44018c2a0cac176880503ba098212fc08306aa43f4200825e82ff0c6c021807d034e4b240bf82f306a602b429682a705ce02ea0bfc17f069e0592213c42709991d5601392288ea300643a5c41d09171c7449287cf09151d1e040804102f11cde55a829925761e821b3d093068e0d9a398c69d1b0103b619a80ec8e57360434d8d828e3f08ac0ef471b906e004c23880c90fbe1d048c7471986aa13aa1e5c52b07951c5e15a807f04ba4e4c05f470f8082466236bc6130dad1b9600a86e48e1b011c2f382028e17153c042845f093e133c268838d0a4215ec061433b8bbe10ac2e886010a560cea028c499000a183c58a8477082a014497d47098f422054382c6d90cad0e5e05e8397017d1bf613884710bf51bce10582151a311b763a880cc8ad74cec11a456988ba11840428554833f00140cf45638ac615a42b589d88daf129497446cb85d208d21c1cc0f0706301a361cc5b1822137464146bd80860c6c1da46698cd246b235dc20d09651ae600180050b2a166406246b185d208ca1dac3b505dd1aae0e58358812b02142a485b3074e025422f46a38a9216cc20384d10c1e166c8f24207840a081c98683688d1717441ac4689876e14942e385c3073e0ba430346858a0e011433fc00d099919be26884cf0cdb140c335c4e5018519a618281e583ca0bba332c6a118a1197e0188aba8cbb133428184cf00121fac32ac5430185194e20d848b0e29193e3b0810c8c9313fc09c81208c8304dc98c463f8a46133231ec3bd218a0db40c6463b8956030a31cd2cb050918de17882ef067e18b618487ee8c5730ac2358c2e8c4f106c63a45b78b0e0c1431082f105de1b341c481e506da413c2e085d70b6e23940ef904704051886182909a8c3f1a6c3508c8a8bf331a434e8c648bdb313434d8c4e8bd71a6c6094295861e0a522dfcc170d3a304a2dec69d182d16ee00f801b002630322dbc31f043202b22d3c6a50d463dea2d2c5a51e1a1a9477945a58d3a1a7c77b458f9dc21a7476e458d893233422c4d3890159161e18893ac8b0b0bf406f4583a1864aaa21cc229087115b604092528ac313442aec4cd082616542b787130185154620e91688a8f1b9c3f984de84eb184413a453d8a5e1b2229dc5d10df645447c5839b0a4215dc2cd80c283cf0f0c70541e58712079c0f2832d023d14ce20a9234887317848f08039078210e4015807521be02d605a91d68a5b0a9c0ff4527a74614b43d890528a3b1a6c62e451987520ecc15e451788e609b4313450d80464a62275c2f109d60bca23ac54f08ea021427484e1018613dc27cc59f26f913de0b6816706da4b6a277c473257d08ee16d82bd075608ea276c5e309420412275c32b06ca488c97680de89b7179c91844d588ee3652031d1ed00c5132683f90a2897712ec20d8c2c8977449c6fe44b3a0da073a256c5c322e2071a1c6c167071a05aa245c4f323520f3a232c045081d11662358fe288ab083453d44538fb21f34227c3f124b20f320e5c54f03961342204c5070811112615080ac887b15148b840a3814613420c4c18901f1109e40080f88397170c2a780850395107e29380f88813134402280a2880f13440e5c1cb099d1006178937901bd0fee174832d01590fe61d483b305850fce01d8f8b085a462a1f7c595096d0e661cc870287bf0eb438143dd89ca133a1edc4a10c26178c27284e10132030c004850320c10cee2e88abb1f8e4dbc001833b0a4a450a1ebc52301850f5617485fd0d2d0f2e21a8716877f10fc2568abc871b0e340da43bda0be278a1ddc57701850cf6299833d0d910d7e261835e87730a741498cc4876b081c102930d05e60da61b4838b0159085e01880470bce080c918904b23aa0e4410b43af87d241ac47a43a184e604a40ef439f8b86171c8a0439389220a4c7f3410f861e13ec087438f87660ea412f82590c2a0b121c3cd0d042634421c1c20d18110df601280211d5613a469641b384ce00748cb41af835e06ca1b3c7a70eea055a1afc2d701990d6601784e904790d261338cda8687165455e4323873a1654061430d89c2030a17bc01b02e213b2006c11d024614b400642d5807a069c08e42cf8bbe41143c185070eca165412b82c78a8a030a152c5990b3e134214ac1f50f2a0442146c4952582113213dc137023908961108225015909be2cd81d684af133440c84d084a710cc01d8074849b11ac3108a76847b08f4266424785e60bbc3ee83690159091600c884a800f001c97e423d800e499210bc0071ea5083e003883883bb001c15241d7800e495a0eac0070725074e00392868397001c93a41c7800e1f020e2c0070e15070e00392728383001c9cc41b9800e4b120dbc0072435066e0038546832f001c5194193800e2ab20bdc0070e3105e6003876882eb001c0bc4173800e19920b1c00704f5053600385a68297001c9bd4135800e4ab2095c007253d04a6003865e823f001c94d4109800e4a92082c00725cd040e00385ea81c3001c31b40df800e) (ReplayFast.packedGroup 6 0xd3403f82750159104e0438406869308247ce43258b8a00a486f4295a3c6087405a42618fb6194a127c20d061e12ca05ac009000a02d40384221844214b20f7c12b06a242720f5d26b03d507b62e185c1015a2094154820307f64c8a0f5d2eb08250686181939a832f01048d0415b899e0bcc178816b210a3cfa085c499152a2ad2082c191052902ce00480050b8a0c1407e82f102b603da057c3471499029e34e805e814b1c743f4844d22de432202fc0a51572017c4f0897913e611b408280af1682099c0538857007622342fd8745016502be02f89e112f211b40858105001227cc4bc80250076011c44689fb0e521e2c05740a780be27844bc846d014d041602f89e112f211b4082810b814e215a082c97900be278423689f312f2017c4f080250b824612053c05f13c2029455c89f312f20094249931b22e61c7405387e9138a131c22340a7a63646ac8b940a593e6170405289fb0a6e00fc5a080a70f161e9c1a440a780be27844bc846d0f9a029c446805f13c202944fd803f13e625e401285c115360f3420e8856814f02944fd8537168227cc05385c10f161e9c31a922d0649029602f89e113e625e401285c5014a223423680a701662d043a980270e3a45cc4f787e909a6135c4e2824f099d02ce3d3878b12f2061c4f940af93e6082c4bc80250b8644240e7826305ea097414582ef06121c9c0f640a793e625e40128728814b27cc4bc820b004a000600087111f7a3e0c44781ce812311b4551863480bf22445a0880f11222d0404389f312f200942e185c1138e017c05288570da200ec8d88ab9020a27bc243817100021c443a087490342024403d8a030812271444186a50b9e3d9a052c9c700be22445a0808711161f3c3ed89f312f200942e180a5157200d45f1802713de05c439180010ee61d04053848707ea13cc0578fef0a6a118c2688467250a2712057c89101662d02053c087105a118429a846702aa02740c790d6814b271c02f88911682021c44587cf0fb627cc4bc80250b8a170c052844f082a029c4f790e9140602bc243882d01c314d452680b3867e13aa057c02500023ef40578a7900f5029e4f98979004a222c3e787db0b8622445a08087089e105402f889300021c443a087491f06029c1fa84f3015e280c01b8171034202440fa80b306123f52057c7110e921c8c3b08209032201ec05781eb018e042c0928078814f25e44f9802500021d04391877311222d0404385c3090e20b4230853508ce05c405340a5938e017c4488b41010e27cc4bc80250b8a170c4fd83ed13de1c8c00081710ee61d040528487105a118429a8467014f0554053809c814b25e44f9802500be22445a080870b8a27ec1f689ef0e221d24000874102e2170c0d0809100f62222048c28b014a2acc130405f91222d0404389f312f200942e1888d112e27ec29b8ab90e46000438887730e721d240f789c501c2215c20e855108ce4b0c2438925219e13cc50180430192024402f818f024a0472070c891168214dc55c80870b86065c07084870516032405841ef91222d0429b8ab911161f3c3ed89f312f200940f78857008e193c3f584ad13dd07be20e8551079e119c26992c303de133244bc88d13e622445a0808712f200942e180010e223ef47c19250912b1e2c3cb9250912722445a0808713e625e401285c300021c447de8f831f6a073c1319244912327cc2108978910b14d47f7463185221ca43cb81f5061218c4179464f808e222c3e789f312f2009432789c509ae0f3c20a887f110a0e041848a0309e6448a327c1cb0812028c4e38a0309e6193a447d20b03e5223663a85cf18f9222e4f98979004a1c72444ca03110f010c442c31b10fd220e7a886a51ee1203e2e18083101e097a0c3c2670f1a0bd40c34207807e081a440c7210e3a1f8c3e791bc90ff17041da487d807a031243dc07d018908ce196823290d70eb44354879810e014c25483a3056a49b4970939301810e1e11291e08123119c23184610a6a121c0aa8091015d096e1c382ee848f096c06582f0840b125414c8fe6832b011c1028195048d21de24c90e690eb106c8e3487388c621c623c80c2894f129c0614231846202b2437c6a11cb921b621484fd0821193e0c881270c9e459a435c2e70b450ce619c932c90d3006c391486793ae175c77f48659c7e175c76c40e7a2ce1d5c07348638d423922430d10f0c01109e21380fe895b028c28180870caa12b242fc47322d12176347909890b715c485485568e27166c94a423385b607dc11943bf87760f4c8198041077d0c8e2b787130645216610f923083cb0794178426fa3f610b4137840e909711b470b483d842a005c0e7483b86324e9a38bc6150e2d154600c85508b0712542c143a1876e0e8241cc04121191836306911c9063007c89c482b86a64a9a0e0c5d9038120962f2932a903317849b64815807e24a234fd23b1c710e1e19983868c9300dc32445a78d3e169a296c03f0a5920260148f58900b15c4517427b806e09ea047c60f011d03d62ea80f4801700ec0054801807e20ea3f9c029222d1fbe1a693888e1f12bc38743bb8a520eea3eec5e125651f4e00d89b28f9349ec386460d820e00c42ec906b06c20dd430586470c1a0f52031c4230426018c89547c380860c6c09047c1878243fa3dcc03b0052420a3dbcdfb0d3a))) (q (q (ReplayFast.packedGroup 6 0xf2e8a181c700060f2a1f9c00322850fa6157820087bf021435584f687b713f4336808f099d0e76040808f01860e6692e845e823f047c275432389461c2a094c04107ae103a08fd03b069a0d4408f8128857b13a414dc02b085a0f8c92e83e684870cdc29241c78bbe10ac2e88860836f0e5c06a91c3075a46720cdc085036e183c042819b08c106e61a3924b0f4a407a0dbc60f08f21de40e341438f62414c0a141798b26166c22e416f87ba030a0a2d30b0ae215b209ad1c11f563e02084c5e7099a0c8c26841058bbe10bc20840c99fc2237204ec0850a9e071202ec5a700b9026600d801d0026301a049c0ff028a03e202ec4a10bc6024c9ba8009081e184c22e841508ce1afc02e40938bc60f140498a890126032400490610b2612842f1840f010e1b44309809d020a02642e988f507be1a62082c5fd221902660f192cb0d49024e064808500ba024c00490610b2615542b785750942178c2078415010e1b4404c81050cfa0272082c01f020a04247608271026904264238267026a38347a88347212606fc3cf8d4d1f7a03fc17a878c820b007c72b8e35021209b4082413588e6041204cc05d01260324042800920c2164c2aa85730ade15d425085e3081e148c22b808707921a9c221813520c21b4425085e30c261d1c0b790af013a1a3413f8647110e02641d583190cf105be2f18510826b03240428093001241842c985550942178c20785230ae6115c04386130e8e409c323828724d619ec28c88870a1d04262398e568193128430984610ae201741e480c9090904163fe83cc819312843098461078a0274319847c813b12842f186130cea269c121839881331c0c15e867a80bb0174049c13502f2133a047c5490ca90176250861300ba118422e800920c2164c2b4856f0126023c42440938942184c02e845d08c2002483085930ad215bc42484a10c261174230800920c2164c2f186d1012621f41d7405d80ba12842f1861301320274830840b20ae00246ca9375012604242cb92e8813b026402e86d10942178c3098747013a36dc64d8d9509aa024c36b8db125d247748cc859d03ae35ec004803b0bb24dd40688c1f046e36d437680c904261b84458409d8132119c25085e30c261d1c02284650372142427686d7010a3a8c7788cc71dee37cc136834704921e9c3cf8745101a1dbc1f98c568133017425085e30c3611e426a90570a021c7a02ec4a10bc61d1c04c86a7036e0f6c23b8cc71dde01741ce9061081639e401d841518ae004c064821305360c3c77a405d8e8e02640db83db08ee128435381010bc6184c279805d10e21de43d78671105a4dd414586331d460024042840f020a110c40481b31c8101763a38099036e0f6c23b8cc709421a9c77784670da2148c8ee91991dea39e401d830f18ae439400980c904261e5c39e874500ba0274093816f083e34ca1edc099036e1284309846108ba002483085930ad215bc04785a4836f12842f18613036e103c83085230a0621c432a845c836f04d4250800926ea05e62a48543018613f426641358942178c30991c9026a00249ba874f0a92030a09ac4a10bc6184c20790610a06132c1dd845c813312842f18613013204d40bc800926ea11842a485430212030c27e840a82f30f6c36884a10bc6103c0bc90610cba1b5c1f441358942178c309813508c211740048543081e41842918740826b12842f18613026a4184205800926ea15240db887e826b128427e8135233200243bc9374826b140c09a83bb099d0fce1cd92e9073220ba04cc6d10942178c3a3809907e61534416937500120214207906109e61b5c6f98cc71dee3a8c2428191068e15fc2bb826d04921e843d3875d0eea04340a9812502e203e469946d78bc6024c084859d0dad153625085e30c2621bc2a68849012621fe974887d87321c0c33a83ad0d3121264248ef690df0fcc2b885e30aaa165c36b809309090fce250861308ba118400490610b26178c08085108133128430987471eaa3bc466c80992586118422e83f31d82021429a8c731c1a004c05740998942184c77885e301264ba404c840f20c2167408440999de2024c25086130bc64ba4368800926ea02642cb8109207e28a44e744d589aa36ca42bc30f0d8d214669e869b1a751d261878ff08e83030c242859308b91ce600e8013187104166ca8cc71dea37cc73c916b0209051619a81448e3f415c28480c28da300140018178885f10bc06146a78b9e0f1423e42438942184c338859720c200249ba4093894210ac2e8809304864552352d047050a0b9433a40938c261284049465385263e1c7e2464f87220e241d683a92546096210cc219043602b231ac31110a117ee215870e8bdf0f4483787cb05ea26322e2c78d20de1e2c2698791225e133a2dbc081059a014c25485711cde21f40d5855486d321bc72d42b19b361a6c6ce42a385460ac406f836922ad16861528a1c8a6f0e5494682f28a63170c2e08673272a168438144d7805209cc38f44c79fe245bc5264231a07608c2123c5c3069a091a150c2a1064b0d34056429584d244fc0e8420f807221fc18888870b820c948f1821d00520a5426383050602083c29844c7a24a41c417844b3805a16da191c047064512b620a913521e5113e178832b85e6404419583a9060d061618184e70309111e35385ee84eb) (ReplayFast.packedGroup 6 0x18d239bc5db0c320a0238dc5e7008e0ed418b831102124a7428184fd09e61af4475840f22aa0e6c20a81810186151492e84cf09a607542bd8169067e0d3c0b9822322ca080c14581d305b2092c30587a70f9a0f3c4768737199e125438d47378e6e1254477c6a1199923b66cc8d390566316a39bc73711da06fc69b48ed84d21b8454148eb8bce011c1da83170622042494e850309fa111425b80c322ca15140b980ad030605a238dcc610e363c0a39bcccb1e0a1cdc78548e79d2e237c65c48dd9d26237c65b44db808e23720c0c3c7018615140c0800511cd089e364917d044e136a474ccbd0d4232ea0c0c1812335239e00791370719238e06188e18a8a497c1c643dd8a8a0f7246fc347048123768af91551073140c25b45238426148a033c3c3107212bc387807f056a010405f825d00ce4e4a46dc4a1088118f69bc830681e303c431e47698ed2112a46ccda511af1a6c6d148d58d363aa2469c69b18e9233e34d8daa919b0f0c23e43bd9d8e1a6c76240f193c603c41de48c9861e448a31ec3bd0af618f2463c69b1905231634d8f2291873acc34d8eb490171ff48dc880a91831c743f4846d24d246e48b9417782ee151a45ecf1711771a6c78a48b987823f5a405d2690fbe1fa47de872d101522de993816c9143228475448b5a2223e144bd455f883a005c38e89250f9e13cc8d4855e91671c9c7d04235875a08d2458cce90d36339a457c5d506b122b68bb800322a922ae782869b1e0d22a634d8edc846b08d44ce427b8a0e09ea453c69b1dd10f862ea83e0914b17441f04437852210da451c5cf03cd228634d8eaa913b391434d8e46913700d421848799bde01746fa48479bc601746f3443190f200f42184717861e416221bc847086d10c6254871681b710c406d489986f219ca44bc01f1951225600f8e46912738c402e8e3688a710742294833a26211a2063c0251065026e092809b018e01e2448c267003a441a447cccb111b1a6c666484998922124105914d0d5a1e2c8698ea49117107422988949113009431844698f4e1e5c234484998923a9c4248cbe910709a44af487d9a8221be34d8d4290bf08340004853806a427a3e9c4dd0fa52126105914d2129211e17a8636886f005c1058ff283a30074133843703a120f600e9242905f099c4af481b803a3fea405c01d04ce43ea1d2c03b00164564216802b09c2149c03983a520763d3a3fec02504ce11b42f746a7802e1a9a3f5c29d218d1e26248878909a620c23d8cca70d363292287c30f0a1d1e262668789099d0fc620e83f08a634ad429847a58d3a389a3c6c4fb26350cde364917d066e0bba28fc5af21ea41fc08b851e8f1313cc29a8fb08eeb0084865476f9c463424134895a8ed71a6c7004767807e0a9c8b140a5892202923b1d16f0899111e28f82ad00fe16bc17391f9001d091e18b8311008e0abc3b5824703d9085610a878b1016111c41e474f8a0613f40614747808e261a3a0cc312246341a39ed1231a151c7e20e90f110a51c2e20d83f187e241dc3ea84d30fc6452426747099c261a7470746ed91ee1132371d16f10451b5e03f8f9e8da335ac34e8d668d7f42e41ab46b1883a48d2353c7270ecd1a96710869d1c391a36702869d1c0119e66f6869d1bd119c632186548cd718a4335426f88ce40320b7c09304de47ec01d87eb0a061de40b7466b805e13a43f284cd0eca13fc282855724ba15d41f190af088118a604984e90fca497426685030aad10a689e842b0ba218a4214845707c10cee9b79089067645b2334c3c10baa481206ec3c101b909be015803b04dd197618781cc886f3f447e24393886e0f9a149c29309220e4c36d86df0cae206c226439389220a4c1c987090495195671386538d3a388a321c69b0d423892288c26908d600943b491bb0bdd10460208511082118fe34d8df68243046c8e5812084eb05d41a882748c6717449d586b10c01126e014822f0736126c12980b7255d172e2cb91d28b4b00b4334459d8ec638522afc41d21e5156e10e80390abe1dec0ff40d981b21dec2ad410f824e043a174c2e901590b4e16990d914551446288840e8b0b064c206455d8a0e01142ae87828aef1ef48e945719c0e1a6c704456985de0bc41c4831f065a0cbc89d4555803e217a22cc41b08b110de21b80c28a9b1a744de452388461e62168c267003a3f4a05ac221044a00ac86f80ad25120cd405a407385a201ca111c0ad04460c7a098c1310a463cd42498f1a8a47126424a8f108a33049c68f451189fa064a287c2670ca514267ef81f28a03377c3508ddc835f06bc08e4141a63a050227bca930b0913b628387830b3219ac26643f387e645da26ac60f13d5132e09184a30102132c22f43fd87161e241ab43778baa183c07a82390c860ddc0a74093805e13a402c83e3085a00bc21484e90a06141c1f183f707fa19bc061857501250c8e042854f244a117c2e5832282534c2c25181230b8e04a2250c5290c7d11e62a183dc82f3139404780c302f21342231c613011e118a006c045001a16643c1445789ca19b43b68257081510a6270842907c20f8c00187ea883f0f6c266845709a1048e20f930a8093012409143ef8dc60fbc3c1430d8aee0c32232c4d1099a152c186406585ce019406a445da07a06c222bc4e1011d10be2b6841f8b8e440a1b3c17106cd)) (q (ReplayFast.packedGroup 6 0x177c19d81c70d2a0edc36442c78bbe0cea0ced143033a0fcc00184ab061a2aea0cfc2f901df137407440ab8d42367a039c073015603bc0cf425f860e0dc41c74247a0ce097c1c890fc8303179c30a82470b9903be2f38047076a0c441848109253a1af427983bd01de19c433181811fe21a8467141818d4236f2077c3c706aa020c374906502ca0dcc07740ab80e60f1c05581810a760b1c35683291ce232cc7148c410e421d0c37e42c7830201cc05582c705b219c21b1c54127090b6638e87e905b23a74195c69b1d350b6686a8f5b090e119c45642c78d16111416782c706aa0cac37442c78bbe44f422282c6852b185440781e681e70d54374906701e607de88a8164830301cc05585df078e06047408e770422220474941818bbe06040fb427d8d4239d20c0c3c70d4239d410888811d2102ae22282cf0bbe011c08483b509e60c240f5827d09b606040558671051a0a543508cae852b3fc414a40ab81560424281879d059e020c47142958d4235ca13ec5df008e0ed43ce8295021106062ef83c7030219c413e82d9199e3314108888119d50b662ef83c711de1a846618211110233a213ec5df008e0ed4184810909e6111416783c71fe20e7c93c848704fa156426784d305b236441b48d9f042237142358f951f52013a16cd0d50fbe1f1c16c8f9506c50e7e08484f30bbe011c1da83091fe2111416783c7082a0e7c6c88d9f042222046e2439f8a820b647d983638d42370c1088d8e85b31a846ce41818212140c222839f0bbe011c1da8109253a140c3ce8445059e10cc06181810a8a127416c8ead1daa22fc69742d991821a8475540a799421a8464f4073814e01cc0cfce8d0d423a2a0a1c4dd056501ce053807301bf38b43508e2a80e7111416785df014e01cc33880df099a095c269819d081612b40a140df888a0b3c2ef83c709fa067c35680df0a22050c29d842b066e18cc81d93aa833f1114167819e858f0cec2148618833f1cac4738e8911d1050e6bc8e8111be32d206fc8dd1af90346238876880e7029c0cf848700e6134429a8ffa80e7029c0cf8445059e13cc27e8503080a0fdc06f863b0a8a0f7447084cf22e20014269814300ee01cc06840df814e037c0cf424d9d0207de3508e7e833f07dc27e8635033e07de2ef84cd09a2102c294854b058d067e1cd8445059e13f4281819f23120024471419f8a0613f42798445059e0ffc06181810a8a133c26980d18ffa35e462182b31a2d029e2f380470d7a04241da84f30612067c33880a701a235bc7f88caa81a3179c35e810909e6011c1da8309051a07ac0688487247a0a2c0fb810901bf140c22284b681a3179c02383b5062e07ac084850309fa103c8aa80c324ba0754068833701bd034627e8541008e179c11f83c701a245f4126428d99623fc46ba40d181a20a32126c24d0bfa1a443c0424d8b9e182c3019027108503461a38541008e179c11f84450c32079c2f885f304060a2c1fc82c305b2492c1ab87a7049a1e4472f92ab1959029e0cf86710bce011c1da8309021213cc35e80d10cc6029c24390d50fd21cb41339092814f067c33883630bce1af408484f3008e0ed418480d10cc60f1c2078573085a0f543308747014e11f2331cdbf1fe23392330c5e707aa1d1c66e88df1b7115ce2f38047076a0d8c412840f033e111433880d10612042427986bd113e0a2c2b9866b119623da2b9c0d1021213f422143d59992237c6cb4363888a04242818363073f12dc93c4363833e19c406883630bce011c1da83170212140c27e823f088a0e7c2168737018609fe13f925d03aa182a1cfc5e7008e0ed4184810909fa13cc35e8445088619ac479436387aa1f2213fd02704fe0b641c341d58ae6075426740d1808e179c1da81eb021213f40688295866e037c1fb81f70cc645fa0fbc3f70bce1c340fb85f50cb20a020fbc39f0ce5037e02385e7081e037c2f985fd0502196c10140df808e179c33089a703ee170c30140d18212140c22284b7088a136c2f38047076a042428184fd09e6103c1cd8ee3018649741da831706220c2435e836311fa139c8b8818501a215cc2ba822301f6080c17a828b03a6037c14a860b19023c0c82d8cea91fb23ec7f88c032246326247dcdcf0d3637421b4cdcb1fe233ba1b1d25d082a0ed418b831106121af411f834706d2139c8b8818501a215d4111835701f6080c06f836286d30d1c2a08369040a1a8464f857b9802448c64b436986d215ec475cc9d17fe448c649457b848233f46e391350a190da662d8d39224636620cfc19f06d2011c47591550af523c6350869b1cd51c6e6b98c3f2246344a146cca91c86391c14c828c8af7179c02383b5062e0c44084929d0a0613f427986bd081e0e6c20a80c30302151426784d30af605a419f834f0446080c145824b0f4e1f341e78d6d18720acc687419f821213f438d88fb0c6a04241fb85e7008e0ed418883090a0613f427986bd088a23f431d854522e2133c9d184d30af60e3403b819f0ffa23c247ec839021123ee38d80470bce042427e840f05ba23e6476844291e723cc35088f79b7e31e48918d5291e736f46a8912318ed23c66cb8c59224634d2476c1090edb13f431ac76d0a8a19ba16ec5e7008e0ed418b831102124a7428184fd0d7a030c2a29171099e15ec0b4838d069e05cc002838705ba) (q (ReplayFast.packedGroup 6 0x12042634381848e171c1c041a3888a068c26d85c7048e003431944db8aba18ca1c0c55d0702056a0b7c16f11e1131e3508d7489030c3c35090591ccd05be039817b02de11ae34d846b105e1a847b344018bb618642e6416f80e605ec02f844502de171c123930f034618cc120c507008a1e0c08e84cd263a474c3d6827b0685068e18786a10e5241643cb91ff1ec505be2ae8633088a0f0c18782cf240a203c33887490e3a13cc3e786a120b2095c26d8f0880bf05ec039805f02de0fbc478816f8bc603740d18241098e16ac7af8ec712f609a43cf895b1f7a3544884816f18ed09060d185e30aba17a412084808347178c06e84010d36068a200c5e30aba100202fc05f07de017c47844018c660c3c200405f80e605ec02f85e30aba17a424082410cc31a747b4882f1dad0906276867108020c2417782f305ea0cfc7ce8241041a3da22f4c5e30aba3dec6e68f65105e3b4c27684010ce20c247fe82408b5720bc2f444c79ede3d944418ed280bf05ec039869b00bd10062f184ed0ce23fc426384f3067e158417882f30012100202fc5e30aba0f0c2d5861b119a017c319864f841a22ca2d5c5db0b9a18540d1c6a11ee23d9c4418ed482f711140bd81d7034610de47883ef9cd20b1e34e8e6c83af0b1c1f781d6834310dc36281a0886f3c2c4408f6e859f1a6c34888810cc1068e22282cf034610dc19644818d3a374221bc445059e18ca0d1c17b088a177c03983c3034616ac2e79205090214ec2f484370d3a323437d8839073517a634e8ed68a773dec7698f750522125437687050dbe1cb47fb4481861e1a6c2358267100511ae3508ed48347068c44082959e1e1a7478541a39102198a0d0c69d1ee505ee0d0817b03450a0e6b8869d1ae9068e0d0889d07861ab40d188811cc5068e1e186ad11021a6c73041a1858e06740d1842b000619648c4417b888a0b3c039817b11820ac41e186ad03423c2c7808d3d04e2256a0d0c3c30d5a193c45a81a109e61d243388295114106862ef853a82f71114167817b05620f0c3568445059e2204235417b80e605ec27983c30d5a23040d087490ce20a5432788b51141068627983c30d5a11147858f011e1e1b842f48671052a068475586ef05061204134847114fd17a62a08a4d20163fc22dac4f71daa1a6c76b44f78d421a74769440b9ee21a6c7b943cb8d4217a20bdc3c30bbe01cc26884cd0df615bc271863b081605ec38e85cd0f9e185427b883d1091075e0eb83cb038d04162dc85b509fa04120cecabb07e606723b4c6a11b951d1e3508d908e0b12543f4881d0e0a4aaa32fcc4f224634b216ec6a11a2905a663f91231aad01ce25685e70aba01cc32f867080e705a42568073088a0b7239cc69d1ac11cde34d86a111823c3216ec2dd0212140c27e84b711f249e237ec8e50fde02b2362c69d1e1e28946b046918d423dc22bdc35501064e0c24e87ef264d06061c3857a82d312b4039818102d219c425685e70aba197e11384290bfb18cc196cdd10d3a3732113c38703db33d434e8cf082d3179c0848047076a13f418b8311119a07b406e929d27360d3c1b982dd088605a42a28226830312b402385e7076a0c4418b8309021213cc2ae8691065a060488c80ad0602409c892911d0966223c15888510852448c6134181895a0f0c02385e7076a060434886710d8a0cb408484fd0cbe19bc29a871d0fd24c0a196c3c3095a011c2f383b503021a441888317065a44640568301204e4494256832d008e12cc2fe462b870e30022fec4ad008e179c1da8309021213cc2ae8445110246142fe846b0d8a448c315432d895a179c2ae86710d8a1bf421486331b1e0cb46b946fd870e330c1968cae870f1a6c3508cf2855302b415483868d8b179c2ae88b1085211aa348c3c3095a011c2f383b50302042427e85f30be218d432f466d8d3634f232fc65f0cc6391c9208eaa8cc71a6c330c6a11e19197e780864f8d363bfa319c69b0d42373a310c6a11abd17f66ab869b1aa917ce1888317223205cc2c445f1910216ae2d58f730bd31a747b745ab8d421a6c7b845738d3639f22acc69b1ce514ee26884cd0f5a14d402b91c889ef178c26684db09c618ea276c615048d136e2668dbb0815003628384cd0f06474c335800b0019135617a81e482b70d543748083067640440ad8301264a20aa256c32b09573a7434e8e9886571a84195438181064e0c19dc35520ce193c8084227870249e427e863a80930d6427084ed009101ce03984ab0ba6177c1e1821f0f3a011c19d82030b0e173411386030b020c040e944ab80e623042ef8445049a10ac018865f0b56115a24dc33710c109f613e8e7688fb0f0c01d80290936003a039c5e900e511ae6e1869b1b8110a60238109076a13cc85043ef8bbe10a20bcc4e102f10f6e28383ee83af0f6c0eb44138b662382196c5e70e8d088e1968222801b141c006437788ee0dda202c2db10d50ffe310883a83ab16cc0ea4227844e1b121fcc01d13510aae27b82f085430aac150420f8bae083a1f9c4e10cd906562f3819487bf153c1ef43dd8c1e21ca1dfc529077d0e861d983a08687164c1a143d588ee13521dec3c7001d0e7e00f8738871f185c209433b8bc22162186c5d310310b6600c883480a3175402840678c2a019a0ebc50303ae000c25b915483af10ac2e881d6838f) (ReplayFast.packedGroup 6 0xa04148882f11963842140c02500ba3b3c7268ec684f702c4256424f9bba3a540eec3470919073604681d70162003c0e6824f1ed2075c012882e839b02340588e9c811b075c058800f011a07ac350838f0a6a13ac1a8833f0c2e091c012805d03ba07346df8e4d1b95073630b824703ba29341878e130d76073417a826305de4b4418f83b7058907766c28a4d1bbd0236350800f0162075c0ee827b1112075c01280b1001e017474b8d850a0e01142ae8783099a0274269808d077a116c2068267082a454c90783ce84f7003c05881d70d42093e012805d1d923b447268e7683bb10840ee423ba0fa4e5c38042358e4e44420eec05d0d42077210bc54f010a101a0eec101058200947648ed11cee083412783b905ea0bbc17883890e0e0c7c81d833114be1abc52e41d78162003c0eb801d03ba07ac6ce861709d6091c1c7833f0a1637e20eec01d1d5639fc4178efa83af0774058801d03ae02ac0f5c00f0c2e091c022808d21050776058800f003a075c30b84eb048e0e3c19f8535149a18fa0ebc8d50d423a044178efc8163003c2f386bd016200940eb81dd08520cb20eec05f0ca9075e05880250bce1af40eb86328207011c2f383b5062213ac150810283af179c21486a100be1a6c71240b180be179c35e80b11bf2367400e84288163179c35e80ab0bce017c00e84290c7d003e00780b1035d05560aa8ebe835f3d340d0c69d1e9106764678dac82b303e47a241558d3a3aea07cc6a11e8d02c600780a38d421a6c7a540978522232a046c0050aba07142a480030a0e06bc037d31d011d017e0e583230a9e042414084cf0a0611441dd9278809f14f430140498d363a0a007c05f002201bc02785d9047a138431a806f001e178c06e8445011a013c2ec82c90092017c00881e50602067404b823d09c2139431d83f309a2172c8c88676812f411c11d8106809f1114037800f011a017c008804f013102362f1803b085a115a027c19d0bc603741ac80930fca170c40290a910fd012602f801100de07ac007c05f002201bc04b80490bb2169411e81e50a4e0c0400785db01f20b3c08680a3061e055424a8fc3053a1e5c3a6879101620234027415580361c12086c5e7008e0ed410b8317043103e600d84da8147006c377409780be01bc22281d7012e0264216853b01460e9204bc44500be00440378359057a13a404987e50c521024278842708ce14d4407815d11da112c17987e10fd20c247c1809701f203fe06484f681f301bc222862911da12b204bc7c701923f0c768406f80be01bc044801b003e2142044c5a5070e011c10784b280eb083c404406f80be0044222839f137600ec8d8806f0bc6158427e8503018645c42738575087a03e407f808902760c0c30a82c903ba14dc339867b255e0fdc03a8a270bea02b42b583170d9501be02f806f137610f404b84d1099a152c076c4e30185025e4dd843d0e9d01be02f839f007626ec2948011261e19c413d806f0506064404b84d1099a1bec29a80ed021a0cfc3928495024b068403b410d85e2404417f8234812f017c2948671073e26ec987827b0506064400884f309fa140c061917109ce15d429a80f9024a04343af877102b20cfc179830903224e2c3af87710fc6055404b844a80df46c422280890076017c00885e702120ed427e8503062e0c4425b80c324f245c4273857501f203fc0378303089247820f5c445033a178c0238109076a07ac436866f07e61de41f18713075d1f262078389063e0ec41ab47c7988e005c716440f85de0a1c18383ab06ad005600f8014814700ec22285c1014620e4207457789a215dc26647819d4e008c69447499a36008c73d40ed827603b4177930905e10a0e15880250505005669c801518b51c160098c108ddf004c60446df803634f2362c6c5004a008c68946c59c8e008469e4691956a3fdc74a466198be448c69e4621803e309c00a8d028be3007c63080151a7d17a600f8c1d002a33e2063c0c72305176e2ec83590036004c5fd45ab803e006c647453b885a00ec22285e708af21b422b829a8a53007444b44f1803a004c5fe44db80263012240c013003e317a1edc01f18910b3e009801b1829068e2ec835880bf017c1134119a63a13c2039c5531bd5017e039805f0346046402482cf065a18cc167c2cf0bb200c411e84e100ee4e1429a866e80ef3de434e8f74801f0f0c01d842d11a201dc00742cf861e41640d0c6a10d363dda08cc07303d2017c1c381a3088a0b3c46081a1056204647838495053a154c82c807b1d560c248338df882330c3c39490590f2e11a48ae8fa11d4e0a2c104861102310b3e2838045099a1eb429483db081905be350816e83430b3c0d043878b4a0c148d6802d0b8610241778389063e0ec4826862f005a0c14123813e8347017c03981a30e5211a41c385d907df198c14a4387859216d2163c4f71dad09de350869b1da9068e0d1805e83db1a6c31041a38786178c54485f082f7137407340498812011428380310016012411e411984ee4b4c08c40f38a9603ca02fc05f03da017c1c3416fa0b23b4202fc17b00e607a402f816f03460e0416341a38ce2068c1f7446b9b9239346de42c78a76198416341a38e3a1fa40d18f791c9a3da20d1c69d0a824aac7ba416f80e605ec02f816f034611ac47841a383d211140d18381001a))))) (q (q (q (ReplayFast.packedGroup 6 0x23c0a6cf3b0cba36ba0a4c267003e1a847b0865d1b89047608e81458d4238f208ec01f023a09c43508ec90cba364208ec6a11d99045605c88d510c6007413386a11b3e197477e40b9817212b4011c43307361bec2ef800f00820ed411487dd211e045401140b9801e02e408e805d8102183c02e411d8172046402480b9023215cc08e880b037d047605c85590233003c02085e702120ed440a93370d2e00ec281831704fd02e625680a7801e179c053803b0102128c2a18398814f003c1e185e700da100203ac00f00fe01d430b930b028a121202ec00f0082128c1d3805c811b41fc05d40759172003a023c00f008204142ef842b008e450a039c00f008204142ef84a32206140c1ce405f803e230202ec56d0a92023c0db84fd206900ee00780410075011e20883f3114a11ec0e340459e9a3da44258c8c80771d3c2b04023817201e200acebd189e212c763400f811a003c20f81d7008a00ec007841f00ba023402f802309d60e3c081814d0f720cfc29a83871946359470f801502dd008e02f803b001e107c02e808d07d609ec65188791aca211c02383871bb6341c23480230e51011e01d800f00ba02342f3804702120ed42798309011201d43a0405f8076003c20f8073029a1b443d8808d001e017c03983870076107c0a687b90c420464350865280e700ec13d87b100be09ec01d86d1011a0e1c01d800f083e029c31080730233389c38b8dde814f02341c3803b001e107c12780a7023201ce28086a100e5046635086df00463422053cded1bbe268c2a9405f807602342f3804702120ed402f84f30612022403a86d1014e046489186a1186904663508d08814f1cf461b403b801e075c20f808d00760116283804508121e0c08e84cd0b4a150c08c403b801e00ec02e80a719de1a8467640a7811a029c1c3803b001e107c02e814909d60e3c3dc833f0a6a00545268fef19f9052604680a7070e00ec007805d029235fc6c5883319f90526007805d083e00ec053808d070e0524160823b03ae054c39487a709ee0d1c350869082a706443c08749052206e20a4cf791b963a5c4d182351da1029e01d800f083e017404685e7008e04241da84f30612022403a85bb06d223ac7f886a11b9100ee113808d014e0e1c007841f0076185c275838f0f720cfc29a85bb149a02c40a485d303cd052629a85bb149a1cc452681490e422abc3b881570de63fbc3be40b19fde340201dc08d014e0e1c00781d7083e0174160803b08fa050405885e905060a02058c18109ee0a642dd88ca807702340538387001e107c0a9803b0bd202c4141c1dd01ff154c6c240b19b12306c07f8d768077054c04680a7070e052401d8029050223ec05887a11f061cac7e185ff23fa0c2417e830104120bcc9d18357075a26720c0c1910be2060414c8553123a146462341819cee1c5c76b41538322003c02e80a7058208ec046838703ae107c0a98181053206e60dc86d9140d060627b815393461c843b887a302a60cfc179830920b212b20a9c191156a054c0b88d2e814f02342f3804702120ed42798309011201d41418181014d0a0e046800f0bce040c03a841f011216ec21488fb050202c43d386a1226233fa140c7471b1d053600780870c2e02342a78323013a0e9c24f838d0afe1214061814d0f89036e206854901b509ee007937d001e0214191854f09fa140c1c6857f0185093e01d802920f5017e02f800e83d70ce480d41cd839a1a840d041cd81463d3207fc213155d0236046841f001d02c61a38ab4811b089c007808d01fe02c412781cd0a9e0c8c267838f08ce134c71d8e4707a21f3423441cd801e023407f80b1049e09ec14081d71ae607340f58e3a839b35cc0e68dd6850301741f582830502374c04b8892850713ac1c7833f0a16375a140c5531c7509ee127808d1cd9093e350808d001e03fc02e8e670162075c38b8d750a0e01143c1806f023902c604680b11129075e987903d09f2153c3c181b48163023405840ff811a03fc715808d01fe06fe3508e2c81ff003c04680ff0bce011c08483b50d7a017c2798309037e1a842f386bd1ae610a46eb41bf851a376207fc89501631a8400f8e48811b003c04685df0aba03fc05884eb071e0cfc29a801d037e1954526832c837f18cc0b7ca4d0c8502c6007808d037e03fc987805d0476177c2ae80b103d20b0400e816f03ae37246e88d691b1e370c1a385ff04d20bd47e941d78c621d1a0b7c05d02de075c148824f1196154c70f424f8aa63de20ebced71bd63b3c0c8829d140e1b6c36c8a4c82df06fc02e816f116a1a842a98f6c837f183c451416f861e01740b740b1801e023407f85df0aba0074058872b01fe177c2ae81090f3a140c061808f22e218cc6e88d691b1e373467f819b868e06fa07fc5df00ba153c19181cb099e134427e850303360eec24d40b180ba02c407f8e75049e3a7207fc5df02121e7421485031bd6030c04791711c46342417c89d2816302c435082891ced02c62ef84290c850236007805d0162075c012808d01fe185c2758247071e07ac19f83510a6a09ec1408a4d08d50a0630b8247004a387c708829d243226e43c782631f7a4b4422a82c505ea0edc91b427b9bba29346c141cd9fb60d1c31640ff801e075c04681cd04f60094140854f0646133c23384d307a203fc3e74281804a) (ReplayFast.packedGroup 6 0x10cc0118f57066e0514227814d06a608c491f86070c120edc2e7869480bb3aac2a98f06808b005400780410bbe15843a78503020a01140ab84af02a60ed418b81eb030a0522022c015001e01042ef85610e9e45c429a8073087a0224338803b07860e6c219802310a6009c7ab8487016e15a412982f50412011402e806d1d7a39540e88f4480db093422687df1f7a29ec44a85531cc90176723881b1dd5011673a8e2b1d0a024473f4015802a01d401d81af0076003c00a804100fe0ef400888c10529005601d800f008a01742408089002a029c03688c118de3ce46d68f490e7e3522053c4811d56367477d8d3d18be154c1098ecb1e0e1cec299870e802b0114044801500db040c06f80c6802b029c02280890076003c020805d03ae179c2c3810900da0ed440083170d2e13cc27e8503061202b418090270186075498382f124ba182c243833f002a09c4236832d0fce09b40b440a7808a022402e803b001e010473f85e702120ed42798309038d01760078045007600a490f8295003e23040d74045801e0104053804503d201740a08144823b1ce46ae405d814e003c0208119094601743f68157090a04a2022c0a70076011408e84aa808b029c11b803b001e010402281bf0bce04241da84f30612085438d880b04e331bc6d691231a9108567638d2d189e363c7698e3b09ba20fa022c0a7046e00ec0078041090212ac1388671008a3af41448e54808b08540228e5b109630fa138c10909fa003c2f380a7087a110c2084045808a0d1c2a0900e842b179c7638c4f1da638ec212846d15360852053c00f0786029c08c808110a6040c0a24119807608dc08c824f035d046644a8118849f0094460424d87f21c7423687e91eb63b5a11bc03b052908d662785531909075e73f8e8b1d0a212c62241c78cc236720dfc6c51cfe3a2c7158d1d1b06335c62241b98d8a230208cc8c11ca9029e08c80a6832b1a24303903b015900ee01d81030146003c020803b2342004439b403b8cc600ec04480c701be017c05140ab801e0f0c9bf85e70156147a0c1c1710dc90606184869b0c661a846af9123191505ce0db83f70935045e1878f8882074df406fc50309fa003c251839c818f003c26884cd0aee150c265805d090902e62e98587043e464c40086c90c060adc05683010b0102ae02085e70b0e0ed44008173062e1622024c541068e42fa01dc0b900ea00ec02480a2807702e4007804100fe0ef400880df0076218c05588b30416147201dc0b900ea031c3a7803b001e0d54374843d029a18f201dc0df017201d4063803b0a06093407fc5df001e010403f82ad032a16bc97a808c81bf0f0c05c8075018e00ec2ef8211001e010403f83bd00220e6c24388a70d423c0c38e87e9106d031e007804100fe0ef426884cd0ac215bc2e3824704ae155c20682a524020d0a01dc0b900ea003c020803b018e01fc1de801101be230481040df801e01d4020807f077a004402486a11e76193c6d74049801e01fc02083bd0022230201dc0b9018e00ec076832a8077003c03f803b067619c406f807500921a8400783c300fe214c68f875b1d3501d6007804100fe128c30b882d00ba13ac12385490b420e5c9b980752385031e43180b9018e003c03f8041077a004405588b30d42083477e40c78172031c08184ac818f003c05c8041018e03fc26884cd0ac20d0c8e981158b8e091a07fc0c7017215cc076c00f00820f0c2f382ad032a16bc223889f022e0b8494b40c7818e042412640c78172093401dc00f00820f0c2f381950b5e111c01d8317044a053408b40b9878603b4039866304ee02e435686a10d3623c405185111ee102e613b80ed001e01042ef85610e9e04540f480b902a6031c0f481bf0d361a840c080ff1b95060600780410bbe158427988c91abd03b605c800f030203b20a0c033234103b605c80ed018e045433181b90282060c263830f05ba1a843638e5c828302e408a81e901da06e411d8141046e071c10586a103ae08d409388c90d6a24e211acdbf0d4e372a0ebcd530d4e356a0e3c0b9022a03b40dc80c7037f154c46341b98172045407686630cca1a846978ec910ae36420c1c553187503b605c800f01da060638784a1088503b608a81e9017203b42d985b9087a45c40ab808f02a6095a076c0b9001e01043a784d1099a0d0c0764157801e010421e84e722e206dc2ba8005084d045608a84ac82a7003c020843d09ce45c42ba8427000a03ec14382f30b420ff41ab80bb075a035207dcdf1022e03ec17f831f075a0e4406a80ba822b02e408a800f0082177c2b0874f020a0ed40f58309062e05240c2861f001e01042b084f30c66448c0f6414d80fa15141a7818302d505262ef8041076a0c4411180ad054e1c3208ac11501be045405c8863023a1a6c7298c3d109639620a2c7c9089d045605c811508421a6c62e8017051104560a280b9022a09f408ec00f09464c1a08ac8d5004a052205cc0b9022a23c40078f5704ee108413b86a11b3e143c78441158172047408a805d029a054c34d801f0c36154c4608e51141623320a9c3f9118238ca0a6c05d004a054c3508267029a1ff423684d30b8a133c17a853505e20cfc8074153804a01740a4c6a111823afa02ec05d001d047605c8115023a23c400f8267029211cc28885ef0d42134c26684cf09fa)) (q (ReplayFast.packedGroup 6 0x5261b686cc8247048c41040cb80fe0ab401f80cb029205342e385e1213a097495b83510b460b8c0568311257a096c0ff414d8292032c03f82ad007e43d42d7881f062e1014056834d05e20dc412c414980fe0ab418d92a121ea4ea42e3833303dd0516133836682870d1c00a41418b4e211209cc5e10ecd013e02786048247179404084a90576048a094c2210159049e20d841d18d5048e01f80bf00ca080a08dc1711f9a20a4372411986aa42d208bc54124d21ddc7e6410d8d1619aa084c127224246ac07341058a9607da081c4f321ed03fe95092c90541032e156824720ce1ba494b85c7062e032c2d740fb81060d54374937904bd01ce443835921360c6c1799067050e06b403940f18a82287a077c8690eae0032022c0870c2208e430e8477008a150c01d84e1086a0f82076c3150bc2185c043831d025648aa075d0fd273a4e0206fc0831fb1036e375861d0971034630b808707520ecc16292b6818f124c1f840c581921bb43ed86e2817b178435e40958a9e133c26885210a26166c04a40b981023e7a05bc37302c9029e1e380a680eb0c6c19382f309e601d205ac6bd00860c6c04e930f064e4b2408d84ff028e0c6c84d82f3050e0bfc1ff835681570f1c2a780a781e2133a049c00500061ae422e80c481130f0484d831b110e0a1c1ac830707560edc95e80b5058501d619f810a80e74b24183406d8386144c2cf816680d305fc18d81a7219a4b248df406789320a648684015a4262752009c0130029017624c87ea80af103c179404790e2118a022c0870d260dda020c4eb071e0cfc44240238a9e133c2688521010a139423a80228077183c04084a710e21182019c41b0915008e253845e802b108c492400f853206ca006c17101dd002e0078041002a141c266800b0946048c02283bf0819002e00a8507099a003c02083c30016008c00580150aba177c28384cd09a2003c020800c8017005428384d1099a15bc007800b007600ca022c0150a0e003c02084a3085e036c091400d801a0d0c8e9403b802a141c00780410786278c16a813900d21612019d1d303560902011c1a700fa03ac3424015802a107c0e6805d065a003c01d805d002a0114020807f077a00c401980470702008c227834d06a248fc1db85a100221ca43cb80570b8e019c26984e509c20f642568193081a43ac279828b03e20e0c1598c3f00c231da02bc00f008221b433780d50a6a015c05e405d8c6600540078041007601fc1de8031008a00cc02383810046113c2d0801100ba019c27284e1032643ac1458e8f0959019e00a8045007600cc007804100fe0ef40188047070213342818403036d017600a800f008200ec03f83bd0062011401980470702008c227834d06a248fc1db801110da158433780d50a0614d402b8396808f03b4084403b802a107c0228033004600ec2ec8031047a079426982f50602043402385e300ba01b416780671b5901b600a841f0146017600a804500761764018823d008e178c0f28301021a0bd4269800f032e00cc011805d059e019c6c18d8f1ba237247ae8d6880cf019c68e80e71889019e11a80e71a5a154c6ac405d8c660054022803b0bb200c411e80470bc60794180810d09c2003c272819305ea134c02081970066008c33783f30a6a10341ba83d300ba12b4187806703da1c7439487230fd21e5c3ab844b03ea3f042388de480cf006c00985ea80bb4c44045860c808f003c02083f30ac1011600785fb008d00ee0198023002a107c022803b1d7a31bc72a8f391a92099c889878b221500ee00a803b0eda01d201dc067002a19c4022800f008200cc01180990bce04241da886d09e6140c184866f07e61de438d8535007601746c78cff1ba2066c6e6405d8cbe03440b440458066008c0078041002a0264022805d0bc601cc036807d089e0d3c1a9923f076e0afc03a84f3080603140c781170c6501d626684e10c6901ce02284ac80db0114033c023028901760118015001e0104436844f0c6a1f22022c0330046003c02085e702120ed427981808077010483583e1000a0fdc0db4033801e010400a841f053610b427284e103260fcc2064023801e010400a841f06b21f0404987e50baa01f442d4015801e01041e180150bbe04142b08503006601fc0338211008a008c01d80ab0ba6056c0b9403b802a01cc08c4023808a003c020803300fe0ef400883c3002a177c1088073007611f4011833b0ce201747758e551a92270c7a0405d802a11f4019800f004601fc19d86710736121c01d8041077a00444608e471e1e150440d4045878600542ef80330422003c033807f008215843a78503020a139c8b8843d10a60cdc2ba81b701fe03ec1fb82ef05e6218417f83510b860a8c2fb85a28067005400780410bbe158427980730076011403680331dd631bc6d68d4902863d22019c0150066003c020803b0bbe01cc2b084f3008a01b41e181050ba6079c05c8075090223042408eab1a7a317c0e3805d22260c2435687a705e63c0419f89d480eb022468e8e85117e3a62019c04500ea07a4036800f0066065c0a2407580da01140078041002a177c2b084f300e600ec0538e8500ea09c2053c00f008201b4022803b002a177c2b084f303720222048c69d1919022673f81c700eb0c241da406d808a003c02080150bbe15843a7810508fa) (ReplayFast.packedGroup 6 0x3c1a06fcdf902de13a43b740a3803a1632028c0510d4a22ac033c0db003a49040e18f6c80a3126414c81bd0faa404c3d1920319be05bc0338e1b00a237ea03dc101001e0504051807b029a037c0b48ecf0f123af20b4c35520ce1ba4041841302d204140d740df858e04041aa90670dd2020c20980df02d313cc26684d10a9603cc88a903702c9037e08290670612203c7a28eeb0932037c1ac83f518de16746a4414d8282002c03d84b50146003c9878671029a13cc26684d10a6a007411d81910e3a29343f4833f05e20dd40b4817f1e8a126452286d3148505a67a693851ef1053600e816880f7028c080800f0282002c03d8217010a153c30b84d1099e4e4476784f309a6117c24c846708ea3aac01286fe80f7028c0078141029a13cc26684d109a614d40e8802503ba3b3c6f5849900f6157c43a828b189e1f7476341dd89d60cfc5268e1f093241dc20d841d1c2206dc61a41d18282053427984d10a6a133405181d11bd63aac27482f71a590746275833f003a07420a6c141001e028c0a6802503ba25f476741dd871e13ac29a833f03a3293432a417988ce12e4961414d801e028c0a681dd1d9d05360a0838f09d614d419f814d03e205be6fc80db1c3105360b7814d0ca505be0a68e268147003c0a0800b09f6028c2228493104612d43eb8761047605bc08084fb02f104168338105142505e60058a130d421a6c29a92d5054a127476a416f89f64c3c33881911316291451e83090d660bbc1218a40814705e4051800f02820f24080800b012a1a840b741b78fba06dc3dd416f804a13ec0b7897d1da105be012838f09d614d419f816e82f307440bc88a703a205e4007814103ce07ac2ea835903de3ae469284990ee907be08a866883d71a847a141e7828208ec00581d102f212d400784fb261e19c40c881e70baa0d643508f471a9600844be41e78f2a3cf47a186f5148905e6007814109f605e43508f0903bb00744be417981b61a847b681dd03cd036e005860f01b611dc002817920d5077600e871c83a3028c080814103a2002c10b80850a9e185c267939108be11d446a41d1801e190c27d814d803a27249058ff0801f050400785e50d7a002c46c81dd084207740a68141001e093c0e841dd8282003c0a681dd00163b7c06e801d0016490479141dd83a2002c79884451dbe3ad419481c70cd619c46a1854105ed07460e8800b1e2d07460c98234829b0504350814c837340ec3fd414d801605320c9c5e5023e07ac1f44153804a0c6c96481b901e9053634d8f2e801f003c012814d11820502082c53509a24a7424e400f8282003c082815b032608d400581531b49064e00580731b4904160078141001604140c9831b21360bcc17a833f0d420b4475b41a1a61e04420c9c00b11ad044605e808906360c9c96492f309fe19ac0a341058282002c4548141001e002c03988d6801f050400581051e5205340a081050222003c108415b80163b7a088c00b0222419c12386e906120bd476f80df0326319c0ad81091a85044600586711e52007400583631e61041608081410016044408281a1001e0742082c08306aa419c12386e908260774082816a83bb002c81b8193115104460a0800b029a111425a930f0ce2064411d81dd092a291400e811083bb002c0d0c69b1e4d044639187610d6a1adc088414d8282002c0f781a1117a002c0ee814d013a1af46d2414d83ba085411a800b1e623694701909b068e05320eec00b03ba027435e88d683bb07d401281ff03ba010c18d82f3050e0cfc1ab838b25ca082429f41ff83ea07420d0c141001607fc11881a11e3108c60ff81ef004a05041188289046b002c75a423180160e3c27585350a9e0cfc5268e0283ff07bc0a0800b11760094144802503a2002c1c784eb06aa14d419f8a4d0ed507be0a0800b03de07fc78b8edf0282085400581f71b490856005812b1b4907fe0f78141001622ec0a0800b03ea22a40a0800b03ee235a0eec00b1b42369c0ee8d6283ef022405a41f5801604ac46b41ef8282002c0f78f17020205040ff8211042a00740fa81f6842b153c267808500163b7c9c8847508bd084600588c283ff0e3c2758535067e07c41c7854f03ef002c70141ef8282002c45d8101001607bc2a7808525aa4e4422f82a507be22a20f7c1ef003a002c0e881f5001e37fa0fac00b0e521e9c1338a4f21263caa0e8c00b03a107be1c784eb0c2e091c29a833f03de07c600e8a4c83df002c3b541eb855e021c3cd90310c26179418880ad0a62065a095c6170e3204aa0d6c2990e3a123440e81ac83cf1f6c43b41d787da33fa095c043063613ac84d812102560ccc0ff412b82320c6c02180872062048409581fe81db308c0768c7882af00940ab41d18d423ada0e3c2af0c2a43f20b3c167060d070e133884c82430c6c02182a1066a04820dfc599036903b618d80ed062a06e615082f2836f0c4415041b38f9e098206fc3c101bd06b636d86568357108c772419f8396065a0cdc6130c1e3daa028c64b07d6014406d4197878a179481c41938b860d620c2cc71083a3bb20c0cc79083a3bf20bfc49321a905ce2a08fcc82d31c743ed882312fa3d120b3c3b70585056e01080171829055e0b8819e815702ac04a4153a16a426c19f814d85ea0b4207ad09b0cce4a82045c3d5011603d206ec5e501b9))) (q (q (ReplayFast.packedGroup 6 0x314c43280151d3d031e02a81410b4a46b418282ef071207a401685d30c5e04841ab8309067e01640e480c70d9a057426884f3114203cc34e8c610a463bf2079c867123e31744ea8f8521c9031e02a81410b4a46b418282ef071207a401685d30c5e04841ab81cb078e01644f18227039a0a5403d88d480ab05042d291ad060a0bbc1c481e9005a174c317812106ae0c240058059018e1b340ae805501e603d42fc40f3820a1a7478f4055899e134c26884f300aa007c83c841d03021a7463a40c783960bbc184800b078e01644f180c701e6312c07a8eae818f031c079c637044d031e07985ed044e031c0aa412187660dac4c74089827a16e4044407183c64b2c8588070823b177433d8675070a499c06041198c1e085a088c493092a3b6a086c27303c60b6c12c4101820204fa085c02d076204ec09f41058392392c2d24103868e15045fc410183161b3207ad0e501ea1e5a07fc05f1d7503e600f803281eb084c21282d88033006422940f380320f6a037c4f30a1101660a083590baa01bc2e884e9005e03cc02c84cf0a8a002c46d83e681e701bc0a084e9099a133c2c9802f021a15141c9406f82821aac23c84e9099e00bc037818880b30164274800b005e03cc27f87e510b611041f140f380161f943b2805881db1ebc28940eb8c2e03aa045c08b0d2e0ecc37840e18ea610c206fc1ed0239034e00592d4818b179415440b98b0e1bf205bc3ab07fd02d6005939081630f1405c40af84da0d12051d21d2006145a04ec4a510590226271818880f7124c06240778c26085a03ac0e1071d003e007843680e7335434e8cd2801f003c1134067999e00cc6724051876e034a00bc51d0529003e44880170bca1af402881c70502005c02881c7001e01cc00b8051038e05040cf800f00ce01d42498a130a6a133c2698831114101d600b8051038e05040cf815480cf05542498a130a6a1f9427b8d2f0eea3b5a028c141002e179435e805100ce0a042f286bd00160abc30a80750eca133412b91d30b2e12f203ac00b09a21ebc96a406780a2005c2f286bd03260a02028c017001e0504033867100ea13cc27d84cd09a2095c29a91d30b2e12f40288ebc80eb01d403b81552636284c01285411d5901de0aa931b1426008429a85410fca34ba03ac01d0bca0abc0dc8ff121920c2424382f3050e08042d6835105d1019e00b800f0326019c039c4fb058d019e00b814103260074033867880a3124c1be8ffa802f003c0a0807300ea014435e831b00f6027417984f306a602bc18d82f3067e0a1c35e85c72136221c0ac8a1310463eb429a87d10faa119c2678fbd0f460dd412582490516098c13492a101ea191c112801718f5014603a814100e60144007807701f202bc27984d10a6a0a640ce82050b061b6c35a8dd080ef002c2a7808509a24b5427982a502da0cfc08580f880eb05040398077023201ec2798075025501ee18d82f309a205841934075801e06f43ea88170fa23ef424c814100e6014403a8077023202f403d88a1004a03d4145865702aa284c38586d91d9101ee00781bd0fa23ef4039814106360bcc1a9909b050e0464443808906b202640b380f480ef0144007814100e601d403b84f3050213442a584cd010603cc1aa90670dd2020c9bc9115016e0c1a03bc281020a067203ac217013a185c35e828080e705049878051001e01dc03d867100ea01ca03dc077047e05049878051001e01ec07c8043063602d484d81f705e60a1c32082f506ae26ec1c5834925c901ee987807580ea17f203bc141261e014400780770ce201ec039c0f9064e13cc03980a3004a0c9c279831b050e0bcc05e80df0f0e1e147c781b310463cd2039d30f00e6044203dc141001e0144987807700f60094058831b064e0bcc14384f3037a1f447de80df82a6406407a40b192fa13cc2688535143e067203dc141001e014498780770ce201ec14081a1064e3ab40818ea080f705040078051261e17f4039831b21360c9c179828709e6048407f8351037a08943e8839f1f7a03d203bc141261e014403b84f3064e01ec0808d8a80f701440078141261e01dc2798327099a134c24c807b004a41dc20d841d050213ac05886a11b7a06dc61040b19b7e06dc076407b80a20504987807709e60c9c2688535099a0a04275833f01621a8403d40b19ad6367c27480b080ef0504007805100ee037c080812b9d9e1a847684101825603e63b48dc881bf00940de87d10fb63ef406f8281063603d417982872031037e24c83c70256021c06f80f90d42308423781d681f3308c23783ed1a01037e1c78549004a002c0bc871e80ef014403b88a102560ac203bc14100ee01ec0fb8d8e80f704ac19640778d4201dc0fb8d9080ef04ac319405180a2003c0a0807b09e613ec268853500ee007427d9385035d01ee03d8051001e02bc03b801d0f1a03e2057c1bd0faa1e8c133915281473b9c78480958a82284a028c07b0202003c0a0800b00a20f2404a8025014613cc27d84d10a6a037c70f80af1ef1037e24c858d035a389a051c025047e25f435280679fe20c2417782f3050e0bd419f83571f3a29341c582090a6a4b9410080090389014603d8101001e05040058051010a153c26884cf25aa4e4422f84f3054a11d40b6833f021622aa028c07b001e050402884f309f6133406f80a300ce) (ReplayFast.packedGroup 6 0x40c27987e104c63e3c2bc87151a9d0426014871d226206cc3d388c101c63d9c79b900717c63382071d18d045e15e417a80e281d33c3469d834722623fbc234854119962f8c77440e5802a19b204dc00500520054072813d013603a4077c69d01f2354a074c1c90e3a288443480f90fb6119c239846d0eae1dcc006801705ea13cc17881e507ea0cfc2e189e9090e48bc7e6409b802a174c8c6822f0af20bd4131869d01360f1c2a9805f1ab605b46a540e384c6026e0b8886900b61c843ab84150e86026c07140e5802a1a744d1405b8e4624943ab84f3002f05c426684d109a614d407488291fdd00160028679000a00542dd800b002e3a7c6258eb30016005469187230eae1ca43cb911f0f9e05c426e850d001a039417a805b21dd005e00280150b760582002c00b000a1a3400280150b76005c0058f2f001600540338d41068e07243918ff9236a1d5c147829102e23fbc1358feb0a6a14e426884cf09e6134c15980e501d2069409682fb0efd019e0058c64802f00542dd81550aa6002c1e380150d3a31a46a28f2b09ba26c44138f250d5a3c7a002c0150b76001400b80670e9630ca033c0150b761d2c34e8c36802f00146fb80050d3a37ea002c017002a16ec03380ef000a00543a58c12800b03bc00a85bb0e3a154c39487210fb61e9c3b88109000a1d2c6454005800600141a3810f0d9e13cc268867f0a6a1ea2084c7210ee21c443ae873b0e521e9c38e87cf0fb6154c1e3811b1b9e322c7bb8a2d09de04247b8411b800a0d1c08786cf09e62214268410f868e05cc7f789d518da14d40cd840681df00542dd801501de1d2c2df40ef878e1c742a9848b0366107434e84dd190e31e445f89b10ba61ab40b68f4280cf005409e8d3b002e001409e80ef002a16ec39187570e521e9c0e48c5d1e1a019c0b883470286492c849900705ea3fac433828b04c6332c0c784c903c103be00a85bb0aa61ca4390877108d234ec62e8f0d1b363c14665811b068e05cc29a80531dd1005e2da801701e902c600580c6802f005c33840738c86388a024c6430f49005e07781e9021e0bd400b80150b7601cc2dd812102d2122c058841d18da322c0248c7c82431c8c3ab848b083a00342df40ef8f6e07a408782f5002a03bc428410f83ca174c09040ef802a16ec3918757027a019e7868fc1068e134c8db8fee802f00542dd800b00ce175c0f282f5002e043c0a68d231d6603bc6f1414d8e3a1c8c3e7875702a605346f4885518490536006814d1b19054e3a58c0a829b00340c18c4c821f37846908c490306361a00bc0670bae079417a80150b76002c00b810f029a358c6148d0502f638020a6c7230eae002c06f800d1b4605c400686e518c9043e6f78d9318a6060c6984017802e019a084c6ad1eca043c63a40178bae079417a80150b76005c039c3c70e3a1c8c2a9848b03661d5c20e85bf00e6320c00686a480e71ab44698c76802f175c0f282f5002a16ec00b8f7f1155005e00b83c70d5a05342fe815b0211019e00a85bb0016019c0058153002a16ec0b3863100e5059e2dd816702d31ca42458469083a18aa0b3c631111d054e00a85bb0016054c033c16100cd054e0b380150b76054c0b7800b0aa63cac34e8f2682a7059c00a81e902d205e40b7815302430bc41778389024105e600a83c70ba607940b6815385ea16ec2a987230ea2054c35287570d863f020b4c167002a05bc2dd816882df014c1668543090905b630991a482d3154c455416182c222820b3c01502550586245841d0bd904861ab83b10241056e2fe830f052904861ab83010241056664c869d1929055634d815a82a7154c3a88c10829b34d46068cf91d0e34f209fc1d506dd04f634d82948277002c9c64137899e1ef40694131a5de1342089c1130aed04ae2bb800b0227044c3b284ce82271ef408941118222125409882d318c5044e8e980d28217322c3508c8881231a6c0484105844e01ec0e640f5801603ce0638f2f0d423cb2063c69b0d3a3cc2059c01f003634ea037c01f003634c2035c029045e18e42bc40679a463a7c7598eb109ba26c202ac7571f8100568d6830505de0e2400a80552706135c085832480ab0504005805900aa163c02c81410b4a015400a91ad060a0bbc1c48309067e0f1c01688a10c6e223c2c588530eaa02cc1ab813706d616840ef820900d607cc3c987a304960a2c0374055802a05042d285d7060a002c02a801f118618dc039858b0eaa1a340338f2511023c62033c69d1e2a01247904055802a05048d6830505de0e2418485a50ba6175c19f802d00b2072402a835706da0dac07b81df026e082403585a103e61e5c3c98fe10f9a1e8c07986370496019c145858b00df0304243806f04ad019e063869d003e019a079c0f30d3a3b2400f81b281e727dc4cb869e80ab050418282ef005a18bc00a91ad071216942e985d7067e07243aa81cb069e02b411581df04c6015431b82490f4e1f34063869d19ca265c67540c799ce265c670405582aa015434e8ec91d9a1164662405593ee1a7c22c8cc0802b05048d6830505de0e2418485a50b86170400583c7005a016400a9383069a04fc1978df1015a0404268827307421b5c089853506f2077c12b8255041219ec0f987970f22089c0e6844d089611b40884015828216948d6833f001601640e48055018e)) (q (ReplayFast.packedGroup 6 0x1e60af82f2802707942c3801320020874950877b0555004e2c3821d007201b480083050025016e00d841d00b501b610e918680a7048c007404b886a022a023c587005a0c14080403d810e101c025808f023e128498e8078806b11dc27083e0802f00d403f803d00da0ad402984a9002e024c05f864d010a011c1898648810b021413a827902960d92042d2d102ea488a041cd5902e2387a03dc5d70b0e058c80040738196003a037c07d017d01b615a83a3086212a402985b7006a28ea022c0870dd6187402284b880d71e9c3c5818680c7018c210805c8077020401d854307b9018e03183ee80cf006c689406380b2017406f80210511017e048810a80bb001421b405589261f6c3f48763104500f644d8806806f006c8d940178a92027200ac3c501c1004e856884e801b174c11681e305ca013a002c141002a002c00280410026203c276824706aa1ba4041857b022a419c30b9379031e40f418480ad001a09cc086929700620764145814b05be4a7426687ad09a6128430281cd044e40542498110802703d400280130bb200c411e84e5002e153c042847509a20f9406b845e802f16d40098005006e1764018823d09ca005a01bc0050bb200c411e84e508ca001402080150bb200c411e92d909c2002c02a806c802f119401885d9047a138427285050185004e002800b002a0174009806701fe3aa2009c01300ce005c0e687891eee1a847ba40179e1a3ba41498f048027019c1e38013006e2a2400b80150166001402083c717662ebc69d8ee91df23c2c03d8ccb00d6317410984231d0e366c05389e3007a069c99485350a8a4c940a7926f0cfe0cfc3d087e109e61fe4124844d0896018c3cc856304ca09ac2478489025e0c2a01bc015000a0104037801780be0732009c3c70d5a00140f48013006e005a037c0b31dd23bfc03d8471199601bc05390c1265101be09b85351f75019e002800b002a019c02ec2170a9e0214309805c80d700a42e44067802a04f406f88bf0399017609886a324ba117c05584b880ab01f40824049866e14949ab40378bba174c02082f105de0d4c0248313006e02b4347885d0c0a14bc19b404984460c7c93183b705090106180939a806f0764116939b0159005e2e981e500270c04005801500821ef400987ad02760cdc00b843f006e03a2009c5d3078e17742e682fd0602128429586010c0e1a3c32d8659045e41fc00980ac80830c0400284cf099a152c2a2824307ae005e2e983c70bba17343448601032a01ac32d865924ce004e81e80c10209001600280730092001600a80df000a00c42ec823d09a6079417a805510d1003601487f303ca0bf40564005800a01cc0248005802a002c009806f000a005c064858f001a350402f80411e290036005801510de017402084dd001621a44d887571e26003417a832080bb13748944017802600140588017001600546a0804100163c54005846d00ce47bc3f48f5b1e5d005e058800b1db9004e02e8005078e005404a801300521d4c06f80170166016c0209105083615dc3ed8f37141a338200bc0b319963c3469d804101e23ba2009c09500ba001400a85bb0026005c00a80f91a9d005e02d841d0c4d004e00a8d3b002a16ec07188690e221d5c3b98f8f002e13cc41180131f0205cc19f8f050746332a04ac005002a032400a80df000a0104002805d012a00542dd809700b610746364097800a017404a80150b761c743ed87e90aee13cc23686cf1eb6322a04ac041002a16ec38e87db1dd21c8c3ab83c70ba6025c00b84f31f023c1202ec015000a0174064809501de0014020809509ba005400283c700ba00a43a980c9013615dc51089b101f2119c799813f25bd026e45f815908da124c34e91df1aa5025600a866d000a0f1c02e80290ea6005404d84450aee13cc04a931b111902564d180950b55032600585d3231a1fcc18082fd015a0d4417984eb0632044a02ec015019216ec02e874b0b79017600a800500ba032407285bb00b6010409340e5917e03ba064c05d002a16ec00280c90cda038e02d804103563152064c4450aee13cc34e801398c2004c77e405d802a00141e385d3012e017406480df002a16ec02d80410d3a0612064c4450aee13cc45f846d026a1a746ad405d800a017400a88510137010434e8eec812f18548d2405d800a039400a85bb10d21c743ab87db002e13cc864931b1f02121c34e8ccf1e120ad430a811c800b017433c805d0016230c00a805d134a001404b8ea91a56016c071841b1d89025e04b801500ba269400280290136032426e886901f226c43ab8ec3001a175c26a409b802a01744d2800501c6026a064c0f91a4d026e34e8d2e812f228402ec00b012e1a340028097013600540598df700520f1c0e48e25020615c45f18ca5019220740d98a091c1e05b470e805d1c45040e0028097013637dc00a844500f611b42bb8ca509e600d409a8e1d01d2277c70740e980520f1c2e9918d045e15e43568301050a01c419e885c8137012404bc0050052002c00a809700de026c76e8d411e5e0d1c08b8f1517c638bc669409b802a002c04b800510fa0054005806f02aa1374014800b10d226c43ab800d05ea07942eb88c4812f001404d8015016600a407481091abe040c6a38be3012e3252081c015016600a407481091abe111423685771eb6) (q (ReplayFast.packedGroup 6 0x4014821d00da02141078071060a4e8a00dc01b002a01ac40587d91e8205446d4401d803600541e580150815006e00c801f08e6006c037826d004e1a7400e83d114a61f2c34186810e861e8c8c780a1243a27548a9835b0ca20a5c1a582450dba1ed2013c06f00c609b400d84730032007c34e801d07a2294c3e587430f46463c050921d13aa0b2c1ad837b06961ecc3d58645053e130c8a980a923be04ca00ec26d08e6007c35484d909ba028c28b881110261d1439680a113aa0d6c1bd873502f9006e00d800109ee000476a401b88e6006400f826d1362006c05087451022145c2b287a7243a27541bd835d015e16a4373401b803e006c28b87291021006e00d85550b622104322873308e6154400f8417083600748d7918e803b3fa4136921d05960334394915310221454312401b803e1b547f489d48033007c00e847322e601bc00d801d08e6006400f84c509a61334279802721f20f32013c69b08e609b400f84190e3a204c28b80270e8a1e9c4ea8341006e151a013cfcf02ee028200ec01b00321a6c00a8f70803701140378019003e00547b9826d1f26441c01988111cda00ec7b440198032000427b4019803200541e54019868e007c262826d08e627543d3879f0e5a1d143e6880d0376027c0508fcf132e13bc1e683d10a2e188c31284c10ace106426986e105ae133426784df09e614d43fb87f50fe21cbc32287bf06be1a1c24b81990dee164200ac06f00c603d425680150bae169400c807300be0b3c00d807b0e960fba00dc0f500de018c256801500e6017c2eb85a500320b3c06f8057039a0174034804b05ea17f437280a50105006602b86a10d363ddc00a85d70b4a037c07a801b003202940e6401980de018c256801500e6017c350869b0bae169406f80f5023201ec712805b07dd00560378437002a01ec21083ee802b015c07a8437002a1a8434d801d00de3ddc03184ad039a202c24883ef115e432c2fe80bd063600aa00ac05701ea10dc00a83ef115e00d406f8067039a006434e80a51ee900660378f7b1f3626d200ac0f5086e01bc03184ad001e01d47bd880b00d607343ac860f0232020471384070032055c00a802700bd01d607a843700de018c256800f0d3a202c03581cd0c1e04640408e23080e006429a801500be0514013c02701bd015e0378063095a0f1c06e807512a60fbc09181cd101610da003c00704ad014698e901a8097000418d909b00960a1c179931d066a0d5c05b81468097000418d8043050e1afc179402b812a0004177828705e6015c1da802b06a60144025407b80de018c25680dd006901d64a9800e80e7175c03d8089043a00e415b92e480df00042da406985e20004177831706ae0dac84d85d70b4a4474095404b812e17042e392770c8e0edc92e847f115e0c1a015c05d001e0254034807d00c2002c056802b00960bc4037887b017602d4067854b011a003c87184b080df0a9493680d280970174007809500e60bb4025807521c6080c2e085c700fe01bc17182eb0af901fe00584b080eb0174007809500e60bb4025839500c2002c0fd83fb05ce01bc37c84b080e701a403e82f3044214b4173808d00de49b405a406980c2426c18d8069034e4ae4143812880bb01842eb85870082058c10c80ad00ba078495086bd012e0b7c834406186a640b202ec05d0082175c2d2858702c608640f08107012e04dc2a2809308fe171c30583b503a6080a02ec0410bae16942c38009000600fc0218413031a20ac0b1821903c5016600588da80ab02d42ca84b0808b0004256803d80c616d201dc26d08e61554312841500fd00ae15382b7015900562a4803a800f002c3b280b4800b0a940d84001800a00041f74005800e00f400a871d01610006022869d00e6016401e8015000e001400583c700021c74106805d00561d4c11380a700aa19c478e826f09e9017600a8073007a0004105805e808b011401e8007001601747bb80a51e5d0176022803d000e002c34d80c7014a3de2022c03d00e60054194885f1ece1a6c7b4403d802a008401e805901bd00f600a802507dd005602e8072800f01cc0028437039a021c07a8073000e009404e8617078e017c1238015008a214c87482270bfa01d43384015839a185c039808701ea001c012809d00be001400a803c800f01cc0e683ef00b2037c0108617000e1b04275833f010e101c29a824700c20242022c073000a10dc06f8617000e05041c784eb042e14d419f83ef008a1a6c34e87d31c4d01160228fef0c8501167f78e22800f001c022814081233fbc3844007800e037c0a0838f0a6a13ac19f8fef0ce1001e30b8073000a07a407583a90762001c068407380e612b405c831706a20bca039c0730959005e00b85d3043e17848ca804e802f174c8ca8090802b10c400b80148123086c2f08090816311b43f487cf24d246e4870400d843e0032044c02900250116005804480cf00740334027804e0222055d3770129029e00780fa813b185c445409b876e0ec414292d6812f0dd40a784ce81170024021803f116e022c0da85b30319025601f800e81274aa43234091a58e180a026c207001d012e2a581a920c500d606d8479010201341bb80c3009600d2045c16b037e0592006c5e10ba6003402782df25ed01b6107806c810b161c18d909b0ab60bca03fc67d0619) (ReplayFast.packedGroup 5 0x14100de018c25680010bca1af400983170622001400385f30082000c01c81fd00a2002c00482ed0115002600085e50d7a001400380130be6000c0fe8311007201440058009007e104c18b8041015a07e417881e50156412c2e182e5113204c2005c001001646b418285a501ee03f42e1815d09c603b42684007800200141e3800f012a438c15d807d2102001c03280be800f001400085e50d7a003c04a90e305760f1c8408007054a034c29a801100ee121c7fd81cc800f01f403280ba800b004c18b80010bca1af400a8005001a014c00790e30576001c06082e7004e1f7434c867724d64e5c381400d80260c4418b80010bca1af400682f10382006400b8227024604aa00bc00d00da00042f286bd00260c5c18882f10032070419f81370a6a005c2dd8a4d0bf9005e00085e50d7a004c18b8311001a0bc400c81c10256065c2e9806d0c42005a00cc06d008e00b40a44017801a004c188831705e2070400a800b00da00042f286bd039204dc1bc812b032e23d4243868d0016005c25d91c6802f15346fd400d80260c5c00085e5062200541808305018a02b400691190012005c0cb86130bb2101c2a4839525d2121c2dd800b00be0fbc28d80f2802f00042f28013062e0c4418080ad0d7a00340628305002d004e00085e50d7a4b3c17982ef050e0ed4007803905fa0c1406c801300c20ae410081db032e005e014812a80274b3c00785e504321ffc05640018026000417982ef008a178400f4001800200f4256801300360c5c1888017001e04e4056939b003a03d4338801907dd006e000801d003616d200ec3110026005c0078139012a0c5c05e85e1002a002c2e884390041006e18883170026005c0078139015a012418182f5086e0fbc00a8013017a1a5409b80f50046007430484150876023c00d4023804a082411481cf0f0e1cec06f85fd0d62017a010cb0d004208cc06a8023000a168c013808100a9008e00a80010046186200ec013002a002c34a801d0c11009e83f80c080431a54027401780260054005837f043e012400b84bf020e007200fc04d05fa036200ec4a1087d004e07a8045003e003c00e801303460fba009c01d07de011400f8001001e00c400a85d9013608f42708013028e0084021831b0f864bcc03c9248804300c42ec81e505ea08f426985fd00be039c06f401f804e00ac12881cd008a009c017801f086e0494052802101bd00ae0228027003e00ac017c3c7005e4204410866a8057026421b828900dd007e01f8031003e2084014c5d9006208f4272801500b2120c1b04027803a0fba00fc587002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34500 : (runProg 6 (evenMask 217) (s34500,get4 s34500 0) p34500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h89 h104 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34500 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3760,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z984 u81 81),Z5229,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1801,(R Z6746 u123 123),Z1801,Z1801⟩,⟨Z2675,(R Z7458 u122 122),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z233 65),Z4755,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z5480,Z1143,Z1143⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6877 u125 125),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2843,(R Z7596 u125 125),Z2843,Z2843⟩⟩,⟨⟨Z512,Z4906,Z512,Z512⟩,⟨(R u89 Z1338 89),Z6146,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2224,(R Z7187 u125 125),Z2224,Z2224⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7761 u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z704,Z5065,Z704,Z704⟩,⟨(R u32 Z1578 32),Z6422,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z7329 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1021,Z5261,Z1021,Z1021⟩,⟨Z1827,(R Z6777 u123 123),Z1827,Z1827⟩,⟨Z2750,(R Z7485 u125 125),Z2750,Z2750⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z4783,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1175,Z5638,Z1175,Z1175⟩,⟨Z2015,(R Z7067 u125 125),Z2015,Z2015⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7644,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R Z562 u73 73),Z4927,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1419 32),Z6206,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z7228,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,(R Z7788 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z747,Z5094,Z747,Z747⟩,⟨(R u32 Z1629 32),(R Z6490 u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),Z7366,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1044,Z5289,Z1044,Z1044⟩,⟨(R Z1869 u104 104),Z6806,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2782,Z7524,Z2782,Z2782⟩⟩,⟨⟨Z350,Z4807,Z350,Z350⟩,⟨Z1197,Z5883,Z1197,Z1197⟩,⟨(R u48 Z2048 48),(R Z7115 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3077,Z7668,Z3077,Z3077⟩⟩,⟨⟨Z613,Z4959,Z613,Z613⟩,⟨Z1474,(R Z6290 u125 125),Z1474,Z1474⟩,⟨Z2315,(R Z7262 u122 122),Z2315,Z2315⟩,⟨Z3372,(R Z7810 u123 123),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5142,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7389 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4736,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1094 u81 81),Z5357,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1920,(R Z6847 u125 125),Z1920,Z1920⟩,⟨Z2822,(R Z7558 u122 122),Z2822,Z2822⟩⟩,⟨⟨Z478,Z4858,Z478,Z478⟩,⟨(R u96 Z1238 96),Z6010,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2164,(R Z7160 u122 122),Z2164,Z2164⟩,⟨Z3163,(R Z7740 u125 125),Z3163,Z3163⟩⟩,⟨⟨Z660,Z5023,Z660,Z660⟩,⟨(R u32 Z1532 32),Z6354,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),(R (R Z7292 u123 123) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3427,(R Z7836 u125 125),Z3427,Z3427⟩⟩,⟨⟨(R Z931 u81 81),Z5185,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1759,Z6658,Z1759,Z1759⟩,⟨(R u113 Z2605 113),Z7424,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5236,Z989,Z989⟩,⟨Z1811,Z6751,Z1811,Z1811⟩,⟨Z2679,(R Z7466 u123 123),Z2679,Z2679⟩⟩,⟨⟨(R Z244 u70 70),Z4762,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1147 u70 70),Z5524,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1978,(R (R Z6881 u122 122) u123 123),Z1978,Z1978⟩,⟨Z2866,(R Z7620 u122 122),Z2866,Z2866⟩⟩,⟨⟨Z531,Z4912,Z531,Z531⟩,⟨Z1360,(R Z6162 u123 123),Z1360,Z1360⟩,⟨Z2233,(R Z7200 u123 123),Z2233,Z2233⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7765 u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z719 u70 70),Z5069,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1599 96),(R Z6438 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),Z7337,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5265,Z1025,Z1025⟩,⟨Z1846,Z6784,Z1846,Z1846⟩,⟨Z2763,Z7489,Z2763,Z2763⟩⟩,⟨⟨Z310,Z4789,Z310,Z310⟩,⟨Z1181,Z5694,Z1181,Z1181⟩,⟨Z2019,Z7085,Z2019,Z2019⟩,⟨(R u57 Z2952 57),(R Z7649 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z568,Z4932,Z568,Z568⟩,⟨(R u32 Z1432 32),(R Z6222 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z7234,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,(R Z7792 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z765,Z5104,Z765,Z765⟩,⟨(R u96 Z1643 96),Z6546,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z7372,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5299,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6819,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2786,(R Z7530 u125 125),Z2786,Z2786⟩⟩,⟨⟨(R u6 Z354 6),Z4818,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u32 Z1203 32),Z5958,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7131,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7677 u125 125),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z618,Z4971,Z618,Z618⟩,⟨(R Z1488 u25 25),Z6310,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2332,(R Z7270 u123 123),Z2332,Z2332⟩,⟨Z3384,(R (R Z7815 u122 122) u123 123),Z3384,Z3384⟩⟩,⟨⟨Z883,Z5146,Z883,Z883⟩,⟨Z1712,Z6602,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z7393 u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩⟩,⟨⟨⟨Z182,Z4740,Z182,Z182⟩,⟨Z1102,Z5379,Z1102,Z1102⟩,⟨(R u6 Z1928 6),(R Z6855 u125 125),(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨Z2829,(R (R Z7564 u122 122) u123 123),Z2829,Z2829⟩⟩,⟨⟨(R Z484 u9 9),Z4865,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1245 96),(R Z6026 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2171,(R Z7165 u123 123),Z2171,Z2171⟩,⟨Z3182,(R Z7745 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R Z667 u73 73),Z5043,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1546 96),Z6374,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R Z7305 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,(R (R Z7842 u123 123) u125 125),Z3436,Z3436⟩⟩,⟨⟨Z936,Z5197,Z936,Z936⟩,⟨Z1763,Z6674,Z1763,Z1763⟩,⟨Z2628,(R Z7431 u122 122),Z2628,Z2628⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z997,Z5252,Z997,Z997⟩,⟨Z1815,Z6760,Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R Z7477 u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u6 Z262 6),Z4769,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1160,Z5537,Z1160,Z1160⟩,⟨Z1989,Z7046,Z1989,Z1989⟩,⟨Z2879,(R Z7625 u123 123),Z2879,Z2879⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4917,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1388 89),Z6178,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2239 u123 123),Z7209,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7770,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z5073,Z735,Z735⟩,⟨(R u96 Z1603 96),Z6458,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2427,(R Z7342 u125 125),Z2427,Z2427⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,Z5271,Z1034,Z1034⟩,⟨Z1853,Z6789,Z1853,Z1853⟩,⟨Z2770,Z7503,Z2770,Z2770⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4797,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1188,Z5721,Z1188,Z1188⟩,⟨(R Z2024 u104 104),(R Z7094 u125 125),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3005,Z7655,Z3005,Z3005⟩⟩,⟨⟨Z588,Z4940,Z588,Z588⟩,⟨(R u96 Z1446 96),Z6238,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),Z7248,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3333,(R (R Z7796 u123 123) u125 125),Z3333,Z3333⟩⟩,⟨⟨Z773,Z5110,Z773,Z773⟩,⟨(R u96 Z1648 96),(R Z6558 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),Z7377,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3589⟩⟩,⟨⟨⟨Z155,Z3886,Z155,Z155⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨Z1900,(R Z6828 u125 125),Z1900,Z1900⟩,⟨Z2797,Z7542,Z2797,Z2797⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4822,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u32 Z1215 32),Z5974,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7139,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3108,(R Z7684 u125 125),Z3108,Z3108⟩⟩,⟨⟨Z634,Z4993,Z634,Z634⟩,⟨(R u89 Z1503 89),Z6324,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2342 u125 125),(R Z7281 u123 123),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3397,(R Z7824 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5157,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6618 u122 122),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2551 113),(R (R Z7397 u123 123) u125 125),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3642⟩⟩,⟨⟨⟨Z188,Z4745,Z188,Z188⟩,⟨(R u6 Z1114 6),Z5422,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u6 Z1934 6),(R Z6862 u125 125),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2834,Z7573,Z2834,Z2834⟩⟩,⟨⟨Z503,Z4870,Z503,Z503⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6114,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2188 u122 122),(R (R Z7170 u122 122) u123 123),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3207 u122 122) u125 125),Z7749,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u6 Z676 6),Z5057,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u96 Z1556 96),(R Z6394 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),(R Z7317 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3445,(R (R Z7847 u122 122) u125 125),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5208,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6704 u122 122) u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2664,Z7445,Z2664,Z2664⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z5257,Z1016,Z1016⟩,⟨Z1820,Z6764,Z1820,Z1820⟩,⟨(R Z2731 u125 125),(R Z7481 u123 123),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u6 Z267 6),Z4775,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1164,Z5552,Z1164,Z1164⟩,⟨Z1996,(R Z7052 u125 125),Z1996,Z1996⟩,⟨(R Z2892 u104 104),(R (R Z7630 u122 122) u123 123),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z558,Z4921,Z558,Z558⟩,⟨(R u89 Z1398 89),Z6188,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2253 48),Z7221,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3317,(R Z7775 u125 125),Z3317,Z3317⟩⟩,⟨⟨Z739,Z5088,Z739,Z739⟩,⟨(R u96 Z1607 96),Z6474,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z7358,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,Z5279,Z1039,Z1039⟩,⟨Z1860,Z6796,Z1860,Z1860⟩,⟨Z2776,(R Z7509 u122 122),Z2776,Z2776⟩⟩,⟨⟨Z336,Z4802,Z336,Z336⟩,⟨Z1192,Z5744,Z1192,Z1192⟩,⟨(R Z2028 u104 104),Z7103,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3054,Z7663,Z3054,Z3054⟩⟩,⟨⟨Z600,Z4951,Z600,Z600⟩,⟨(R u96 Z1456 96),Z6262,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2311,Z7253,Z2311,Z2311⟩,⟨Z3351,(R Z7806 u123 123),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5133,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z6570,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z7383,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3614⟩⟩,⟨⟨⟨Z160,Z4392,Z160,Z160⟩,⟨(R Z1089 u81 81),Z5330,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1911,Z6842,Z1911,Z1911⟩,⟨Z2816,(R Z7554 u122 122),Z2816,Z2816⟩⟩,⟨⟨Z470,Z4843,Z470,Z470⟩,⟨(R u96 Z1229 96),Z5994,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2153,Z7153,Z2153,Z2153⟩,⟨(R u57 Z3117 57),Z7736,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5001,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),(R Z6338 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2346 u125 125),(R Z7288 u123 123),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3418,(R (R Z7831 u122 122) u125 125),Z3418,Z3418⟩⟩,⟨⟨Z923,Z5176,Z923,Z923⟩,⟨Z1753,Z6634,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z7410 u125 125),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩⟩,⟨⟨⟨Z192,Z4750,Z192,Z192⟩,⟨Z1130,Z5459,Z1130,Z1130⟩,⟨Z1958,(R Z6873 u125 125),Z1958,Z1958⟩,⟨Z2838,Z7590,Z2838,Z2838⟩⟩,⟨⟨(R Z507 u73 73),Z4882,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1327,Z6132,Z1327,Z1327⟩,⟨Z2205,Z7178,Z2205,Z2205⟩,⟨Z3226,(R Z7756 u122 122),Z3226,Z3226⟩⟩,⟨⟨(R u6 Z680 6),Z5061,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u32 Z1573 32),Z6404,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z7322,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3451,(R (R Z7851 u123 123) u125 125),Z3451,Z3451⟩⟩,⟨⟨Z970,Z5223,Z970,Z970⟩,⟨Z1797,(R (R Z6712 u123 123) u125 125),Z1797,Z1797⟩,⟨Z2671,(R Z7451 u123 123),Z2671,Z2671⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u81 81),Z5230,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1808,(R Z6747 u125 125),Z1808,Z1808⟩,⟨Z2676,(R Z7459 u123 123),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z237 65),Z4757,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1144 u70 70),Z5486,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6878 u122 122),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2844,(R Z7609 u122 122),Z2844,Z2844⟩⟩,⟨⟨Z518,Z4907,Z518,Z518⟩,⟨(R u89 Z1339 89),Z6150,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2226,Z7192,Z2226,Z2226⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7762 u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z707,Z5066,Z707,Z707⟩,⟨(R u32 Z1580 32),Z6426,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R Z7330 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1022,Z5262,Z1022,Z1022⟩,⟨Z1828,(R Z6778 u125 125),Z1828,Z1828⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7486 u122 122) u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z300,Z4784,Z300,Z300⟩,⟨Z1177,Z5658,Z1177,Z1177⟩,⟨Z2016,Z7078,Z2016,Z2016⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7645,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z564 u73 73),Z4928,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1426 32),Z6210,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),Z7229,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3323,(R Z7789 u123 123),Z3323,Z3323⟩⟩,⟨⟨Z748,Z5097,Z748,Z748⟩,⟨(R u32 Z1633 32),Z6534,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),(R Z7367 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5290,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1870 u104 104),Z6808,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2783,Z7527,Z2783,Z2783⟩⟩,⟨⟨Z351,Z4812,Z351,Z351⟩,⟨Z1198,Z5895,Z1198,Z1198⟩,⟨(R u48 Z2050 48),(R Z7116 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3078,Z7673,Z3078,Z3078⟩⟩,⟨⟨Z614,Z4960,Z614,Z614⟩,⟨Z1480,Z6294,Z1480,Z1480⟩,⟨Z2326,(R Z7263 u123 123),Z2326,Z2326⟩,⟨Z3375,(R Z7811 u125 125),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5143,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6590 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7390 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4737,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1095,Z5374,Z1095,Z1095⟩,⟨Z1922,Z6852,Z1922,Z1922⟩,⟨Z2823,(R Z7559 u123 123),Z2823,Z2823⟩⟩,⟨⟨(R Z480 u9 9),Z4859,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1241 96),Z6014,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2166,(R Z7161 u123 123),Z2166,Z2166⟩,⟨Z3175,Z7741,Z3175,Z3175⟩⟩,⟨⟨Z664,Z5026,Z664,Z664⟩,⟨(R u32 Z1533 32),Z6362,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),Z7298,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3430,(R Z7839 u125 125),Z3430,Z3430⟩⟩,⟨⟨(R Z932 u81 81),Z5186,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1760,(R Z6662 u122 122),Z1760,Z1760⟩,⟨(R u113 Z2613 113),Z7425,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5242,Z992,Z992⟩,⟨Z1812,Z6752,Z1812,Z1812⟩,⟨Z2680,(R Z7467 u125 125),Z2680,Z2680⟩⟩,⟨⟨(R u6 Z258 6),Z4763,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1148,Z5526,Z1148,Z1148⟩,⟨Z1981,(R (R Z6882 u122 122) u125 125),Z1981,Z1981⟩,⟨Z2867,(R Z7621 u123 123),Z2867,Z2867⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4914,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1369,(R Z6166 u125 125),Z1369,Z1369⟩,⟨(R Z2236 u123 123),(R Z7201 u125 125),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7766 u122 122) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z721 u70 70),Z5070,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1600 96),(R Z6442 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z7339,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,Z5266,Z1027,Z1027⟩,⟨Z1847,Z6785,Z1847,Z1847⟩,⟨Z2764,(R Z7499 u123 123),Z2764,Z2764⟩⟩,⟨⟨Z320,Z4790,Z320,Z320⟩,⟨Z1185,Z5695,Z1185,Z1185⟩,⟨Z2020,Z7089,Z2020,Z2020⟩,⟨Z2958,(R Z7650 u123 123),Z2958,Z2958⟩⟩,⟨⟨Z569,Z4933,Z569,Z569⟩,⟨(R u96 Z1440 96),(R Z6226 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R Z7235 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3327,(R Z7793 u125 125),Z3327,Z3327⟩⟩,⟨⟨Z768,Z5106,Z768,Z768⟩,⟨(R u96 Z1644 96),Z6550,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z7374 u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3540⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5302,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6820,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2787,(R Z7536 u122 122),Z2787,Z2787⟩⟩,⟨⟨(R u6 Z365 6),Z4819,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u32 Z1209 32),Z5962,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z7134 u122 122),Z2110,Z2110⟩,⟨(R Z3103 u123 123),(R Z7679 u122 122),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z621,Z4973,Z621,Z621⟩,⟨(R Z1489 u25 25),Z6314,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2334,(R Z7271 u125 125),Z2334,Z2334⟩,⟨Z3385,(R (R Z7816 u122 122) u125 125),Z3385,Z3385⟩⟩,⟨⟨(R Z904 u17 17),Z5147,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1734 u33 33),Z6606,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2516 113),(R Z7394 u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩⟩,⟨⟨⟨Z184,Z4742,Z184,Z184⟩,⟨(R u6 Z1103 6),Z5380,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨Z1930,Z6857,Z1930,Z1930⟩,⟨Z2830,(R (R Z7565 u122 122) u125 125),Z2830,Z2830⟩⟩,⟨⟨Z500,Z4866,Z500,Z500⟩,⟨(R u96 Z1247 96),Z6102,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2183 u122 122),(R Z7166 u125 125),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3184,(R Z7746 u123 123),Z3184,Z3184⟩⟩,⟨⟨(R Z669 u73 73),Z5044,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1547 96),Z6378,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),(R Z7306 u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,(R Z7843 u122 122),Z3437,Z3437⟩⟩,⟨⟨Z941,Z5198,Z941,Z941⟩,⟨Z1765,(R Z6686 u125 125),Z1765,Z1765⟩,⟨Z2645,(R Z7432 u123 123),Z2645,Z2645⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z5253,Z999,Z999⟩,⟨Z1817,(R Z6761 u122 122),Z1817,Z1817⟩,⟨(R u113 Z2719 113),(R Z7478 u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u6 Z263 6),Z4770,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1161,Z5543,Z1161,Z1161⟩,⟨Z1990,Z7049,Z1990,Z1990⟩,⟨(R Z2887 u104 104),(R Z7626 u125 125),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z546,Z4918,Z546,Z546⟩,⟨(R u89 Z1389 89),Z6182,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2240 u123 123),(R Z7213 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7771,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z736,Z5077,Z736,Z736⟩,⟨(R u96 Z1604 96),Z6462,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z7353,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3501⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3864,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1036,Z5272,Z1036,Z1036⟩,⟨Z1854,(R Z6790 u122 122),Z1854,Z1854⟩,⟨Z2772,Z7504,Z2772,Z2772⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4798,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1189,Z5723,Z1189,Z1189⟩,⟨(R Z2025 u104 104),Z7095,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3006,(R Z7657 u122 122),Z3006,Z3006⟩⟩,⟨⟨Z590,Z4942,Z590,Z590⟩,⟨(R u96 Z1450 96),Z6242,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),Z7250,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3335,Z7803,Z3335,Z3335⟩⟩,⟨⟨Z774,Z5116,Z774,Z774⟩,⟨(R u96 Z1649 96),(R Z6559 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2472 112),Z7378,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3594⟩⟩,⟨⟨⟨Z156,Z4148,Z156,Z156⟩,⟨Z1077,Z5306,Z1077,Z1077⟩,⟨Z1901,Z6839,Z1901,Z1901⟩,⟨Z2807,(R Z7543 u122 122),Z2807,Z2807⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4824,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u32 Z1218 32),Z5978,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R Z7142 u122 122),Z2136,Z2136⟩,⟨Z3109,(R (R Z7685 u122 122) u123 123),Z3109,Z3109⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4996,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u89 Z1504 89),Z6326,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2343,(R Z7282 u125 125),Z2343,Z2343⟩,⟨Z3399,(R Z7825 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨Z1749,(R Z6622 u123 123),Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z7407,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩⟩,⟨⟨⟨Z189,Z4746,Z189,Z189⟩,⟨Z1122,Z5424,Z1122,Z1122⟩,⟨(R u6 Z1943 6),Z6864,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2835,(R Z7575 u122 122),Z2835,Z2835⟩⟩,⟨⟨Z504,Z4877,Z504,Z504⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6118,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2189,(R (R Z7171 u122 122) u125 125),Z2189,Z2189⟩,⟨(R Z3208 u125 125),(R Z7751 u122 122),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z677,Z5058,Z677,Z677⟩,⟨(R u96 Z1557 96),(R Z6398 u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R Z7318 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3446,(R (R Z7848 u123 123) u125 125),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5211,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6706 u122 122) u125 125),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2666,Z7446,Z2666,Z2666⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3824,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1017,Z5258,Z1017,Z1017⟩,⟨Z1821,Z6767,Z1821,Z1821⟩,⟨Z2734,(R Z7482 u125 125),Z2734,Z2734⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z4776,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1165,Z5561,Z1165,Z1165⟩,⟨Z1999,Z7061,Z1999,Z1999⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z7631 u122 122) u125 125),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R Z559 u73 73),Z4922,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u89 Z1400 89),Z6194,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2255 48),Z7223,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3318,Z7783,Z3318,Z3318⟩⟩,⟨⟨Z740,Z5091,Z740,Z740⟩,⟨(R u96 Z1608 96),Z6478,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),(R Z7359 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z5280,Z1040,Z1040⟩,⟨Z1864,Z6802,Z1864,Z1864⟩,⟨Z2779,(R Z7510 u123 123),Z2779,Z2779⟩⟩,⟨⟨Z347,Z4803,Z347,Z347⟩,⟨Z1193,Z5745,Z1193,Z1193⟩,⟨(R u48 Z2032 48),(R Z7105 u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3055,(R Z7664 u122 122),Z3055,Z3055⟩⟩,⟨⟨Z605,Z4952,Z605,Z605⟩,⟨(R u96 Z1457 96),Z6266,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2312,(R Z7254 u122 122),Z2312,Z2312⟩,⟨Z3352,(R Z7807 u125 125),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5138,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z6574,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R Z7385 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3615⟩⟩,⟨⟨⟨Z161,Z4733,Z161,Z161⟩,⟨(R Z1090 u81 81),Z5332,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1912,Z6844,Z1912,Z1912⟩,⟨Z2817,(R Z7555 u123 123),Z2817,Z2817⟩⟩,⟨⟨Z471,Z4853,Z471,Z471⟩,⟨(R u96 Z1232 96),Z5998,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2154,(R Z7155 u122 122),Z2154,Z2154⟩,⟨(R u57 Z3118 57),Z7737,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z652,Z5007,Z652,Z652⟩,⟨(R u32 Z1522 32),(R Z6342 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),(R Z7289 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3420,(R (R Z7832 u123 123) u125 125),Z3420,Z3420⟩⟩,⟨⟨Z924,Z5178,Z924,Z924⟩,⟨Z1754,Z6638,Z1754,Z1754⟩,⟨(R Z2574 u122 122),Z7419,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3651⟩⟩,⟨⟨⟨Z193,Z4751,Z193,Z193⟩,⟨Z1134,Z5464,Z1134,Z1134⟩,⟨Z1967,Z6874,Z1967,Z1967⟩,⟨Z2839,Z7593,Z2839,Z2839⟩⟩,⟨⟨(R Z508 u73 73),Z4889,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1329 u25 25),Z6134,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2209,Z7182,Z2209,Z2209⟩,⟨Z3232,(R Z7757 u123 123),Z3232,Z3232⟩⟩,⟨⟨(R u6 Z689 6),Z5062,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u32 Z1574 32),Z6410,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),Z7325,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3456,(R (R (R Z7852 u122 122) u123 123) u125 125),Z3456,Z3456⟩⟩,⟨⟨Z971,Z5224,Z971,Z971⟩,⟨Z1798,Z6731,Z1798,Z1798⟩,⟨Z2672,(R Z7452 u125 125),Z2672,Z2672⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u81 81),Z5231,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1809,Z6748,Z1809,Z1809⟩,⟨Z2677,(R Z7460 u125 125),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z238 65),Z4758,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1145 u70 70),Z5494,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6879 u123 123),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2864,(R Z7610 u123 123),Z2864,Z2864⟩⟩,⟨⟨Z519,Z4910,Z519,Z519⟩,⟨(R u89 Z1341 89),Z6154,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2228,Z7193,Z2228,Z2228⟩,⟨(R Z3261 u125 125),(R Z7763 u122 122),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z716,Z5067,Z716,Z716⟩,⟨(R u32 Z1581 32),Z6430,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R Z7331 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨Z1834,Z6781,Z1834,Z1834⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7487 u122 122) u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z4785,Z308,Z308⟩,⟨Z1178,Z5666,Z1178,Z1178⟩,⟨Z2017,(R Z7079 u122 122),Z2017,Z2017⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7647,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z565,Z4929,Z565,Z565⟩,⟨(R u32 Z1430 32),Z6214,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),Z7230,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3324,(R Z7790 u125 125),Z3324,Z3324⟩⟩,⟨⟨Z749,Z5100,Z749,Z749⟩,⟨(R u32 Z1636 32),Z6538,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),(R Z7368 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5291,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1871,(R Z6816 u123 123),Z1871,Z1871⟩,⟨Z2784,(R Z7528 u122 122),Z2784,Z2784⟩⟩,⟨⟨Z352,Z4816,Z352,Z352⟩,⟨Z1199,Z5907,Z1199,Z1199⟩,⟨Z2083,(R Z7117 u125 125),Z2083,Z2083⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7675 u122 122),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z616,Z4961,Z616,Z616⟩,⟨Z1482,Z6298,Z1482,Z1482⟩,⟨Z2328,(R Z7264 u125 125),Z2328,Z2328⟩,⟨Z3378,(R Z7813 u123 123),Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5144,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6594 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7391 u125 125),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩,⟨⟨⟨Z179,Z4738,Z179,Z179⟩,⟨(R u6 Z1098 6),Z5377,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1923,(R Z6853 u122 122),Z1923,Z1923⟩,⟨Z2827,(R Z7562 u123 123),Z2827,Z2827⟩⟩,⟨⟨(R Z481 u9 9),Z4860,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1242 96),(R Z6018 u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2167,(R Z7162 u125 125),Z2167,Z2167⟩,⟨Z3176,Z7742,Z3176,Z3176⟩⟩,⟨⟨(R Z665 u73 73),Z5030,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1534 32),Z6366,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),Z7303,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,(R (R Z7840 u122 122) u123 123),Z3433,Z3433⟩⟩,⟨⟨(R Z933 u81 81),Z5193,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1761,(R Z6666 u123 123),Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z7429,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z5247,Z993,Z993⟩,⟨Z1813,Z6754,Z1813,Z1813⟩,⟨(R u113 Z2708 113),Z7469,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u6 Z260 6),Z4767,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1154,Z5531,Z1154,Z1154⟩,⟨Z1984,(R (R Z6883 u123 123) u125 125),Z1984,Z1984⟩,⟨Z2870,(R Z7622 u125 125),Z2870,Z2870⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4915,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1378,Z6170,Z1378,Z1378⟩,⟨Z2237,Z7202,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7767 u122 122) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z723 u70 70),Z5071,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1601 96),(R Z6446 u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R Z7340 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,Z5267,Z1028,Z1028⟩,⟨Z1848,Z6787,Z1848,Z1848⟩,⟨Z2768,(R Z7500 u125 125),Z2768,Z2768⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4792,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1186,Z5697,Z1186,Z1186⟩,⟨Z2021,Z7090,Z2021,Z2021⟩,⟨Z2959,(R Z7651 u125 125),Z2959,Z2959⟩⟩,⟨⟨Z579,Z4936,Z579,Z579⟩,⟨(R u96 Z1444 96),(R Z6230 u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R Z7236 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3328,(R (R Z7794 u122 122) u123 123),Z3328,Z3328⟩⟩,⟨⟨Z771,Z5107,Z771,Z771⟩,⟨(R u96 Z1645 96),Z6554,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R Z7375 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3542⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6826 u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2795,Z7540,Z2795,Z2795⟩⟩,⟨⟨Z378,Z4820,Z378,Z378⟩,⟨(R u32 Z1210 32),Z5966,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7135 u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3104 u122 122),(R Z7681 u125 125),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z622,Z4985,Z622,Z622⟩,⟨(R u89 Z1497 89),Z6318,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2336,Z7273,Z2336,Z2336⟩,⟨Z3388,(R (R Z7817 u123 123) u125 125),Z3388,Z3388⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5148,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6610,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7395 u122 122) u123 123),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3639⟩⟩,⟨⟨⟨Z186,Z4743,Z186,Z186⟩,⟨(R u6 Z1105 6),Z5381,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u6 Z1931 6),(R Z6860 u122 122),(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2832,(R (R Z7566 u123 123) u125 125),Z2832,Z2832⟩⟩,⟨⟨Z501,Z4867,Z501,Z501⟩,⟨(R u89 Z1281 89),Z6106,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2184,(R Z7168 u123 123),Z2184,Z2184⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7747 u125 125),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R Z670 u73 73),Z5045,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1548 96),Z6386,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),Z7310,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,(R Z7845 u125 125),Z3439,Z3439⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5202,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6694 u123 123),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2646,(R Z7433 u125 125),Z2646,Z2646⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,Z5254,Z1005,Z1005⟩,⟨Z1818,(R Z6762 u123 123),Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z7479,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u6 Z264 6),Z4773,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨Z1162,Z5548,Z1162,Z1162⟩,⟨Z1993,(R Z7050 u122 122),Z1993,Z1993⟩,⟨(R Z2890 u104 104),(R Z7628 u123 123),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z548,Z4919,Z548,Z548⟩,⟨Z1394,Z6184,Z1394,Z1394⟩,⟨(R Z2241 u123 123),(R Z7214 u125 125),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7773 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z737,Z5078,Z737,Z737⟩,⟨(R u96 Z1605 96),Z6466,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z7355,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,Z5274,Z1037,Z1037⟩,⟨Z1858,(R Z6791 u123 123),Z1858,Z1858⟩,⟨Z2774,Z7505,Z2774,Z2774⟩⟩,⟨⟨Z329,Z4799,Z329,Z329⟩,⟨Z1190,Z5727,Z1190,Z1190⟩,⟨(R Z2026 u104 104),Z7097,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3011 57),(R Z7658 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z591,Z4946,Z591,Z591⟩,⟨(R u96 Z1451 96),Z6246,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,Z7251,Z2295,Z2295⟩,⟨Z3337,Z7804,Z3337,Z3337⟩⟩,⟨⟨Z775,Z5127,Z775,Z775⟩,⟨(R u96 Z1650 96),(R Z6562 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2473 112),(R Z7380 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z4172,Z158,Z158⟩,⟨Z1082,Z5318,Z1082,Z1082⟩,⟨Z1905,Z6840,Z1905,Z1905⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7544 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4825,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u32 Z1219 32),Z5982,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R Z7144 u125 125),Z2144,Z2144⟩,⟨(R u57 Z3112 57),(R (R Z7686 u122 122) u125 125),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4998,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u89 Z1509 89),Z6330,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R Z2344 u125 125),(R Z7284 u122 122),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,(R Z7826 u125 125),Z3412,Z3412⟩⟩,⟨⟨Z921,Z5167,Z921,Z921⟩,⟨Z1750,(R Z6626 u125 125),Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R Z7408 u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3645⟩⟩,⟨⟨⟨Z190,Z4747,Z190,Z190⟩,⟨Z1125,Z5425,Z1125,Z1125⟩,⟨Z1955,(R Z6871 u122 122),Z1955,Z1955⟩,⟨Z2836,(R Z7576 u123 123),Z2836,Z2836⟩⟩,⟨⟨Z505,Z4878,Z505,Z505⟩,⟨Z1307,Z6122,Z1307,Z1307⟩,⟨Z2203,(R (R Z7172 u123 123) u125 125),Z2203,Z2203⟩,⟨Z3222,(R Z7752 u123 123),Z3222,Z3222⟩⟩,⟨⟨Z678,Z5059,Z678,Z678⟩,⟨(R u96 Z1558 96),(R Z6400 u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R Z7319 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3447,(R (R Z7849 u122 122) u123 123),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5213,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6708 u122 122) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2667,Z7449,Z2667,Z2667⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3825,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1018,Z5259,Z1018,Z1018⟩,⟨Z1822,Z6769,Z1822,Z1822⟩,⟨Z2748,(R Z7483 u122 122),Z2748,Z2748⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z4778,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨Z1167,Z5563,Z1167,Z1167⟩,⟨Z2002,Z7064,Z2002,Z2002⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R Z7632 u123 123) u125 125),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R Z560 u73 73),Z4923,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1403,Z6198,Z1403,Z1403⟩,⟨(R u48 Z2260 48),(R Z7225 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3319,(R Z7784 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z741,Z5092,Z741,Z741⟩,⟨(R u32 Z1627 32),(R Z6482 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),(R Z7360 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,Z5286,Z1041,Z1041⟩,⟨(R Z1865 u104 104),(R Z6803 u122 122),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2780,(R Z7511 u125 125),Z2780,Z2780⟩⟩,⟨⟨Z348,Z4804,Z348,Z348⟩,⟨Z1195,Z5746,Z1195,Z1195⟩,⟨(R u48 Z2039 48),(R Z7106 u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3056,(R Z7665 u123 123),Z3056,Z3056⟩⟩,⟨⟨Z606,Z4956,Z606,Z606⟩,⟨(R u96 Z1458 96),(R Z6282 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2313,(R Z7255 u123 123),Z2313,Z2313⟩,⟨Z3357,Z7808,Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5139,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6578,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R Z7386 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3616⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4734,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1091 u81 81),Z5337,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1918,(R Z6845 u122 122),Z1918,Z1918⟩,⟨Z2820,(R Z7556 u125 125),Z2820,Z2820⟩⟩,⟨⟨Z472,Z4854,Z472,Z472⟩,⟨(R u96 Z1235 96),Z6002,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2156,Z7158,Z2156,Z2156⟩,⟨Z3121,(R Z7738 u122 122),Z3121,Z3121⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R u32 Z1523 32),(R Z6346 u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),(R (R Z7290 u122 122) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3424,(R Z7834 u122 122),Z3424,Z3424⟩⟩,⟨⟨Z926,Z5183,Z926,Z926⟩,⟨Z1757,(R Z6646 u123 123),Z1757,Z1757⟩,⟨(R u113 Z2602 113),(R Z7421 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4752,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1139,Z5473,Z1139,Z1139⟩,⟨(R Z1971 u104 104),(R Z6875 u122 122),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2840,(R Z7594 u122 122),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u73 73),Z4904,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1335 89),Z6138,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2217,Z7184,Z2217,Z2217⟩,⟨Z3234,(R Z7758 u125 125),Z3234,Z3234⟩⟩,⟨⟨Z694,Z5063,Z694,Z694⟩,⟨(R u32 Z1575 32),Z6414,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z7327,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3460⟩,⟨⟨Z979,Z5225,Z979,Z979⟩,⟨Z1799,Z6734,Z1799,Z1799⟩,⟨Z2673,Z7455,Z2673,Z2673⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u81 81),Z5234,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1810,Z6750,Z1810,Z1810⟩,⟨Z2678,(R Z7465 u122 122),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z4760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u70 70),Z5522,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1977,(R Z6880 u125 125),Z1977,Z1977⟩,⟨Z2865,(R Z7611 u125 125),Z2865,Z2865⟩⟩,⟨⟨Z522,Z4911,Z522,Z522⟩,⟨(R Z1359 u122 122),(R Z6158 u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2230,Z7198,Z2230,Z2230⟩,⟨(R Z3262 u123 123),(R Z7764 u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z718 u70 70),Z5068,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u32 Z1582 32),Z6434,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),Z7333,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z5264,Z1024,Z1024⟩,⟨Z1844,Z6783,Z1844,Z1844⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7488 u123 123) u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4788,Z309,Z309⟩,⟨Z1180,Z5693,Z1180,Z1180⟩,⟨Z2018,(R Z7080 u123 123),Z2018,Z2018⟩,⟨(R u57 Z2950 57),Z7648,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z567,Z4931,Z567,Z567⟩,⟨(R u32 Z1431 32),Z6218,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),Z7232,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3325,(R Z7791 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z761,Z5101,Z761,Z761⟩,⟨(R u32 Z1642 32),Z6542,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z7369 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5298,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6817 u125 125),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2785,(R Z7529 u123 123),Z2785,Z2785⟩⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨Z1200,Z5919,Z1200,Z1200⟩,⟨Z2084,Z7130,Z2084,Z2084⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7676 u123 123),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z617,Z4965,Z617,Z617⟩,⟨Z1486,Z6302,Z1486,Z1486⟩,⟨Z2330,(R Z7269 u122 122),Z2330,Z2330⟩,⟨Z3380,(R Z7814 u125 125),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5145,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6598 u125 125),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7392 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩⟩,⟨⟨⟨Z180,Z4739,Z180,Z180⟩,⟨(R u6 Z1101 6),Z5378,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1924,(R Z6854 u123 123),Z1924,Z1924⟩,⟨Z2828,(R Z7563 u125 125),Z2828,Z2828⟩⟩,⟨⟨(R Z483 u9 9),Z4862,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1244 96),(R Z6022 u123 123),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2169,(R Z7164 u122 122),Z2169,Z2169⟩,⟨Z3181,Z7744,Z3181,Z3181⟩⟩,⟨⟨(R Z666 u73 73),Z5042,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1535 32),Z6370,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),(R Z7304 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R (R Z7841 u122 122) u125 125),Z3434,Z3434⟩⟩,⟨⟨(R Z934 u81 81),Z5196,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1762,(R Z6670 u125 125),Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z7430,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3813,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z995,Z5248,Z995,Z995⟩,⟨Z1814,Z6758,Z1814,Z1814⟩,⟨(R u113 Z2713 113),(R Z7476 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u6 Z261 6),Z4768,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1159,Z5536,Z1159,Z1159⟩,⟨Z1988,Z7043,Z1988,Z1988⟩,⟨Z2873,(R Z7624 u122 122),Z2873,Z2873⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4916,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1380,Z6174,Z1380,Z1380⟩,⟨(R Z2238 u123 123),Z7205,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7768 u123 123) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z5072,Z724,Z724⟩,⟨(R u96 Z1602 96),Z6454,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R Z7341 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,Z5269,Z1031,Z1031⟩,⟨Z1852,Z6788,Z1852,Z1852⟩,⟨Z2769,Z7502,Z2769,Z2769⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4794,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1187,Z5720,Z1187,Z1187⟩,⟨Z2022,(R Z7093 u123 123),Z2022,Z2022⟩,⟨(R u57 Z3000 57),Z7654,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z580,Z4937,Z580,Z580⟩,⟨(R u96 Z1445 96),Z6234,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R Z7237 u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3331,(R (R Z7795 u122 122) u125 125),Z3331,Z3331⟩⟩,⟨⟨Z772,Z5109,Z772,Z772⟩,⟨(R u96 Z1646 96),(R Z6557 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2468 48),(R Z7376 u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3564⟩⟩,⟨⟨⟨Z154,Z3885,Z154,Z154⟩,⟨Z1071,Z5304,Z1071,Z1071⟩,⟨Z1899,(R Z6827 u123 123),Z1899,Z1899⟩,⟨Z2796,Z7541,Z2796,Z2796⟩⟩,⟨⟨Z385,Z4821,Z385,Z385⟩,⟨(R u32 Z1212 32),Z5970,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7136 u125 125),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u57 Z3106 57),(R Z7683 u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z628,Z4992,Z628,Z628⟩,⟨(R u89 Z1498 89),Z6322,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2339,(R Z7280 u122 122),Z2339,Z2339⟩,⟨Z3395,(R Z7820 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5152,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6614,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2549 113),(R (R Z7396 u122 122) u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩⟩,⟨⟨⟨Z187,Z4744,Z187,Z187⟩,⟨(R u6 Z1107 6),Z5409,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u6 Z1933 6),(R Z6861 u123 123),(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨Z2833,Z7569,Z2833,Z2833⟩⟩,⟨⟨Z502,Z4868,Z502,Z502⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6110,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2185 u122 122),(R Z7169 u125 125),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7748,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z671,Z5046,Z671,Z671⟩,⟨(R u96 Z1549 96),(R Z6390 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),Z7314,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3441,(R (R Z7846 u122 122) u123 123),Z3441,Z3441⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5203,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6698 u125 125),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7444,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1015,Z5255,Z1015,Z1015⟩,⟨Z1819,(R Z6763 u125 125),Z1819,Z1819⟩,⟨(R u113 Z2726 113),(R Z7480 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u6 Z265 6),Z4774,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨Z1163,Z5551,Z1163,Z1163⟩,⟨Z1994,(R Z7051 u123 123),Z1994,Z1994⟩,⟨(R Z2891 u104 104),(R Z7629 u125 125),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z557,Z4920,Z557,Z557⟩,⟨(R u89 Z1397 89),Z6186,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2249 48),Z7217,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7774 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z5083,Z738,Z738⟩,⟨(R u96 Z1606 96),Z6470,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z7356,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5277,Z1038,Z1038⟩,⟨Z1859,(R Z6792 u125 125),Z1859,Z1859⟩,⟨Z2775,Z7508,Z2775,Z2775⟩⟩,⟨⟨Z330,Z4801,Z330,Z330⟩,⟨Z1191,Z5743,Z1191,Z1191⟩,⟨(R Z2027 u104 104),Z7102,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z3012 57),(R Z7659 u125 125),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z593,Z4947,Z593,Z593⟩,⟨(R u96 Z1452 96),Z6258,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2310,Z7252,Z2310,Z2310⟩,⟨Z3339,(R Z7805 u122 122),Z3339,Z3339⟩⟩,⟨⟨Z777,Z5132,Z777,Z777⟩,⟨(R u96 Z1652 96),(R Z6566 u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R Z7382 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩⟩,⟨⟨⟨Z159,Z4212,Z159,Z159⟩,⟨Z1083,Z5322,Z1083,Z1083⟩,⟨Z1906,Z6841,Z1906,Z1906⟩,⟨(R (R Z2813 u51 51) u53 53),Z7547,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z459,Z4839,Z459,Z459⟩,⟨(R u32 Z1221 32),Z5990,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2145,Z7146,Z2145,Z2145⟩,⟨Z3115,(R (R Z7687 u123 123) u125 125),Z3115,Z3115⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4999,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1516 u125 125),Z6334,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R Z2345 u125 125),(R Z7285 u123 123),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3417,(R (R Z7830 u122 122) u123 123),Z3417,Z3417⟩⟩,⟨⟨Z922,Z5173,Z922,Z922⟩,⟨Z1751,Z6630,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R Z7409 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3647⟩⟩,⟨⟨⟨Z191,Z4749,Z191,Z191⟩,⟨Z1128,Z5455,Z1128,Z1128⟩,⟨Z1956,(R Z6872 u123 123),Z1956,Z1956⟩,⟨Z2837,(R Z7577 u125 125),Z2837,Z2837⟩⟩,⟨⟨(R Z506 u73 73),Z4880,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1321,Z6130,Z1321,Z1321⟩,⟨Z2204,Z7175,Z2204,Z2204⟩,⟨Z3225,(R Z7753 u125 125),Z3225,Z3225⟩⟩,⟨⟨(R u6 Z679 6),Z5060,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1560 96),Z6402,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),Z7320,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3449,(R (R Z7850 u122 122) u125 125),Z3449,Z3449⟩⟩,⟨⟨Z967,Z5217,Z967,Z967⟩,⟨Z1796,(R (R Z6710 u123 123) u125 125),Z1796,Z1796⟩,⟨Z2670,(R Z7450 u122 122),Z2670,Z2670⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3827,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1019,Z5260,Z1019,Z1019⟩,⟨Z1825,Z6772,Z1825,Z1825⟩,⟨Z2749,(R Z7484 u123 123),Z2749,Z2749⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z4779,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1173,Z5565,Z1173,Z1173⟩,⟨Z2014,(R Z7066 u123 123),Z2014,Z2014⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7643,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z561 u73 73),Z4926,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1411 u123 123),Z6202,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2261 48),(R Z7226 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3320,(R Z7786 u125 125),Z3320,Z3320⟩⟩,⟨⟨Z742,Z5093,Z742,Z742⟩,⟨(R u32 Z1628 32),(R Z6486 u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R Z7361 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,Z5287,Z1042,Z1042⟩,⟨(R Z1866 u104 104),(R Z6804 u123 123),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2781,Z7522,Z2781,Z2781⟩⟩,⟨⟨Z349,Z4805,Z349,Z349⟩,⟨Z1196,Z5875,Z1196,Z1196⟩,⟨(R u48 Z2045 48),Z7108,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3067,(R Z7666 u125 125),Z3067,Z3067⟩⟩,⟨⟨Z612,Z4957,Z612,Z612⟩,⟨Z1466,(R Z6286 u123 123),Z1466,Z1466⟩,⟨Z2314,(R Z7256 u125 125),Z2314,Z2314⟩,⟨Z3359,(R Z7809 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5140,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6582,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),(R Z7387 u125 125),(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,Z3617⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4735,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1093 u81 81),Z5339,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1919,(R Z6846 u123 123),Z1919,Z1919⟩,⟨Z2821,Z7557,Z2821,Z2821⟩⟩,⟨⟨Z475,Z4856,Z475,Z475⟩,⟨(R u96 Z1236 96),Z6006,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2159,Z7159,Z2159,Z2159⟩,⟨(R u57 Z3124 57),(R Z7739 u123 123),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z658,Z5020,Z658,Z658⟩,⟨(R u32 Z1530 32),Z6350,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),(R (R Z7291 u122 122) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3425,(R Z7835 u123 123),Z3425,Z3425⟩⟩,⟨⟨(R Z930 u81 81),Z5184,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1758,(R Z6650 u125 125),Z1758,Z1758⟩,⟨(R u113 Z2604 113),(R Z7422 u125 125),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4754,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u70 70),Z5479,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6876 u123 123),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2841,(R Z7595 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u73 73),Z4905,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1336 89),Z6142,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2219,(R Z7186 u123 123),Z2219,Z2219⟩,⟨Z3235,(R Z7760 u122 122),Z3235,Z3235⟩⟩,⟨⟨Z703,Z5064,Z703,Z703⟩,⟨(R u32 Z1576 32),Z6418,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z7328,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3462⟩,⟨⟨(R Z983 u81 81),Z5227,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,Z6744,Z1800,Z1800⟩,⟨Z2674,Z7457,Z2674,Z2674⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34500 ok34500)
