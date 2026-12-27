import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 108857557303310) (lf 57349)) (node (lf 2886000675) (lf 783713205909569566) (lf 936852087995072554) (lf 2886000675)) (node (lf 105016045559979) (lf 7822194192156302082076) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010329689) (lf 114361223168042) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 1400971) (lf 3227907) (lf 1062946279015186452) (lf 1400971)) (node (lf 11342766245) (lf 1135017066589290568) (lf 8781541995173441486908) (lf 11342766245)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 16175128745) (lf 122053777408088) (lf 16175128745) (lf 16175128745))) (node (node (lf 48930482233365) (lf 3359031) (lf 9445525683944693301274) (lf 48930482233365)) (node (lf 61026049810447) (lf 810740301567524904) (lf 61026049810447) (lf 61026049810447)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 70926084202545) (lf 6936714436824497684488) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 52229017165851) (lf 3219847) (lf 8781541979780278698016) (lf 52229017165851)) (node (lf 33538661720085) (lf 1144052853481914492) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 130853897093134) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 846758097832804366) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335443) (lf 70927023841393) (lf 140746079010830) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 900812293779554344) (lf 999892582073565226) (lf 88253503491431971867082756)) (node (lf 35738222026805) (lf 9297942725255005323292) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474209) (lf 120958292983856) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1543675923) (lf 3260685) (lf 999913476418420756) (lf 1543675923)) (node (lf 32438747504683) (lf 1135033559263707238) (lf 1153042463503417404) (lf 32438747504683)) (node (lf 35738221944865) (lf 9297942731852075089960) (lf 35738221944865) (lf 35738221944865)) (node (lf 1080990369708572840) (lf 130857722863726) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 6789122479188201341064) (lf 3440961) (lf 1153035864151949338) (lf 6789122479188201341064)) (node (lf 35737416622125) (lf 1135001673762045996) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925339) (lf 8855446079352376918102) (lf 1925339) (lf 1925339)) (node (lf 16175177905) (lf 8781415865796572561416) (lf 16175177905) (lf 16175177905))) (node (node (lf 855771900802187414) (lf 94567664803884) (lf 6494019616045590200356) (lf 855771900802187414)) (node (lf 466967) (lf 8486213926217247342616) (lf 466967) (lf 466967)) (node (lf 48933972287513) (lf 1112477079225761818) (lf 48933972287513) (lf 48933972287513)) (node (lf 13872528070710259515448) (lf 120956614033422) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1006706695) (lf 70926621089857) (lf 990876590349172756) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 1144008872681259052) (lf 9445579739234849751088) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 9150449837458353291292) (lf 106115557187757) (lf 106115557187757)) (node (lf 195719848542244) (lf 135802303217724) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 83418980840616371454885892) (lf 3473689) (lf 6051252716781923729434) (lf 83418980840616371454885892)) (node (lf 1417261) (lf 1080947483117223960) (lf 1071977670881689670) (lf 1417261)) (node (lf 106115557171361) (lf 7379508371979579588652) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104127639781) (lf 129751498997768) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8043618172539944263818) (lf 3211615) (lf 6936714450018637217824) (lf 8043618172539944263818)) (node (lf 97318524526737) (lf 864793392700719162) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178546321) (lf 806234502379896840) (lf 132505178546321) (lf 132505178546321)) (node (lf 679987) (lf 8781496930589865377800) (lf 679987) (lf 679987))) (node (node (lf 10625612834976808796184) (lf 711652313336627224) (lf 990895283120865316) (lf 10625612834976808796184)) (node (lf 2023591) (lf 8855301930079440338968) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 1112511164086730778) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816699) (lf 90165859352590) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 84122371432583) (lf 141304224686305) (lf 738671708655091732) (lf 84122371432583)) (node (lf 11745419399) (lf 1135009370007896122) (lf 1153018270220746800) (lf 11745419399)) (node (lf 139100905971869) (lf 8486529180390187106332) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676901) (lf 16577593432) (lf 15906676901) (lf 15906676901))) (node (node (lf 5838675991) (lf 3375401) (lf 1062939682347974682) (lf 5838675991)) (node (lf 130304812884139) (lf 1116978479159509020) (lf 122060555403352) (lf 130304812884139)) (node (lf 15302557896) (lf 8486511174787770613804) (lf 15302557896) (lf 15302557896)) (node (lf 1648386740367253606) (lf 5903651732698609958920) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 103914654638235) (lf 3285391) (lf 936845490254118944) (lf 103914654638235)) (node (lf 132503030800529) (lf 1135023663994601556) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832804051) (lf 98417296834574) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 999873890375893000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123705863938201) (lf 783712106397941788) (lf 1071946878650351652) (lf 123705863938201)) (node (lf 12953526441) (lf 8855148809891132719132) (lf 12953526441) (lf 12953526441)) (node (lf 1576329145255452702) (lf 135805525032992) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 139104664527069) (lf 114361020841998) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286727) (lf 141304358756543) (lf 1071965570347876366) (lf 286727)) (node (lf 15235063971) (lf 900806796221415454) (lf 1062952877561446442) (lf 15235063971)) (node (lf 138001394393259) (lf 8855211860285916020764) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585320401457315872) (lf 1112511165160472618) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 148437156880390) (lf 3514795) (lf 990895282047123476) (lf 148437156880390)) (node (lf 101716705222821) (lf 1135023663659057236) (lf 999913479102775356) (lf 101716705222821)) (node (lf 12953575583) (lf 8486466131094915432478) (lf 12953575583) (lf 12953575583)) (node (lf 16712081637) (lf 130849266401331) (lf 16712081637) (lf 16712081637))) (node (node (lf 84628054144109948558278664) (lf 3506487) (lf 990895282449776666) (lf 84628054144109948558278664)) (node (lf 131403519221931) (lf 1080956279210246184) (lf 131403519221931) (lf 131403519221931)) (node (lf 1646791) (lf 9371909865326282195008) (lf 1646791) (lf 1646791)) (node (lf 1657395039200722992) (lf 990882087102087176) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 52229017165839) (lf 3441021) (lf 129756332032032) (lf 52229017165839)) (node (lf 103916265447573) (lf 7084252369413516525592) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 806234503185203220) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443416757) (lf 120956211331086) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409359877) (lf 70927023808609) (lf 140752253353998) (lf 1409359877)) (node (lf 88255274414894044227608580) (lf 1134999474403246120) (lf 999920074964582442) (lf 88255274414894044227608580)) (node (lf 33539064438813) (lf 8264952078723155656732) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564843680) (lf 1112511165563125808) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 10134659219) (lf 3244303) (lf 120956211888148) (lf 10134659219)) (node (lf 1342104577880981547) (lf 1135043454868357240) (lf 1071986466303623228) (lf 1342104577880981547)) (node (lf 70922862469153) (lf 7822257249148155150376) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040960235) (lf 1153057310265835630) (lf 16040960235) (lf 16040960235))) (node (node (lf 828750302635278472) (lf 3162439) (lf 1071941381092212762) (lf 828750302635278472)) (node (lf 62126769446959) (lf 864786795630952494) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448519) (lf 9372026971011221946454) (lf 14027448519) (lf 14027448519)) (node (lf 17248952529) (lf 792708307113869320) (lf 17248952529) (lf 17248952529))) (node (node (lf 999903581552459926) (lf 105562781081664) (lf 8191120070829955956772) (lf 999903581552459926)) (node (lf 1515699) (lf 9371657641756916432920) (lf 1515699) (lf 1515699)) (node (lf 66526426767385) (lf 1112485875318915098) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018041) (lf 1153006175592333326) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 4764852231) (lf 141304359002353) (lf 6051252713483388846100) (lf 4764852231)) (node (lf 1368103) (lf 900815592314437678) (lf 1062958375522320432) (lf 1368103)) (node (lf 103916399665309) (lf 8412670146501176623132) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789605) (lf 129754990010428) (lf 15369789605) (lf 15369789605))) (node (node (lf 99516339658901) (lf 3195163) (lf 936836693758312474) (lf 99516339658901)) (node (lf 33538124898341) (lf 756690508969213980) (lf 122059750096984) (lf 33538124898341)) (node (lf 106115288670369) (lf 8264979109117012951084) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057823917) (lf 5903624711100845686792) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 18143888236565) (lf 3375457) (lf 990882088712699936) (lf 18143888236565)) (node (lf 132503030849705) (lf 1116994971833925690) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080978823360086160) (lf 891787500996575240) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007267) (lf 990900778800037896) (lf 2007267) (lf 2007267))) (node (node (lf 88521357631641) (lf 837753102903230488) (lf 990900780679086116) (lf 88521357631641)) (node (lf 4362543157) (lf 9150485864056349065240) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 1112482577186635808) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 1071946878649925646) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110511187370117) (lf 141303956250817) (lf 6494019607249497178132) (lf 110511187370117)) (node (lf 1384489) (lf 1008911878976176192) (lf 1153042462698111024) (lf 1384489)) (node (lf 9298023808194401632412) (lf 9371972895929856196636) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 108203214782563297027211302) (lf 16577691856) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10671562903) (lf 3522857) (lf 765696604954247194) (lf 10671562903)) (node (lf 130304812884133) (lf 774706006990356510) (lf 129757271015512) (lf 130304812884133)) (node (lf 15302557828) (lf 9150666019036560490540) (lf 15302557828) (lf 15302557828)) (node (lf 140203907735759) (lf 990876589543866376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 121508719730843) (lf 3457393) (lf 1062946279820492832) (lf 121508719730843)) (node (lf 8855301943827497287824) (lf 1026943870007279712) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832803989) (lf 108863664209934) (lf 14832803989) (lf 14832803989)) (node (lf 8121131093) (lf 999920072682881032) (lf 8121131093) (lf 8121131093))) (node (node (lf 106113677861009) (lf 900805696709787676) (lf 1071977668599988260) (lf 106113677861009)) (node (lf 16711622825) (lf 6346436651858344083484) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 114361223118884) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131228) (lf 129754183630862) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138821) (lf 140203773386943) (lf 122059750096910) (lf 1138821)) (node (lf 1351717) (lf 1080950781316562974) (lf 1062958375119667242) (lf 1351717)) (node (lf 138001528610971) (lf 6862972507520915324956) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025212113) (lf 1112492473865175088) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 114910844559497) (lf 3211529) (lf 9445579723841686962196) (lf 114910844559497)) (node (lf 12416524453) (lf 1135024763170685014) (lf 120958896242748) (lf 12416524453)) (node (lf 17114325179) (lf 8855446048566051340318) (lf 17114325179) (lf 17114325179)) (node (lf 16711983273) (lf 122060556099678) (lf 16711983273) (lf 16711983273))) (node (node (lf 84628054252200188107194376) (lf 3440955) (lf 891797394520850458) (lf 84628054252200188107194376)) (node (lf 855780697969082534) (lf 810742500590780460) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 13490512009) (lf 9298239982621621616704) (lf 13490512009) (lf 13490512009)) (node (lf 132507192107185) (lf 9445471630853560107016) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 52228882915343) (lf 3408255) (lf 129753110216736) (lf 52228882915343)) (node (lf 134702859460757) (lf 8855139800492854706200) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348761) (lf 135803645886484) (lf 53332287348761) (lf 53332287348761)) (node (lf 974935) (lf 1153002877057400846) (lf 974935) (lf 974935)))) (node (node (node (lf 2483200005) (lf 70927023611969) (lf 130857722298382) (lf 2483200005)) (node (lf 99517413531813) (lf 900814492802809900) (lf 1071986465095663658) (lf 99517413531813)) (node (lf 68723839311917) (lf 8855274910680699322396) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772459235) (lf 1153018270220443696) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161240211) (lf 3178773) (lf 1153002877057957908) (lf 14161240211)) (node (lf 129204227498147) (lf 711652313672171544) (lf 129756332343366) (lf 129204227498147)) (node (lf 96718788228421268288176160) (lf 8265105207707556298792) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943843) (lf 738665108095483912) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437539397651) (lf 3375433) (lf 1071977667928899610) (lf 32437539397651)) (node (lf 62126769446953) (lf 1035923581471342638) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040714439) (lf 9372081028500401651824) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464107209818288) (lf 8781442887394336833544) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 53328528793629) (lf 123154967126112) (lf 792723700276658212) (lf 53328528793629)) (node (lf 2023609) (lf 7379472332187444281368) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 135803645935642) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 114359946969102) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355901063) (lf 141304358969569) (lf 720657310145576980) (lf 13355901063)) (node (lf 3154436131) (lf 1116988374428614702) (lf 999913478297468976) (lf 3154436131)) (node (lf 106115557138605) (lf 8855401011470265925660) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443613413) (lf 114362498310214) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136316053) (lf 3326235) (lf 1062937483324686362) (lf 117110136316053)) (node (lf 3288703013) (lf 837755302262030364) (lf 122060556337246) (lf 3288703013)) (node (lf 7121298999747529801888) (lf 7822284272944942678060) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1135039063399415980) (lf 7305577260705321746440) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 33537051025429) (lf 3539297) (lf 6494019613846566944800) (lf 33537051025429)) (node (lf 106114751766697) (lf 1008911879311720512) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 135798813556744) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 9445624753240890982408) (lf 2023651) (lf 2023651))) (node (node (lf 88521357598865) (lf 1008889888743620632) (lf 120960239042596) (lf 88521357598865)) (node (lf 8120705081) (lf 8855446045267516456984) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 114361223086112) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224768237) (lf 114360618139662) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 110512261243017) (lf 9482770506747171700928) (lf 8191120062033862934548) (lf 110512261243017)) (node (lf 26940786647049) (lf 1116998270033264704) (lf 1071986465498316848) (lf 26940786647049)) (node (lf 4362592315) (lf 9298275991627431346204) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 130855843815534) (lf 15503777959) (lf 15503777959))) (node (node (lf 14429642899) (lf 3309867) (lf 6936768489915630878746) (lf 14429642899)) (node (lf 1062952877763674276) (lf 963857191340261406) (lf 1153052355081388120) (lf 1062952877763674276)) (node (lf 1468229558448218118) (lf 8855301942174068244526) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 140203773255855) (lf 6493974564656153624584) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121508719730837) (lf 3252619) (lf 846764696781946912) (lf 121508719730837)) (node (lf 483379) (lf 1135030261064368224) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 5905997838) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 8781650052977196253192) (lf 8389566517) (lf 8389566517))) (node (node (lf 7084274890716363292816) (lf 1026906486276390940) (lf 1071986464693010468) (lf 7084274890716363292816)) (node (lf 34638710399003) (lf 8855193845887406506012) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579551) (lf 135800692604964) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 114361826246670) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 9445881518900173848766) (lf 14764670990) (lf 1204359)) (node (lf 29140078370853) (lf 774711504212951080) (lf 999913477894815786) (lf 29140078370853)) (node (lf 9224227824150620029082) (lf 8412499009715336232988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025113761) (lf 96762929242160) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 114361021636744) (lf 3326217) (lf 8781541973183208931348) (lf 114361021636744)) (node (lf 11879653513) (lf 1135030260728823904) (lf 1153024867290513468) (lf 11879653513)) (node (lf 1581121) (lf 8264916056523206393896) (lf 1581121) (lf 1581121)) (node (lf 16174882985) (lf 130856649121902) (lf 16174882985) (lf 16174882985))) (node (node (lf 88520954912905) (lf 3309885) (lf 120960238960666) (lf 88520954912905)) (node (lf 1071961176731410598) (lf 963864887921655852) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027399305) (lf 9372081002112122585152) (lf 14027399305) (lf 14027399305)) (node (lf 141303419363537) (lf 765686709349597192) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 122606352326811) (lf 83572548526104) (lf 1071977668331552800) (lf 122606352326811)) (node (lf 9002857885867424759956) (lf 7379409281792660979736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 999897533499818004) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023639) (lf 846761396367736846) (lf 2023639) (lf 2023639)))) (node (node (node (lf 11074183301) (lf 70926889525345) (lf 6272586620770541846548) (lf 11074183301)) (node (lf 125906229502117) (lf 1035922481624170540) (lf 846773492874969136) (lf 125906229502117)) (node (lf 95507501207548606221221916) (lf 7379562406379015110684) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772442787) (lf 114361827221564) (lf 15772442787) (lf 15772442787))) (node (node (lf 46732801155093) (lf 3293461) (lf 1062971567783002132) (lf 46732801155093)) (node (lf 8633859947400709554314) (lf 837753103238774808) (lf 129755660353606) (lf 8633859947400709554314)) (node (lf 141300197744829) (lf 8855220876281263800364) (lf 141300197744829) (lf 141300197744829)) (node (lf 16846250155) (lf 114358336208904) (lf 16846250155) (lf 16846250155))) (node (node (lf 1270046982634954770) (lf 3424599) (lf 1071986464021921818) (lf 1270046982634954770)) (node (lf 11216124835161333678124) (lf 1144009972528431150) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709085573265) (lf 806225706286743560) (lf 123709085573265) (lf 123709085573265)) (node (lf 958515) (lf 846751502642413576) (lf 958515) (lf 958515))) (node (node (lf 35736342732825) (lf 136349106659448) (lf 9445525689442251440164) (lf 35736342732825)) (node (lf 1564839) (lf 9371720692151699734552) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 135800021516314) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 129753109757966) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 40134926082057) (lf 141304358772929) (lf 8781370836397368541204) (lf 40134926082057)) (node (lf 11342766215) (lf 864793392365174842) (lf 120958090936368) (lf 11342766215)) (node (lf 139101174472877) (lf 8855446047466539712540) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547813) (lf 1112519963132674118) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230218758660702340) (lf 3244321) (lf 7305649328194964455450) (lf 7822230218758660702340)) (node (lf 103915728511147) (lf 1008892088102420508) (lf 129757271949406) (lf 103915728511147)) (node (lf 9445602264933327044768) (lf 9150449846254446313516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574823) (lf 8191020976244990836744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 4093911069) (lf 3539301) (lf 990885387247632416) (lf 4093911069)) (node (lf 132504104607917) (lf 1144019868133081152) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 135805524836360) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 129756331835400) (lf 2056371) (lf 2056371))) (node (node (lf 123705863954577) (lf 1143997877564981272) (lf 1153035864823037988) (lf 123705863954577)) (node (lf 12953526453) (lf 7084261378811794538524) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 120958292852768) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067049149) (lf 1071950177184858126) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7379454317793297612932) (lf 9482761497348356702400) (lf 936845489448812564) (lf 7379454317793297612932)) (node (lf 10920724719606218145800) (lf 1026930675532202056) (lf 891816086218522684) (lf 10920724719606218145800)) (node (lf 4228341807) (lf 8264898036627138740254) (lf 4228341807) (lf 4228341807)) (node (lf 16711999717) (lf 14765416536) (lf 16711999717) (lf 16711999717))) (node (node (lf 7895918115861830975622) (lf 3211569) (lf 990888685379911706) (lf 7895918115861830975622)) (node (lf 61026184060971) (lf 1134993977180651550) (lf 140753327849600) (lf 61026184060971)) (node (lf 1035945575865450695) (lf 9150539925943575281722) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9372026984762365821102) (lf 990879888078798856) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 990895282651873428) (lf 3449251) (lf 8781496943784004911136) (lf 990895282651873428)) (node (lf 1532083) (lf 1135039057157390448) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 16577691662) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 720657306387382286) (lf 16712114405) (lf 16712114405))) (node (node (lf 8265006124671624741008) (lf 1134992877333479452) (lf 8191147095726255112234) (lf 8265006124671624741008)) (node (lf 94905178124558541550665770) (lf 6420241642551826022428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161129118) (lf 129754385907748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747998) (lf 129754989035534) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 155653) (lf 141304358985919) (lf 120959567183886) (lf 155653)) (node (lf 6644129827) (lf 810734803673841694) (lf 846770194340085802) (lf 6644129827)) (node (lf 105016045559963) (lf 8264916049926136627228) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 93464394358826) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 147337511141380) (lf 3318163) (lf 9445525680646158417940) (lf 147337511141380)) (node (lf 97318121824393) (lf 1144024265844047944) (lf 9445624781828193304636) (lf 97318121824393)) (node (lf 8523341855) (lf 8855301933377975222302) (lf 8523341855) (lf 8523341855)) (node (lf 16711999689) (lf 135804584968280) (lf 16711999689) (lf 16711999689))) (node (node (lf 48929945329673) (lf 3408183) (lf 7305757414586021543962) (lf 48929945329673)) (node (lf 91277957943850287122169894) (lf 837761899331797032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933166964745) (lf 8265105220901695832128) (lf 48933166964745) (lf 48933166964745)) (node (lf 202318730371182) (lf 7305649318299359805448) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 18144022421519) (lf 3375485) (lf 114359947427872) (lf 18144022421519)) (node (lf 93091568025198314593337380) (lf 5829873772398985314328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 135805658841102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 891794094777597966) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 729663413244969092) (lf 70927023841377) (lf 122060555403278) (lf 729663413244969092)) (node (lf 88255274414894044227608610) (lf 1008898684836642856) (lf 129753781305386) (lf 88255274414894044227608610)) (node (lf 35738222026797) (lf 9371729701549977747484) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345375905) (lf 120958091190320) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1812111379) (lf 3293453) (lf 129756331933716) (lf 1812111379)) (node (lf 32438747488291) (lf 1117024658312331376) (lf 1062971570467356732) (lf 32438747488291)) (node (lf 70922862567473) (lf 9371729708147047514152) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117019166727536808) (lf 135805659873390) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 720660063086346376) (lf 3506497) (lf 120956614541338) (lf 720660063086346376)) (node (lf 62125695688749) (lf 1144008873016803372) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794187) (lf 9298167937122211463254) (lf 1794187) (lf 1794187)) (node (lf 141303419347153) (lf 6936768480020026228744) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999887088878043286) (lf 95667176431662) (lf 936842191987621924) (lf 999887088878043286)) (node (lf 516135) (lf 8855148807692109463576) (lf 516135) (lf 516135)) (node (lf 66526963769417) (lf 806234503587856410) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 999883785980035086) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4764803079) (lf 70926620958785) (lf 8191048004439824875540) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 810743599766863918) (lf 936857585955946544) (lf 8412526037914533249156)) (node (lf 106115557187741) (lf 8412616103305648078876) (lf 106115557187741) (lf 106115557187741)) (node (lf 195720855199780) (lf 135804451520572) (lf 195720855199780) (lf 195720855199780))) (node (node (lf 83418980840616371656237060) (lf 3490073) (lf 6272613645666841002010) (lf 83418980840616371656237060)) (node (lf 26941055131685) (lf 1134990678645768216) (lf 1062971571138445382) (lf 26941055131685)) (node (lf 106115557105825) (lf 7896017206044386557996) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307900350637) (lf 1071931485486956552) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 8043618171440365453450) (lf 3277151) (lf 7305649331493499338784) (lf 8043618171440365453450)) (node (lf 132503030849709) (lf 954865385248292922) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 806241099449761800) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 9445579717244617195528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10625756950164884652056) (lf 756688309610414104) (lf 8191201135623248773156) (lf 10625756950164884652056)) (node (lf 2023575) (lf 9371810764144247308312) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 806234503990509600) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 120957285203982) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 110511187370119) (lf 141304224686273) (lf 990882087907393556) (lf 110511187370119)) (node (lf 15503581351) (lf 900825487919087680) (lf 999920075367235632) (lf 15503581351)) (node (lf 139100905906333) (lf 8855464061865049227292) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547813) (lf 14765654067) (lf 16443547813) (lf 16443547813))) (node (node (lf 5838659603) (lf 3408169) (lf 6494019610548032061466) (lf 5838659603)) (node (lf 103915728511141) (lf 1134992877669023772) (lf 15839494232) (lf 103915728511141)) (node (lf 14228717700) (lf 8855446056262632734764) (lf 14228717700) (lf 14228717700)) (node (lf 1648386740367253550) (lf 6936669400828223897608) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 121506840682651) (lf 3309935) (lf 792721501253402656) (lf 121506840682651)) (node (lf 132504104607889) (lf 1144030863249358932) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330785941) (lf 98417699536910) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 129751499603976) (lf 2007157) (lf 2007157))) (node (node (lf 106113677893777) (lf 810733704162213916) (lf 1153011673150980132) (lf 106113677893777)) (node (lf 12953526425) (lf 9150296715071022415900) (lf 12953526425) (lf 12953526425)) (node (lf 12913288357932668993566) (lf 806237802793877540) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 139104664527037) (lf 96762929217550) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 286739) (lf 140204578824415) (lf 1153030364848504846) (lf 286739)) (node (lf 11476983971) (lf 954849991749959710) (lf 8781496949281563050026) (lf 11476983971)) (node (lf 138001394393243) (lf 9150359765465805717532) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450662432) (lf 129754385956906) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 148437157003279) (lf 3547567) (lf 8191201126827155750932) (lf 148437157003279)) (node (lf 97318121808009) (lf 1008923973604081750) (lf 129756332261436) (lf 97318121808009)) (node (lf 17114341567) (lf 8855401012569777553438) (lf 17114341567) (lf 17114341567)) (node (lf 16175112393) (lf 130849870561368) (lf 16175112393) (lf 16175112393))) (node (node (lf 84628054252200188107210772) (lf 3522871) (lf 8191201130125690634266) (lf 84628054252200188107210772)) (node (lf 131404458762415) (lf 1134999474738790440) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490512009) (lf 8855446067257749012544) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 8191093033839028895752) (lf 16175194349) (lf 16175194349))) (node (node (lf 17044242358287) (lf 3539325) (lf 1071971071261786144) (lf 17044242358287)) (node (lf 101716973625493) (lf 7379400274593406222360) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 114359141818388) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 999880487445102606) (lf 991351) (lf 991351)))) (node (node (node (lf 2483101701) (lf 70927023808577) (lf 129757271015438) (lf 2483101701)) (node (lf 99517145063587) (lf 783720902490964012) (lf 129757137420330) (lf 99517145063587)) (node (lf 68723570860077) (lf 7822257242551085383708) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214430625952) (lf 129754386006064) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 10403094675) (lf 3260687) (lf 999880487445659668) (lf 10403094675)) (node (lf 1342104577746755618) (lf 1144050654123114616) (lf 1153051259596439612) (lf 1342104577746755618)) (node (lf 96716463925156082222497824) (lf 8265006128515753967656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726115) (lf 666607512983814152) (lf 15906726115) (lf 15906726115))) (node (node (lf 828750302635262088) (lf 3227975) (lf 1153006175592841242) (lf 828750302635262088)) (node (lf 35737416605737) (lf 963865987433283630) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966989007) (lf 9372026976508780085344) (lf 14966989007) (lf 14966989007)) (node (lf 17248952497) (lf 990888684171952136) (lf 17248952497) (lf 17248952497))) (node (node (lf 1318945) (lf 109960827592776) (lf 1062942981553995812) (lf 1318945)) (node (lf 1564857) (lf 6346436649659320827928) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 891811142845382682) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 738678302235164686) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 10134560903) (lf 141304359002337) (lf 6272613642368306118676) (lf 10134560903)) (node (lf 2751782947) (lf 963865987097739310) (lf 9445624775231123537968) (lf 2751782947)) (node (lf 139100906021045) (lf 9150539909450900865052) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676963) (lf 135805525262396) (lf 15906676963) (lf 15906676963))) (node (node (lf 117108525703317) (lf 3244315) (lf 720660608680460314) (lf 117108525703317)) (node (lf 3020251173) (lf 774704907478728732) (lf 15839395928) (lf 3020251173)) (node (lf 141300197695665) (lf 8855274919476792344620) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104396091565) (lf 6051198663690790535176) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2214830107) (lf 3440993) (lf 8191093047033168429088) (lf 2214830107)) (node (lf 106114751783057) (lf 1135009370343440442) (lf 106114751783057) (lf 106114751783057)) (node (lf 1080987069898670224) (lf 114361222889480) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007251) (lf 8191246156226359771144) (lf 2007251) (lf 2007251))) (node (node (lf 88521357631633) (lf 864774700667502616) (lf 1062958374717014052) (lf 88521357631633)) (node (lf 3825639465) (lf 9298059816646293913624) (lf 3825639465) (lf 3825639465)) (node (lf 1008927827197329564) (lf 806241101060374560) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020102025499227619388) (lf 1153011673150554126) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 92919001391241) (lf 141303956119745) (lf 936842190913880084) (lf 92919001391241)) (node (lf 22542605918217) (lf 1026926277485690944) (lf 1062971569662050352) (lf 22542605918217)) (node (lf 9298010295745849426076) (lf 9150666010240467468316) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040911075) (lf 122059750793310) (lf 16040911075) (lf 16040911075))) (node (node (lf 10268893319) (lf 3162411) (lf 990885386844979226) (lf 10268893319)) (node (lf 846773498580123812) (lf 783713206245113886) (lf 1071978764487606360) (lf 846773498580123812)) (node (lf 1630279) (lf 9372026947921477763116) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 1062934183581794312) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914654638229) (lf 3482023) (lf 8781442900588476366880) (lf 103914654638229)) (node (lf 8855301943827363070096) (lf 1035951069262037088) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134705007206549) (lf 135802974158862) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131061) (lf 129757137141768) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863905425) (lf 954848892238331932) (lf 1153042461892804644) (lf 123705863905425)) (node (lf 16711622809) (lf 6420223628153316507676) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 135803646017572) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131196) (lf 1071953475719790606) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 15839395854) (lf 1204357)) (node (lf 29139809902627) (lf 1116979578335592478) (lf 8781541985277836836906) (lf 29139809902627)) (node (lf 138001260044443) (lf 7084333436405832597532) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345490653) (lf 891811144321777712) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 114910844690577) (lf 3227913) (lf 936857584076898324) (lf 114910844690577)) (node (lf 11342749833) (lf 1035951068926492768) (lf 999902477678215228) (lf 11342749833)) (node (lf 12819226783) (lf 9372026940224896368670) (lf 12819226783) (lf 12819226783)) (node (lf 15369576617) (lf 135804586000478) (lf 15369576617) (lf 15369576617))) (node (node (lf 88520954929301) (lf 3522875) (lf 990900780007997466) (lf 88520954929301)) (node (lf 8781505959783715651750) (lf 837764098355052588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712329) (lf 9372026958916594040896) (lf 1712329) (lf 1712329)) (node (lf 17248952559) (lf 6494019600652427411464) (lf 17248952559) (lf 17248952559))) (node (node (lf 52228882882575) (lf 3441023) (lf 1071944679627096096) (lf 52228882882575)) (node (lf 134702322458773) (lf 9371648634557661675544) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882121) (lf 98416223518740) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040055) (lf 720660604922314766) (lf 2040055) (lf 2040055)))) (node (node (node (lf 10000343173) (lf 70926889590897) (lf 140753327095822) (lf 10000343173)) (node (lf 99517145063557) (lf 954857688331354156) (lf 9445804915917683802154) (lf 99517145063557)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 1153019922709741616) (lf 15369789603) (lf 15369789603))) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 999920073488187412) (lf 7748434236364146507923)) (node (lf 129205167038635) (lf 774702708455473176) (lf 1153035867104739398) (lf 129205167038635)) (node (lf 96718788228421268019740704) (lf 7084333445201925619756) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846282987) (lf 792708304429236232) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673615379) (lf 3490121) (lf 1153042461221715994) (lf 32437673615379)) (node (lf 11215908654132681343016) (lf 1080959577745129518) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040845519) (lf 9372081032898448162936) (lf 16040845519) (lf 16040845519)) (node (lf 974965) (lf 9445525674049088651272) (lf 974965) (lf 974965))) (node (node (lf 35736342749209) (lf 125353990381668) (lf 990888686051000356) (lf 35736342749209)) (node (lf 1564851) (lf 7895981166252251250712) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 84668301336602) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 87966836064270) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13356032135) (lf 141304358969537) (lf 990879888884105236) (lf 13356032135)) (node (lf 6912598055) (lf 1135002772938129454) (lf 129756332163120) (lf 6912598055)) (node (lf 106115557138589) (lf 9150548916650155622428) (lf 106115557138589) (lf 106115557138589)) (node (lf 1941733) (lf 120959568076870) (lf 1941733) (lf 1941733))) (node (node (lf 117110136348821) (lf 3522845) (lf 8781370839695903424538) (lf 117110136348821)) (node (lf 4094042157) (lf 864776900026302492) (lf 15839494352) (lf 4094042157)) (node (lf 9445602264933595545776) (lf 7896071249239915102252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1135037413930598572) (lf 936830095480487944) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 4093878299) (lf 3375461) (lf 6936741471616401489952) (lf 4093878299)) (node (lf 97318390276241) (lf 1080969473349779520) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 120958292656136) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 114358336815112) (lf 2023635) (lf 2023635))) (node (node (lf 106113677910169) (lf 1080947482781679640) (lf 999913477492162596) (lf 106113677910169)) (node (lf 3825541145) (lf 9371954879332323426328) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 87966836219936) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 93464394285070) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 6198790635083801870468) (lf 9482770506747171569856) (lf 1062942980480253972) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 1135012668542779456) (lf 1153051258791133232) (lf 31338833158153)) (node (lf 4362592303) (lf 9372062967922403770396) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 135805659644014) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671546503) (lf 3326251) (lf 7305703371390492999706) (lf 10671546503)) (node (lf 1062952877965025444) (lf 1008893187614048286) (lf 129757272047710) (lf 1062952877965025444)) (node (lf 12027736550504451858438) (lf 8265105211006091182126) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9372026984762366017742) (lf 6936696422425988169736) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 846764701413228692) (lf 3375481) (lf 990895282852429856) (lf 846764701413228692)) (node (lf 417827) (lf 1144037460319125600) (lf 417827) (lf 417827)) (node (lf 52232775721031) (lf 12013207566) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564565) (lf 1071986462813962248) (lf 7852564565) (lf 7852564565))) (node (node (lf 8264866511433774596240) (lf 1035913685531148316) (lf 936845490925207594) (lf 8264866511433774596240)) (node (lf 33539064422427) (lf 9150341751067296202780) (lf 33539064422427) (lf 33539064422427)) (node (lf 9371954918371161194702) (lf 120958292885540) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872510601273245884) (lf 103359999082510) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 122052099637262) (lf 1335431)) (node (lf 55528357437477) (lf 783718703467708456) (lf 129756332113962) (lf 55528357437477)) (node (lf 9224218816401005428890) (lf 8486285986010308657180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490593) (lf 98418102566960) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 114361021759633) (lf 3178765) (lf 9445624759837960749076) (lf 114361021759633)) (node (lf 12416524425) (lf 1144037459983581280) (lf 999920076172542012) (lf 12416524425)) (node (lf 35738356260913) (lf 9150359772062875484200) (lf 35738356260913) (lf 35738356260913)) (node (lf 16711753897) (lf 140752253771904) (lf 16711753897) (lf 16711753897))) (node (node (lf 101715631349909) (lf 3350935) (lf 999913476821073946) (lf 101715631349909)) (node (lf 1071961176664260774) (lf 1008900884195442732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794255) (lf 8265105225299742343240) (lf 1794255) (lf 1794255)) (node (lf 132507191877809) (lf 990885385637019656) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122606352326807) (lf 85771571781660) (lf 1062971568588308512) (lf 122606352326807)) (node (lf 9002839869819446395028) (lf 7822131139562495524888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 129754385776660) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 891797393312530446) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1220741) (lf 70926889525313) (lf 6936669407425293664276) (lf 1220741)) (node (lf 125906229436549) (lf 1080958477897957420) (lf 990895283926171696) (lf 125906229436549)) (node (lf 95509714816837451367415836) (lf 7896071240443822080028) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1053968771944571042) (lf 135803646214204) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 83417800140907063963435012) (lf 3375385) (lf 8781650059574266019860) (lf 83417800140907063963435012)) (node (lf 8633913991695816810634) (lf 900803498022076440) (lf 1071965570348023878) (lf 8633913991695816810634)) (node (lf 106115691323553) (lf 9150368781461153497132) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224444023324234498218) (lf 74772696383496) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 120409073901723) (lf 3490135) (lf 1153051257314738202) (lf 120409073901723)) (node (lf 11216124835161333661736) (lf 837768496401563700) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178595473) (lf 806229004821676040) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 990895281241817096) (lf 974931) (lf 974931))) (node (node (lf 53328528777241) (lf 138548129915004) (lf 7305757420083579682852) (lf 53328528777241)) (node (lf 1564823) (lf 7379508360984463310872) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 120958292803610) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 1071944679626637326) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9740061028098481635332) (lf 141304224751857) (lf 6493992585651732906004) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 1008908580441292858) (lf 999895880608448560) (lf 15503532199)) (node (lf 139101174472861) (lf 9150593952646429409308) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876133) (lf 13959364659) (lf 1876133) (lf 1876133))) (node (node (lf 7822230220957683957892) (lf 3277089) (lf 936838892781600794) (lf 7822230220957683957892)) (node (lf 130304007577771) (lf 1026906486611935260) (lf 1071978771064406110) (lf 130304007577771)) (node (lf 9445602263833815416992) (lf 8265042159511796252716) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856897071) (lf 1062930885046861832) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 4093878293) (lf 3359079) (lf 1062942981285560352) (lf 4093878293)) (node (lf 132503030833297) (lf 963880281084444744) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380739747986) (lf 98416222961678) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1859795) (lf 1071971069651173384) (lf 1859795) (lf 1859795))) (node (node (lf 123708011454623) (lf 711654512359882780) (lf 120957285629988) (lf 123708011454623)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 135804451291168) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 1153014971685486606) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7379454317793767399558) (lf 3162371) (lf 792714904183635988) (lf 7379454317793767399558)) (node (lf 10920724719606218129416) (lf 1035937874786959432) (lf 990900782289698876) (lf 10920724719606218129416)) (node (lf 4228341791) (lf 7895981169550786134046) (lf 4228341791) (lf 4228341791)) (node (lf 15504023721) (lf 16577691736) (lf 15504023721) (lf 15504023721))) (node (node (lf 1253401) (lf 3309873) (lf 8191147086930162090010) (lf 1253401)) (node (lf 61026184060943) (lf 1144001176435408926) (lf 1071986468585324638) (lf 61026184060943)) (node (lf 963883583378350214) (lf 7896107289032050409536) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9372026984762097385646) (lf 1062937482116726792) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 990895282853224596) (lf 3473785) (lf 9445579730438756728864) (lf 990895282853224596)) (node (lf 1466531) (lf 1144046256412147824) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 122057803939854) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114389) (lf 738671705165299726) (lf 16712114389) (lf 16712114389))) (node (node (lf 8265006124671490523280) (lf 1144000076588236828) (lf 1062946280491581482) (lf 8265006124671490523280)) (node (lf 94905178124558541550665754) (lf 6641602571436743295004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918370892693662) (lf 135805525065764) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 1071960072789655566) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 286725) (lf 141304358887647) (lf 999907975236206606) (lf 286725)) (node (lf 11208532131) (lf 837756401438113822) (lf 990895283523518506) (lf 11208532131)) (node (lf 138001528627387) (lf 8412490002516081475612) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329633) (lf 93466475036714) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1215997190170861574) (lf 3326211) (lf 936852086518677524) (lf 1215997190170861574)) (node (lf 11879653543) (lf 1008922874092453972) (lf 114361826476092) (lf 11879653543)) (node (lf 12953575611) (lf 7896107270340352737310) (lf 12953575611) (lf 12953575611)) (node (lf 16711999657) (lf 15839158360) (lf 16711999657) (lf 16711999657))) (node (node (lf 48930482233353) (lf 3424567) (lf 936852086921330714) (lf 48930482233353)) (node (lf 97318524510375) (lf 864783497096069160) (lf 97318524510375) (lf 97318524510375)) (node (lf 180325813133382) (lf 8855401031261475225664) (lf 180325813133382) (lf 180325813133382)) (node (lf 1657395039200722992) (lf 936838891573641224) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 52229017165847) (lf 3391869) (lf 120960239009824) (lf 52229017165847)) (node (lf 93091568025198314593337364) (lf 6346382606463792283672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 806229005626982420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 114359141564430) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 70927023841345) (lf 15839494158) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1080956278874701864) (lf 1071950177185234986) (lf 88255274378863047984037892)) (node (lf 68723839311931) (lf 7379508363183486566428) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 135804451422256) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1812127763) (lf 3162383) (lf 1071971070456479764) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 1135039056821846128) (lf 8781650081564498575420) (lf 10994520702001000833058)) (node (lf 70922862567457) (lf 7084360464600666636328) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117024664419893416) (lf 140753327513728) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 828750302635278484) (lf 3522881) (lf 999883785980543002) (lf 828750302635278484)) (node (lf 35737416622121) (lf 810743600102408238) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925259) (lf 9371954913417183887446) (lf 1925259) (lf 1925259)) (node (lf 141303419347121) (lf 7305703361494888349704) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 999903581619609754) (lf 98965711314996) (lf 765702102512386084) (lf 999903581619609754)) (node (lf 516119) (lf 9150296712871999160344) (lf 516119) (lf 516119)) (node (lf 53332287234073) (lf 1112482576783982618) (lf 53332287234073) (lf 53332287234073)) (node (lf 13872496543863466033208) (lf 129752707055630) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1543626759) (lf 70926084087873) (lf 1062934184387100692) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 837765197531136046) (lf 891809489148756016) (lf 8412526040113556504708)) (node (lf 139101174472891) (lf 8855337961075482624028) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676963) (lf 999902483382517820) (lf 15906676963) (lf 15906676963))) (node (node (lf 99516071190675) (lf 3522841) (lf 6493974574551758274586) (lf 99516071190675)) (node (lf 33538393350187) (lf 1143997877900525592) (lf 1071986466974711878) (lf 33538393350187)) (node (lf 141300197728433) (lf 8264952087519248678956) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104127639725) (lf 1152996279987585032) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8043618172539877081226) (lf 3318163) (lf 936838893184253984) (lf 8043618172539877081226)) (node (lf 106114751783081) (lf 1008908580776837178) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898670280) (lf 891787497708085256) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023669) (lf 936857583271591944) (lf 2023669) (lf 2023669))) (node (node (lf 10625756967207516225564) (lf 774702708119928856) (lf 1062952877158793252) (lf 10625756967207516225564)) (node (lf 9076653869361316282518) (lf 8265042148516679974936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 1112479278651703328) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 999889283538255886) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 84122371432581) (lf 141304224555201) (lf 8191093040436098662420) (lf 84122371432581)) (node (lf 15503515783) (lf 954868683447631936) (lf 129757137469488) (lf 15503515783)) (node (lf 9298023808194401697964) (lf 9150611967044938924060) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1892455) (lf 14765654195) (lf 1892455) (lf 1892455))) (node (node (lf 5838725143) (lf 3424553) (lf 6936741468317866606618) (lf 5838725143)) (node (lf 130304007577765) (lf 1144000076923781148) (lf 130856648556632) (lf 130304007577765)) (node (lf 15302459524) (lf 9150593961442522431532) (lf 15302459524) (lf 15302459524)) (node (lf 140203907735787) (lf 936833394015420424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 103914386186389) (lf 3342703) (lf 990888685782564896) (lf 103914386186389)) (node (lf 8855301943827497320616) (lf 1008923973939626070) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916693) (lf 98418102239246) (lf 14295916693) (lf 14295916693)) (node (lf 8389599349) (lf 1071931485487562760) (lf 8389599349) (lf 8389599349))) (node (node (lf 123705863938193) (lf 837755301926486044) (lf 999920074561929252) (lf 123705863938193)) (node (lf 16711688377) (lf 9297870667660967264284) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 806241101328810020) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664395965) (lf 120958090608654) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1161947396767268868) (lf 140204578824383) (lf 13959364622) (lf 1161947396767268868)) (node (lf 15235113123) (lf 963857191004717086) (lf 936857585553293354) (lf 15235113123)) (node (lf 105015911211163) (lf 9297933718055750565916) (lf 105015911211163) (lf 105015911211163)) (node (lf 12987084341976450662432) (lf 1071955129014272042) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 97317584773257) (lf 3383707) (lf 1062952876085051412) (lf 97317584773257)) (node (lf 11879653541) (lf 1080981567642140758) (lf 1071971073140834364) (lf 11879653541)) (node (lf 12819325103) (lf 9371909846634584522782) (lf 12819325103) (lf 12819325103)) (node (lf 16175112361) (lf 140746079010867) (lf 16175112361) (lf 16175112361))) (node (node (lf 84628054252196339615170568) (lf 3359035) (lf 1062952876487704602) (lf 84628054252196339615170568)) (node (lf 131403384971431) (lf 1144006673993547816) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027399367) (lf 9150593972437638709312) (lf 14027399367) (lf 14027399367)) (node (lf 141303419363565) (lf 1062939681140015112) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 52228882915351) (lf 3359103) (lf 120957017194528) (lf 52228882915351)) (node (lf 103915996881045) (lf 8264843990133075312664) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 114361222987796) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040503) (lf 129752304353294) (lf 1040503) (lf 1040503)))) (node (node (node (lf 172037) (lf 70927023743073) (lf 1071978764487606286) (lf 172037)) (node (lf 99517413499043) (lf 837764098019508268) (lf 1071977669002641450) (lf 99517413499043)) (node (lf 68723570860061) (lf 8264979100320919928860) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 135805525164080) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161191059) (lf 3293455) (lf 129752304910356) (lf 14161191059)) (node (lf 102816082665643) (lf 1144052853146370172) (lf 114362497564742) (lf 102816082665643)) (node (lf 96718788228421268288241712) (lf 9298023796645367906344) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 693629111150690312) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 3260743) (lf 999920073890840602) (lf 1269787)) (node (lf 62125695672361) (lf 1008901983707070510) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040730831) (lf 9298276037806919712880) (lf 16040730831) (lf 16040730831)) (node (lf 16174948529) (lf 8191147077034557440008) (lf 16174948529) (lf 16174948529))) (node (node (lf 18144022470681) (lf 116557897359444) (lf 7305703376888051138596) (lf 18144022470681)) (node (lf 1515687) (lf 6420241640352802766872) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 1112497969947000858) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 792721498568917006) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 141304359002305) (lf 6493974571253223391252) (lf 11208302727)) (node (lf 3154452519) (lf 1008901983371526190) (lf 114361021169712) (lf 3154452519)) (node (lf 139100906021037) (lf 9298113862040845713436) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497681061) (lf 1153024870713393212) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 99516071190661) (lf 3277083) (lf 990879889286758426) (lf 99516071190661)) (node (lf 4094009387) (lf 783712106733486108) (lf 130855843250264) (lf 4094009387)) (node (lf 141300197695649) (lf 9297996777246626889772) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135039063399416036) (lf 6272559592575707807752) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 33537319477275) (lf 3490145) (lf 1062939682750627872) (lf 33537319477275)) (node (lf 132504104607919) (lf 1144016569598197818) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898621072) (lf 135803645788168) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007219) (lf 1062958372837965832) (lf 2007219) (lf 2007219))) (node (node (lf 106113677910173) (lf 900803497686532120) (lf 8781541981979301953572) (lf 106113677910173)) (node (lf 4362543145) (lf 8265105198911463276568) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 1112485875721568288) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619388) (lf 792726996127137806) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 110511187435657) (lf 141303419248833) (lf 765693306419363860) (lf 110511187435657)) (node (lf 26940786663433) (lf 1035933476740448320) (lf 8781650074967428808752) (lf 26940786663433)) (node (lf 9298023808193998979228) (lf 9298239962830412316700) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007367) (lf 15839396019) (lf 15504007367) (lf 15504007367))) (node (node (lf 14429659287) (lf 3195179) (lf 1062942980882907162) (lf 14429659287)) (node (lf 1062946280693907620) (lf 864777999537930270) (lf 130857722298456) (lf 1062946280693907620)) (node (lf 56630687899719) (lf 9372062976718496792620) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485231) (lf 6051252706886319079432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506840682645) (lf 3539313) (lf 9445525687243228184608) (lf 121506840682645)) (node (lf 1466419) (lf 1080987065535823968) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 13960110094) (lf 16443416725) (lf 16443416725)) (node (lf 8389566565) (lf 1071977666720940040) (lf 8389566565) (lf 8389566565))) (node (node (lf 123708011454617) (lf 963856091493089308) (lf 1062971568856743972) (lf 123708011454617)) (node (lf 1531963) (lf 7084306414808068325404) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 98417297260580) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 1153018270220419086) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106302) (lf 130855843250190) (lf 1335429)) (node (lf 55528088969251) (lf 1134993976845107230) (lf 114360618516522) (lf 55528088969251)) (node (lf 7010609527555859234970) (lf 7822203199355556839452) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123710025212065) (lf 1112497971423395888) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 96767761850504) (lf 3260681) (lf 990900779605344276) (lf 96767761850504)) (node (lf 101716705222793) (lf 1080987065200279648) (lf 129754989264956) (lf 101716705222793)) (node (lf 17114325167) (lf 6420241649148895789096) (lf 17114325167) (lf 17114325167)) (node (lf 16712081609) (lf 15839494323) (lf 16712081609) (lf 16712081609))) (node (node (lf 84122774184073) (lf 3244349) (lf 1062958374045925402) (lf 84122774184073)) (node (lf 1071953480082866342) (lf 864785696119324716) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14027399305) (lf 9298276011418640646208) (lf 14027399305) (lf 14027399305)) (node (lf 16175194321) (lf 6936741458422261956616) (lf 16175194321) (lf 16175194321))) (node (node (lf 52231030431759) (lf 3473791) (lf 1153009474127724576) (lf 52231030431759)) (node (lf 6936804533563976614036) (lf 6346391613663047041048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 135799618863124) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089207) (lf 765696601867108366) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11074084997) (lf 70926889590881) (lf 1153052355081388046) (lf 11074084997)) (node (lf 125906229469349) (lf 963864887586111532) (lf 7305757426680649449520) (lf 125906229469349)) (node (lf 68723570810925) (lf 9297996768450533867548) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 1153018270221000752) (lf 15772475619) (lf 15772475619))) (node (node (lf 1220629) (lf 3227925) (lf 129757137240084) (lf 1220629)) (node (lf 129205167022243) (lf 783709907710230552) (lf 120959567331398) (lf 129205167022243)) (node (lf 96718788228420168508112928) (lf 7379481350381815316524) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16040943787) (lf 846751500762988552) (lf 16040943787) (lf 16040943787))) (node (node (lf 1270031589472165906) (lf 3391829) (lf 1062971568185655322) (lf 1270031589472165906)) (node (lf 91882494649641645491191848) (lf 1116988374764159022) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1071978771065200838) (lf 98415417606152) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1007733) (lf 7305757404690416893960) (lf 1007733) (lf 1007733))) (node (node (lf 53328528793625) (lf 126453502009446) (lf 8191147092427720228900) (lf 53328528793625)) (node (lf 1466535) (lf 9150359763266782461976) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 98416626171930) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 120957016735758) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 891803995751907463) (lf 141304358904033) (lf 8191075026037589147668) (lf 891803995751907463)) (node (lf 11342766243) (lf 1144009972192886830) (lf 1071971072335527984) (lf 11342766243)) (node (lf 139101174472885) (lf 9371909845535072895004) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676901) (lf 129755661099078) (lf 15906676901) (lf 15906676901))) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 9445453626350655242266) (lf 6641530511650192507012)) (node (lf 4094009381) (lf 954848892573876252) (lf 130856649359470) (lf 4094009381)) (node (lf 9445602264933595545760) (lf 8265006130714777223212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135039063399366828) (lf 666607517547266056) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2214830101) (lf 3391845) (lf 936842191719186464) (lf 2214830101)) (node (lf 132503030833321) (lf 1116998270368809024) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 999897532694511624) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 120960238813192) (lf 2023603) (lf 2023603))) (node (node (lf 123705863954585) (lf 1116976279800709144) (lf 129756332064804) (lf 123705863954585)) (node (lf 8120639529) (lf 6346391615862070296604) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 98417028825120) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 120957687906318) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7379382255801213173892) (lf 9482770506746634698944) (lf 6936768486617095995412) (lf 7379382255801213173892)) (node (lf 10920724719606218145828) (lf 1144019867797536832) (lf 9445804919216218685488) (lf 10920724719606218145828)) (node (lf 4362592287) (lf 9372080982320913285148) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 140751448465536) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429708439) (lf 3440943) (lf 936845489851465754) (lf 14429708439)) (node (lf 1433647) (lf 1080950781652107294) (lf 1071978771869712478) (lf 1433647)) (node (lf 1468229559387742214) (lf 7896107282434980642868) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9372026984762366017710) (lf 936836692550352904) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 990879889489084564) (lf 3408249) (lf 8191201133424225517600) (lf 990879889489084564)) (node (lf 417811) (lf 1135032460087623780) (lf 417811) (lf 417811)) (node (lf 103367511432038939215151126) (lf 7986675726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 1153051256106778632) (lf 7852433461) (lf 7852433461))) (node (node (lf 8265006124671624773784) (lf 1080949681804935196) (lf 792726998811541546) (lf 8265006124671624773784)) (node (lf 34638576050203) (lf 9297915703657241051164) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265145767599913156766) (lf 135804451323940) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 120958896013326) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 2105473) (lf 15838412814) (lf 1204363)) (node (lf 29139809902597) (lf 837761898996252712) (lf 1071971071932874794) (lf 29139809902597)) (node (lf 9224227823600260169882) (lf 8855220867485170778140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474257) (lf 96765009920048) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 936845490254913672) (lf 3195149) (lf 114359142121492) (lf 936845490254913672)) (node (lf 6789194545579406164104) (lf 1035953267949748324) (lf 129757137567804) (lf 6789194545579406164104)) (node (lf 35738356162593) (lf 7084333443002902364200) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117024664420122824) (lf 1112519964743286878) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 101715094446217) (lf 3375425) (lf 129756331982874) (lf 101715094446217)) (node (lf 1450033) (lf 1080958478233501740) (lf 1450033) (lf 1450033)) (node (lf 1925327) (lf 8412679177889687191624) (lf 1925327) (lf 1925327)) (node (lf 17248952557) (lf 8191120055436793167880) (lf 17248952557) (lf 17248952557))) (node (node (lf 122608365609119) (lf 86871083409438) (lf 8781650066171335786528) (lf 122608365609119)) (node (lf 9002857884217955877012) (lf 7895918115857467949080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 135805524934676) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926621122649) (lf 114359544266766) (lf 70926621122649) (lf 70926621122649)))) (node (node (node (lf 1351813) (lf 70926889394241) (lf 936833394820726804) (lf 1351813)) (node (lf 6641602578041397330052) (lf 1116987274916986924) (lf 8191201142220318539824) (lf 6641602578041397330052)) (node (lf 95509714830349899516968988) (lf 8265006121918684200988) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 103359999082547) (lf 1876069) (lf 1876069))) (node (node (lf 83418980732527781374738436) (lf 3408153) (lf 1071986463619268628) (lf 83418980732527781374738436)) (node (lf 8633913990596238000266) (lf 1008889889079164952) (lf 999920076843630662) (lf 8633913990596238000266)) (node (lf 141300197744817) (lf 9371729710346070769708) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091627) (lf 120955405975560) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6862900449933387776138) (lf 3539287) (lf 6272631663363885400096) (lf 6862900449933387776138)) (node (lf 97318524526761) (lf 864790094165835828) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353737) (lf 1112473779482869768) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007699) (lf 8191201120230085984264) (lf 1007699) (lf 1007699))) (node (node (lf 53330676293661) (lf 139647641542782) (lf 936852087592419364) (lf 53330676293661)) (node (lf 2023615) (lf 7379562404179991855128) (lf 2023615) (lf 2023615)) (node (lf 123709890978005) (lf 135804451242010) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 891802890870751246) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205143286557491204) (lf 141304224751841) (lf 7305649324896429572116) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 1080966174479351866) (lf 129754183958576) (lf 11745419427)) (node (lf 103915996946589) (lf 9298167905236374257692) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443613413) (lf 13960110168) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3227941) (lf 738675007189975066) (lf 1237015)) (node (lf 103915460059301) (lf 1035913685866692636) (lf 130857723101294) (lf 103915460059301)) (node (lf 15369674953) (lf 8265105209906579554348) (lf 15369674953) (lf 15369674953)) (node (lf 69826572574767) (lf 8781316786604770230280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478020867438799962132) (lf 3408231) (lf 6936768493214165762080) (lf 10478020867438799962132)) (node (lf 106114751733905) (lf 1008916277358231624) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 98416625664014) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1153035862943989768) (lf 1859763) (lf 1859763))) (node (node (lf 88521223381137) (lf 756690508633669660) (lf 999889283538681892) (lf 88521223381137)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145255452758) (lf 999897534305124384) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304224653501) (lf 846773490995822606) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7379454317793767399556) (lf 3195139) (lf 990888684977258516) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 1080973871060746312) (lf 8191246184813662093372) (lf 97318121824421)) (node (lf 8523341883) (lf 8264916051025648255006) (lf 8523341883) (lf 8523341883)) (node (lf 16712081639) (lf 122052099637299) (lf 16712081639) (lf 16712081639))) (node (node (lf 48929945346057) (lf 3391797) (lf 1062946279417839642) (lf 48929945346057)) (node (lf 25841409253391) (lf 774711504548495400) (lf 1153052362329292910) (lf 25841409253391)) (node (lf 1035941177416278150) (lf 8265042170506912530496) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9372022478413690945710) (lf 8781370829800298774536) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302559) (lf 3506553) (lf 936857584882204704) (lf 1302559)) (node (lf 1466515) (lf 1135043455203901560) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 135804584968206) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114357) (lf 765693303332175886) (lf 16712114357) (lf 16712114357))) (node (node (lf 1335331) (lf 756691608145297438) (lf 8781442906086034505770) (lf 1335331)) (node (lf 94905178115550791936065562) (lf 6862963500321660567580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9371950412022486253726) (lf 806241101731463210) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 1153024867290284046) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 155655) (lf 141304358887615) (lf 129755660206094) (lf 155655)) (node (lf 11476967587) (lf 864777999202385950) (lf 8191201138921783656490) (lf 11476967587)) (node (lf 103916399583387) (lf 8486276978811053899804) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010280481) (lf 135804451373098) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 148436083138566) (lf 3416479) (lf 846758099712180244) (lf 148436083138566)) (node (lf 11342766217) (lf 1117009265149542484) (lf 120960239239228) (lf 11342766217)) (node (lf 12953575599) (lf 9150539910550412492830) (lf 12953575599) (lf 12953575599)) (node (lf 15503794345) (lf 16577822808) (lf 15503794345) (lf 15503794345))) (node (node (lf 48932092846089) (lf 3473719) (lf 846761398247063578) (lf 48932092846089)) (node (lf 105015240155307) (lf 1008898685172187176) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027399367) (lf 9150548936441364922432) (lf 14027399367) (lf 14027399367)) (node (lf 202317723713584) (lf 738665111585325064) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 34636831121423) (lf 3416479) (lf 999913477223727136) (lf 34636831121423)) (node (lf 103916265447589) (lf 6641530511643681980440) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 806232304161914900) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 81369766199310) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 73733) (lf 70927023808625) (lf 130856648556558) (lf 73733)) (node (lf 88255274414894044026257412) (lf 1116985075893731368) (lf 1153014971685863466) (lf 88255274414894044026257412)) (node (lf 68723570860085) (lf 7896017197248293535772) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 999897535378866224) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5570256915) (lf 3211535) (lf 1153035863749296148) (lf 5570256915)) (node (lf 1342097980676988962) (lf 1144046256076603504) (lf 9445732868219250393148) (lf 1342097980676988962)) (node (lf 70922862534689) (lf 7084387486198430908456) (lf 70922862534689) (lf 70922862534689)) (node (lf 1117024664285675688) (lf 140754066178176) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 828746454143238280) (lf 3547567) (lf 129752707563546) (lf 828746454143238280)) (node (lf 62125695688745) (lf 837765197866680366) (lf 62125695688745) (lf 62125695688745)) (node (lf 128657491869834) (lf 9150666042126304673878) (lf 128657491869834) (lf 128657491869834)) (node (lf 132507057660081) (lf 936845488643506184) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 999903581619609750) (lf 102264246198330) (lf 990885387516067876) (lf 999903581619609750)) (node (lf 93696104730989123072213014) (lf 9297870665461944008728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526963769369) (lf 806241100657721370) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872528070710259286072) (lf 1071941381091704846) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 2617368583) (lf 141304359002361) (lf 8781343814799604269076) (lf 2617368583)) (node (lf 8412526040113757855876) (lf 864786795295408174) (lf 990900781484392496) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 9298059818845317169180) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876195) (lf 1112511166368432188) (lf 1876195) (lf 1876195))) (node (node (lf 117108257235091) (lf 3162395) (lf 7305631313796454940698) (lf 117108257235091)) (node (lf 3288703019) (lf 711654512695427100) (lf 14765654104) (lf 3288703019)) (node (lf 141300197728417) (lf 7084387488397454164012) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104396091621) (lf 5682263782215928414216) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1286173) (lf 3342687) (lf 738678305724858400) (lf 1286173)) (node (lf 97318524493969) (lf 1080966174814896186) (lf 97318524493969) (lf 97318524493969)) (node (lf 1008921229322158224) (lf 891811141637423112) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056437) (lf 891787498916200456) (lf 2056437) (lf 2056437))) (node (node (lf 10625756967207516209176) (lf 783709907374686232) (lf 936857585150640164) (lf 10625756967207516209176)) (node (lf 1515577) (lf 8855337958876459368472) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 806237802525442080) (lf 139103053717661) (lf 139103053717661)) (node (lf 9372081034554964132026) (lf 129753378226190) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 92919001325701) (lf 141303956250849) (lf 1062939681945321492) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 963875882702389312) (lf 1071977669405294640) (lf 8486285992611741450374)) (node (lf 9298023808194401697948) (lf 9298185919634883772444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13208400242012121219110) (lf 14765654135) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10268893331) (lf 3457321) (lf 936842191316533274) (lf 10268893331)) (node (lf 130304812916909) (lf 756691608480841758) (lf 140752253354072) (lf 130304812916909)) (node (lf 125358554284164) (lf 9371954890327439704108) (lf 125358554284164) (lf 125358554284164)) (node (lf 140203907735783) (lf 693629115311538184) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121506572230805) (lf 3441009) (lf 8191147090228696973344) (lf 121506572230805)) (node (lf 8855234388183685070992) (lf 1144031962760986710) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443482325) (lf 103366105989134) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 1152996279988191240) (lf 8121131109) (lf 8121131109))) (node (node (lf 123708011454621) (lf 864776899690758172) (lf 129757137371172) (lf 123708011454621)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 846775147242684452) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104127525053) (lf 999895880608120846) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1106053) (lf 140204578693311) (lf 14765654030) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1008893187278503966) (lf 891806190613872682) (lf 8338730055520019054755)) (node (lf 138001528610987) (lf 9371720694350722990108) (lf 138001528610987) (lf 138001528610987)) (node (lf 1585337444088872992) (lf 846775148047990832) (lf 1585337444088872992) (lf 1585337444088872992))) (node (node (lf 114909770817673) (lf 3178761) (lf 8781496937186935144468) (lf 114909770817673)) (node (lf 101716168319113) (lf 1117010364661170262) (lf 1153035866433650748) (lf 101716168319113)) (node (lf 12819325087) (lf 8412724190796216795166) (lf 12819325087) (lf 12819325087)) (node (lf 16711983305) (lf 140746079264856) (lf 16711983305) (lf 16711983305))) (node (node (lf 84628054252200188107210760) (lf 3391803) (lf 936857584479551514) (lf 84628054252200188107210760)) (node (lf 131404458746027) (lf 783720902826508332) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455614601) (lf 9150666030031676768320) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192107217) (lf 8781388844198808289288) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 34636696870927) (lf 3383707) (lf 999887084515426336) (lf 34636696870927)) (node (lf 134702859460773) (lf 8412417942723020161048) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769431) (lf 114359142375444) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 1071938082556772366) (lf 974951) (lf 974951)))) (node (node (node (lf 303109) (lf 70927023743041) (lf 1153043558988234766) (lf 303109)) (node (lf 125906229436579) (lf 864785695783780396) (lf 1062971569259397162) (lf 125906229436579)) (node (lf 68723839311925) (lf 8412553052910864777244) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 1071955129416925232) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403111059) (lf 3326223) (lf 1071938082557329428) (lf 10403111059)) (node (lf 129204361732267) (lf 702645114417414168) (lf 120960239321158) (lf 129204361732267)) (node (lf 96718788228421268288241696) (lf 7896107275837910876200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 720650709317566472) (lf 15906726059) (lf 15906726059))) (node (node (lf 32437673631771) (lf 3342663) (lf 129757137289242) (lf 32437673631771)) (node (lf 62126769446957) (lf 1026916382216585262) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 9372063014101892137072) (lf 14966972615) (lf 14966972615)) (node (lf 141303419117745) (lf 1062946278209880072) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 35736342749213) (lf 117657408987222) (lf 936845490522554404) (lf 35736342749213)) (node (lf 1515671) (lf 7084324427007554584600) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 114361223036954) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 891800691847462926) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 141304358969585) (lf 936836693355659284) (lf 13355786375)) (node (lf 6912548903) (lf 1080959577409585198) (lf 120960239140912) (lf 6912548903)) (node (lf 139100906021021) (lf 8265105201110486532124) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789605) (lf 1153057306910392380) (lf 15369789605) (lf 15369789605))) (node (node (lf 117108257235077) (lf 3293467) (lf 8191075029336124031002) (lf 117108257235077)) (node (lf 33538393350181) (lf 810733704497758236) (lf 140751448047704) (lf 33538393350181)) (node (lf 141300197630113) (lf 7379562415175108132908) (lf 141300197630113) (lf 141300197630113)) (node (lf 1080994218402152620) (lf 6936642379230459625480) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1946378261) (lf 3514795) (lf 8781388857392947822624) (lf 1946378261)) (node (lf 132503030849681) (lf 900825488254632000) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 98415418212360) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 8781541966586139164680) (lf 2056439) (lf 2056439))) (node (node (lf 123705863954589) (lf 963853892469833752) (lf 114360215863332) (lf 123705863954589)) (node (lf 4362543129) (lf 8855401009271242670104) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 891811143248035872) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1711438235534524476) (lf 846770192460890126) (lf 1711438235534524476) (lf 1711438235534524476)))) (node (node (node (lf 110512261177481) (lf 9482770506747171700960) (lf 990885386442326036) (lf 110512261177481)) (node (lf 31339370061861) (lf 1080969473014235200) (lf 9445732861622180626480) (lf 31339370061861)) (node (lf 1564735) (lf 9372026939125384740892) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 16577822928) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546515) (lf 3244331) (lf 8781415875692177211418) (lf 10671546515)) (node (lf 1062952877965025450) (lf 954849992085504030) (lf 140753327095896) (lf 1062952877965025450)) (node (lf 1468220762355195910) (lf 8265006131814288850990) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 140203773452463) (lf 6272613635771236352008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121508719763613) (lf 3391859) (lf 936852087323983904) (lf 121508719763613)) (node (lf 434227) (lf 1117015862554853472) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 16577593358) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 1062971566977695752) (lf 8389566549) (lf 8389566549))) (node (node (lf 123708011454609) (lf 1008892087766876188) (lf 8781650068370359042084) (lf 123708011454609)) (node (lf 34638710399019) (lf 8412471988117571960860) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610245099679) (lf 90167940153380) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513899808129212) (lf 891816085010481166) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138823) (lf 9445881521099733975230) (lf 140751448047630) (lf 1138823)) (node (lf 55528357404707) (lf 1144001176099864606) (lf 120960239091754) (lf 55528357404707)) (node (lf 9224227824150620029098) (lf 7895990175650529263644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490641) (lf 114361223217200) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 114359947894920) (lf 3293449) (lf 1062958373643272212) (lf 114359947894920)) (node (lf 12416589993) (lf 1117015862219309152) (lf 1071960072789884988) (lf 12416589993)) (node (lf 17114325151) (lf 7379472340983537303592) (lf 17114325151) (lf 17114325151)) (node (lf 16712081577) (lf 16577822940) (lf 16712081577) (lf 16712081577))) (node (node (lf 88520954929289) (lf 3277117) (lf 114359544774682) (lf 88520954929289)) (node (lf 1071961176731410602) (lf 954857688666898476) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1646729) (lf 9372062987713613070400) (lf 1646729) (lf 1646729)) (node (lf 16175194289) (lf 936842190108573704) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521357615255) (lf 3539327) (lf 129757137338400) (lf 88521357615255)) (node (lf 9002857885867424759972) (lf 6862900447727854010392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 120958292754452) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023655) (lf 792718200033984526) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1122437) (lf 70926889590849) (lf 5903651739295679725588) (lf 1122437)) (node (lf 99517413499013) (lf 1008900883859898412) (lf 936852088397725744) (lf 99517413499013)) (node (lf 68723570745373) (lf 9371783744745506291740) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 1153057306105086000) (lf 15504007331) (lf 15504007331))) (node (node (lf 29138736029715) (lf 3277077) (lf 1071977667526246420) (lf 29138736029715)) (node (lf 6862972516324592599178) (lf 810731505474502680) (lf 999907975236354118) (lf 6862972516324592599178)) (node (lf 106115691421857) (lf 8264925065921484406828) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442795) (lf 891787497707782152) (lf 15772442795) (lf 15772442795))) (node (node (lf 1270046982769180699) (lf 3408215) (lf 8781650062872800903194) (lf 1270046982769180699)) (node (lf 11216124826914795126824) (lf 1135002773273673774) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 114912858284177) (lf 135798812950536) (lf 114912858284177) (lf 114912858284177)) (node (lf 958563) (lf 936852085713371144) (lf 958563) (lf 958563))) (node (node (lf 53330676293663) (lf 131951060148336) (lf 1062946280088928292) (lf 53330676293663)) (node (lf 1466519) (lf 9297933715856727310360) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 84670382014490) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 999887084514967566) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 141304358904001) (lf 1062937482922033172) (lf 1122313)) (node (lf 11745435815) (lf 1008905281906409524) (lf 1153035865628344368) (lf 11745435815)) (node (lf 106115557073053) (lf 8412724189696705167388) (lf 106115557073053) (lf 106115557073053)) (node (lf 2007269) (lf 135805525344326) (lf 2007269) (lf 2007269))) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 6936714446720102334490) (lf 7822122132367603810436)) (node (lf 97318390292645) (lf 963856091828633628) (lf 140752254009472) (lf 97318390292645)) (node (lf 9445602264933595480224) (lf 8855301941074556616748) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 990873291008933896) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477269) (lf 3424613) (lf 765699903489130528) (lf 33537319477269)) (node (lf 106114751766673) (lf 1135012668878323776) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 129754385678344) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 999913475613114376) (lf 2056403) (lf 2056403))) (node (node (lf 106113677910161) (lf 1134990678310223896) (lf 1071971071530221604) (lf 106113677910161)) (node (lf 8120639513) (lf 6420178592157042720796) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 87968916897824) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 129753780928526) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7379454313395251101828) (lf 9482770504547611443392) (lf 7305703368091958116372) (lf 7379454313395251101828)) (node (lf 10920724715757726105608) (lf 1008916277022687304) (lf 936857586761252924) (lf 10920724715757726105608)) (node (lf 8523358271) (lf 7822176178857304195102) (lf 8523358271) (lf 8523358271)) (node (lf 16175128805) (lf 140754065948800) (lf 16175128805) (lf 16175128805))) (node (node (lf 14429642887) (lf 3178801) (lf 792718202718519322) (lf 14429642887)) (node (lf 26941189349391) (lf 1116979578671136798) (lf 130857723199598) (lf 26941189349391)) (node (lf 127008023060679) (lf 8265105214304626065460) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 720650713075810312) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 990895282853224602) (lf 3424633) (lf 1062952876890357792) (lf 990895282853224602)) (node (lf 1482931) (lf 1117024658647875696) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 14765416462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980582645) (lf 693635708220506126) (lf 16980582645) (lf 16980582645))) (node (node (lf 8265006124671624773776) (lf 1116978478823964700) (lf 990888686453653546) (lf 8265006124671624773776)) (node (lf 67623924883483) (lf 9371702679952213475356) (lf 67623924883483) (lf 67623924883483)) (node (lf 9371954918371161194654) (lf 999897534573559844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 999902477677985806) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1335435) (lf 70927023841401) (lf 130849266401294) (lf 1335435)) (node (lf 55528894308389) (lf 864783496760524840) (lf 120957688283178) (lf 55528894308389)) (node (lf 1548349) (lf 9150368772665060474908) (lf 1548349) (lf 1548349)) (node (lf 123709890896033) (lf 120958090633264) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1204243) (lf 3244301) (lf 120960238911508) (lf 1204243)) (node (lf 1400875) (lf 1080990363735162982) (lf 1071977670210601020) (lf 1400875)) (node (lf 35738222010417) (lf 8264925063722461151272) (lf 35738222010417) (lf 35738222010417)) (node (lf 1117024664420122792) (lf 1153057309192093790) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 101715631349897) (lf 3408193) (lf 1071971070859132954) (lf 101715631349897)) (node (lf 26941189365801) (lf 1116987275252531244) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695883) (lf 8855401035659521736776) (lf 1695883) (lf 1695883)) (node (lf 16175177937) (lf 1062942979674947592) (lf 16175177937) (lf 16175177937))) (node (node (lf 122606218076311) (lf 92368641548328) (lf 1071986464424575008) (lf 122606218076311)) (node (lf 516153) (lf 8264852997332330070040) (lf 516153) (lf 516153)) (node (lf 66526426865737) (lf 806232304564568090) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872528070710259515480) (lf 84668301131790) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 1105927) (lf 70926621089889) (lf 693635712381304852) (lf 1105927)) (node (lf 8412526040113757855906) (lf 1135001673426501676) (lf 1062952877964099632) (lf 8412526040113757855906)) (node (lf 106115557187765) (lf 8855301932278463594524) (lf 106115557187765) (lf 106115557187765)) (node (lf 1603345245797105700) (lf 103362079686716) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 83418980840616371656237074) (lf 3424537) (lf 9445804903823055896596) (lf 83418980840616371656237074)) (node (lf 8633913991695749628042) (lf 1026904287588679704) (lf 129757137649734) (lf 8633913991695749628042)) (node (lf 141300197744801) (lf 7084360466799689891884) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507057873069) (lf 999873890375286792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 8043492070650799079562) (lf 3162463) (lf 6493992592248802672672) (lf 8043492070650799079562)) (node (lf 106114751783085) (lf 1135006071808557108) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 806232303356608520) (lf 123709085524113) (lf 123709085524113)) (node (lf 811091) (lf 1062952875279745032) (lf 811091) (lf 811091))) (node (node (lf 53330676293657) (lf 702645114081869848) (lf 846766895805202468) (lf 53330676293657)) (node (lf 1368215) (lf 8265006119719660945432) (lf 1368215) (lf 1368215)) (node (lf 139103322218715) (lf 999897533902471194) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 114360215437326) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 9740205152082650513412) (lf 141304224751809) (lf 936838892378947604) (lf 9740205152082650513412)) (node (lf 15503515811) (lf 1116994971498381370) (lf 1071953475720118320) (lf 15503515811)) (node (lf 139100905971885) (lf 9371954881531346681884) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 13959618648) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 2080579607) (lf 3309861) (lf 990882088310046746) (lf 2080579607)) (node (lf 130303739125925) (lf 1080949682140479516) (lf 140753327751296) (lf 130303739125925)) (node (lf 14295834757) (lf 9371909854331165917228) (lf 14295834757) (lf 14295834757)) (node (lf 69826438291503) (lf 9445399573259522048008) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521223397525) (lf 3457383) (lf 7305703374689027883040) (lf 88521223397525)) (node (lf 132504104607913) (lf 1008922874427998292) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308436063486623764) (lf 98417028366350) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 120955406581768) (lf 1728691) (lf 1728691))) (node (node (lf 106113677893785) (lf 774704907143184412) (lf 129753378652196) (lf 106113677893785)) (node (lf 16711622837) (lf 8412426952121298173980) (lf 16711622837) (lf 16711622837)) (node (lf 1576312652513853470) (lf 129754385874976) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304224522429) (lf 891809487940616206) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1269899) (lf 3219847) (lf 8191147083631627206676) (lf 1269899)) (node (lf 92919941079177) (lf 1117002668079775816) (lf 1062958376327626812) (lf 92919941079177)) (node (lf 4228243487) (lf 9371720695450234617886) (lf 4228243487) (lf 4228243487)) (node (lf 16175128777) (lf 122057803939928) (lf 16175128777) (lf 16175128777))) (node (node (lf 18143619751945) (lf 3473717) (lf 8781442897289941483546) (lf 18143619751945)) (node (lf 34637770743823) (lf 783718703803252776) (lf 34637770743823) (lf 34637770743823)) (node (lf 1035945575462789254) (lf 8855337980866691924032) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974385) (lf 6272631650169745866760) (lf 1974385) (lf 1974385))) (node (node (lf 18144022454287) (lf 3187075) (lf 1062958374448578592) (lf 18144022454287)) (node (lf 1482805) (lf 1144050654458658936) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 15839158286) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 792714901499052046) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885984291) (lf 774706006654812190) (lf 9445525692740786323498) (lf 2885984291)) (node (lf 94905178124557991190806554) (lf 7084324429206577840156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 846775147645337642) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 114362497417230) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))))
set_option maxRecDepth 524288 in
private def p38385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x286c1e684aca867149428f94330df150de2918147286d06960be943f12fe226c0d2543f9fda01fc88088a5118e50f604380070269069603f808123fe125c9c093dd0a4a007c00880170a3e50e40e581a50342026c04a83af26ae1364a1d82c105960b3493991b924821b4c36884650a8208d403c543b8022020c01792732372145433084e4a873148ca1bc5cd24d150d60d5809b28671c3c93953c581024f122f8c1ab00fe007c00880170a3e50c40d185f1092e06849ab89b1037e2662a18c99d036e26c2a17c99d03662662a16c54100de0262a15c98f121950a60d5809b012a150c0358a97037e2752a13c1b7138150960d981bf141d508e54c81bf13ad508623884731489505ea0b8a40a83f171482ac99b20aa2672a0ec08100fe112c9b2541b8642268aa0cc9a9137220ac4de540589265012a0bca2f105628f2a0ac2350d9d504e2438344a82327dc41389faa08f052c823540f8c8a1d821a2c257068a0c42a06c83f13ed502e38092dca8132a8c555882d152d501e24484d8a80b095c1885403892a1bac12b831aa797125437b5387a70e2a54551884314dd4e1e9c393cb107e29a29e5c84110862a529dfc081277d4f1e4f789e7108627da9add3c726b54e669e5883f10522a9a9b8d39926e22a9a9e8c65309c94cbe13a8a93874e4cbc47046e781020924127824d15261b9c52653c7a78e4f42a00c9ef106a27e29ffc83714a54ff61268a46945328a441b8a1ea7bb12449ee53fb86de0e129fcc9a9108226da9fbc7950f6a204a82ac1af1351410e03f905527ee052c82153f780fe06240c08f76926b261c49a53f593ce21044fa53f393f220dc4f353f18a86026a9f7c07f03ce114c0b953978b8a079c9cb53ed86ee11541ec878307314e5e03f939681b301fc00e801101ae03642308176a7d7281c4208a10a0ab01fc7bc9055032240da9f4c98f12e54f9e9f38837106629ba9f3caa5108229ca9cdd39b02154f960d581b327be2852550c0810492093c1268aa114a61b9e373849506354f0e1ea878b278525ae4dd88371351239e4b588e6868702041a193c4a7c702041a593e189b20eb418853df80fe17b40d153dd810201fc1bc87c108394f6e4fc883313e94f6607080df14194f5e040835905de020400f801106b21b249eac24305d54f4e07080df15224e0450a53d194ea210c54d53cf92424f364bc8976a7972a544138a9aa79306d4503439d86ee0e729e3c829105629a29e2c6eb06294ea6040807f06f24ea29e1c2790f4a4f06473896b12f54ef61bb83d907314ede9de93b6a77f1b2c177503b829640ea9dec83f1052210c53a8a2f14de1ed436587eaa777115422f8a2f108628da9dcd3b7153220dc53453b7906a210c53953b5946e20d451f53b381d24ec624b81a0a75f03a424481a08347068c1dd81a4a703125c9c053ad8f061fb2445c88b12494eae24584d8917f25e445f53a9890a10529c0c07f01ea4e024afc96b12bd4e9e3f5816f0b95221e070854f0eea02e408688bd110e24d42af53a5923e261c47e53a38f82205a446c88d12020e9a9d0c92111cb25e4472495b931e256a9cfc3a7265e22ea9cec4ab273722fc4bc892092d325ac4b45399908a20b453a539788b605da9cac75907894e4e1e98279021e239c4b588c0a7232a2c54984ed14ed4e3e3c3839aa71b01fc00e801108a603640ba538ba716211441c8a72a71729a441d8a98a7131ed43f482e70fd94e1e5388845152d4e169c2883b104229d29c2ca73105e2ab29c1c14b20a5222644488c2a70317c40d4439786ee0e5a1cdc37707354dfe5148a1f107a288a9bec9d113ae20f44e54f1380b22662759c0811d663c4c1808f30a6f702049bcd1b7059647ea9bbcaa91556209453843f986e20fe29bac83d15514dce34484e4a6e320c453743178f6a205218ac31507720c5a9b7c6af26db020410382b8a6d703b40935369840a099a45bc961116d4d9e2d8813e8fe70de420b874f07890e561bb83948fdf1fcc3a387eea6cb0de43dd841aa6c71e6407685510afd34be1bc84149a5b1e043f844db88e612cc1d3932f123904ae3a387570add048e09583af0245135e26d83ab09ad343e6878d2d104a34ba9b0c16d0ad2172a9afc129033a0f129aec3e303a604a2265c4cb097a0f122bbc7910aed4d6e5558a97106229c29acd359077620629acc7950afe1d5c409535781d2039c2fa852300454d5644e898111f123b64bf88ea90ff21fc47682a6a6a705fc9a8c049010d220e44188f0a69f1c9c2a548df928a237a9a6c5b30ec14d2e4c088eca6930104044534780924d1617d8088a687022498cd31911d94d062db8526a67f14b438a8548a67b1c7c367533b85f20a9a99cc3e9266f1ddc3d5533580360054999c29900ed4cc61f184d892df261c4b7492992fe24a2997c98f12014cb633784fca6570054272532991d625fc44d532780920222992c52d0a914c4624b87b526214c8e44d932192fe229298fc11707894c764bf88c6a637232498cc981114d23764b888dca62f14742a3494d929e253298ac47106e20a8421183f8a627153c2ba53118f2a17b44258816a61f12443e08418a61b0f8c985c1df02494c2623a81b709654c1e1f181e902514c16131867486071b6c1298302a60703b42bf4285852e0a141e253018792108425652ff8c5a199a3cfc78b0f3d) (ReplayFast.packedGroup 6 0x107c219817713b5515603f86170346147c1e683d1079e27f450989c110ce1a6c2a4806b0129514e3d7878d00fe06ac30b81a3289a207424c8081124224744bc898f12ee26343fd86d7062a280436e8a1110ce150c29e8a13285e415450483d10eca1e8c0ba859f0196282a428d44d103a4f744288a05142610943c583d10eca12b4490944f92f225dc3d0544d88e211dc50293dd142d511e40e83c9286e06ac03f809b28724f7c0d185d3137a1e343d7944708ee1ff44cc898d03720f3c4c7899b123a05dc20f84aca88f26f43d7878d00fe06ac0d185d301d206841d5846f091e04944d3943b0ffa0dc4212899b1322261c487814b07f550ee03f80e9034211bc0d185d3137a51443c687af0ffa24743bac98f13190f26a1b8499035601fc0be8475288a50ec40e8617013650bc82a817702ea107c05a80c9019626944d683c90eea4fec9d284aca87706bc0d9943709321f240d5852500fe007c0088081034a20ec41288372876511c04a854313ea274c5518aa702ee05d4035879307d64f7406487ab08ca1de4366824305d9511ea22943b02fa12640d5807f002e147ca179055136e26f44dc81750a7a17a406589ab09f626bc4d68589248a19f427689b4a87706ac31554378356007c00880170a3e50dca1d86110c26026c0d2942f1076209441b89b7137a26e43ca85e907d626bc3d586970d1219f434a877d133e090c4d984fd136a26ac4d2821f09da46b2a1dd437288a50e430e943aa87306aca1c544580fe510c87d817f1fcd510e03f818103123e5aa1dc1ab034a20ec41288371422285c50987950c52150ca1783eb0f561c543a38812a873026c4ce5437835601fc9ef81a30c22184c04d81a5104a26f2a1ac499277226c454b809b012a1e4c3bd87ab07d60fa29f1d3b914e10fa600880170ef61eac28c83e900f14c360c88134a4eb05bc0b88611013626a44cc83e3261a49061dd84d8a3ff29341508a369c6b079c26b48f18f564d6a3ffc1e309ad1bf6422883d14ba1b2c53041a58a4601fc28f8081220247fc7f686fd0ffe06949f19275032249bc2fc93dd24d2511471a814703ba078c0b7943924820b341f980831146251447882a89c6b1ffc934852300fe44042e6943502a638d2a1ac7ff0a46069428f807f22023fb493a819124de49a42fc85cd27ba02048ff89e507e638d293ad269286a1ffc9f181a524ea05bc4ed54358ffe1bf4a1a81a5010247fc03f91011c6649041f98a05091a105293ac7ff00fe44040a994371c6b510c92047ff80fe440493487ff029651348b647ff80fe44047f692690ffe1bf471b8e310136184429f81a324c228244ed85c3141616842c4859f13822834509930307d61d2c3d54e3183b207944ed47ff82fe06448b6861524dd1bf67f68e35010247fc718852500fe147ca1d899d034a511c4d182ff05fa0c0493a944f1336073c9ef81a3137a1be42e985eb0ffe26bc4c68993131e25e448e89050dfa05d4a28899901c20e9c1eb83d313721a5c4cf545180fe03a406481a1134a123c24489a7260226a237ed43b133a069403f944f1336073c0d185eb135e02048ff8fed288e268c18092750a4a147c9ef86fd0df2170c4d692610b1219fc4d5544fa87626740d2807f2202052c8b69269289b187c92b5447a87626740d2807f0102124c18883bf0342511c0d4543b80fe44047f6819124de05fc8b6943b288f1854934543b80fe44047f6819124de05fc8b6817d010247fc291851f288e17e49ee943b134d512e3f385cca8733fb403f9101031606ac71a808123fe38c417e943928770fcc920816f24d150e64e48a59079e136aa1ac1a5286a02048ff8fed14020c0493a85170a023fb4292851f01323ccc2a0850700821bdc9258665287150d60d28a0f0022282427184e50f0a38dc93085a30b4a284c4e083eb0f554f8e0d28fed010247fc03f91010a3e45b40bf814b133a283c4ed809b012a1fe450381bf138201b42a293e3287628041809274a7c70204a1a83148ff3135c22b844313fe28141508a01090e4f8a0d2c07f034a512c3fc89a92373122426c83af03411fe60d291b91fda512c8b6899b00fe068c2e98e35010247fc88085230a3e17c44de85f308ee03d40d0848f0926269c4d183f707e60c0415087f9248226844c6845d131e269448e9300a8970694a2381c924c2069471b89b1133216442ce89af135a03d42a885a50b0214244d5544981ea5102a23d1b9133551062a88580a37301fc8808153288250da0d2c07f220206948dc81532881510e3f39272a37306940be8fed1c6a38c48dc81ab03ae072c0e889bf13ce0f3ca218981114e021c0458047008a136aa22c523005a4d848415443810247fc03f9101113a2324a2180030269510e04182cd288349cc92087e724d146e60d2817d00fe02048b6809b012a46e493a943b287f124c18883bf034150eea1a8fed0a4a147c37b85450cca1404287924b009250e62788087286724ac4b888a8a373025404d916d1fda02048ff801f00221b5c1808315011629344f088a713022274a1d82c105960b348dc924108b61184523823d037e01ac4e341a59fda38d404091ff00fe4404291851f286e0694a1c81cb22da068c04d80950ba617cc07a81a108de123c2448493286649d41808a55148a294c5268a470f5e1ff41f981bf131a271c4c7806b123a)) (q (ReplayFast.packedGroup 6 0x151438c831514024e2c301926d28d647e2a36c67d133951ae1808fe6910f19f40379275079206ac28f88870ff2152c2f88857140d221e28f854514121c649e2884f1402284c2d1938a8cfb01bc93a83c90356148c28f81b7288a17e49ab867d110e26a4538809500da213c2a24887879201bca229357036e49d40d5938d0b4619f44d48a630ff301b404a467d8a3e0f8c42b81290a8a01b42a5406fa4ea0f240d5851f0cfa01bc9c093c90ff2215c2a288870a9547fe2d3938aa3431514443c51901291fe63fc867d079201bc9c093c9091606ac0d284d9106a181c1f2938d14251fe633e83c900de4e049e4848b27ba49d40d5801f002202044e88a5b141e51140d689b113de1fe440284d727c2221a3fcc09527ba296c245801f0022020418a87f909ae221e26c845708a60f8411e8a3723fe295c511821923411fe628f885728e501be33e927507921f240d5807f01021fe424b81a1077e0c4403789d1151629344438a6926f610cc429938b0b2e2a5a443c3c9010219f43fc8497035601fc0d083bf062201bc52693dd14b62a2c4e881a324ea1f242f8842503720f3c04a89ef00ae516c8fa938b247247fc402845d034a295ca1a88871509516e2ca851914ed01be040867d0ff2125c0d5807f03420efc18881a324ea0f243e4806f138e273ca2d883d0be2069404a88052716163428c89cca8b7020424b807f03420efc18889c713964dec219885328874e2c2c789d480df1fe433e927507921f240d581bf037601bc9bd938b0c0e169c2c881a5151e214c533538b810251aa9bdc07f034620140d2843327161c54537406f8102125c03f81a1077e0c44a1b8525003e004428f89a313c2291c04a937309a2151422b845300de1b4411e937b14551fe633e93dd079206ac291807f0a3e02042fa93c9288a510c50789c1141a281404a81bb0b22276c8fa90f70ff20fcc42b945b247119f61e481ab0a4601fc28f867d0be6068ca228a0d141e270450b85910baa496a33ec67d287649d41e481ab0a46147ca3385f9288a510c50789c1012a51b4a39c5190a8951b6040871910d20c545098a010b4e51ae8fa8fe30602497aa33c07f091203d40d0467da4ea0f243e481ab0a4601fc28f93c9034650dc2f980f50cfa509e39488748cfb1e6400b851f034a4d6c478874b0b02143427e867d0a8950964f7882313f54f269e48a69284a27429e4d3c9284e272a9e4c1bf2791511e2f889a8a88706ac03f81a3288a2672a1dc3c90356148c28f81a5086617e4a228a0f1046285a9b9c48b10ae136293ac3c90356026c4d8927528764dcca238998a6e7515ca1d9275079206aca219372a8af06ac03f81a3288a50e2a23c1ab013601fc04081b5287250dc24484d10342115c22183bf01ea26844d38311135e268c2c882a123e9510e1f1935701960492a1dc1ab01360f243e48523133650c62e69458a6af007c00880170a3e03b49ab537387921f2429185c9249d49d61e481ab013626c44d4883d0be250c40df81bd286e26644cd80e9287604921e4c1ab079249d4a23927526e65114a2b81a507921f240d5807f0c2251644f38175271a26a429f854314c629bc9c285e914ce16542c489cb019629929c6c07f1fc605fc87b5275a6e65114a2b81a507921f240d585250102135ca2184d9077a122c242946728d649d4315946d012a150ca30947128de1eac1f487790efa0a4c9c686cd05da11aaa38c81f10662a9aa37caab10422a8aa36c9bd1336207c9c689b90ef61eaa93ad3e109ae020430892750136268c4d3899b08ae114c0b885c3134226944d682a1017241a2a35d445035606b4a2c89990c22026aa33c52326e65114a2b81ab2886136424583bd077606943e4812528ce051ca2c85cf0c2215ac04d87ab28d326e440f89bca8cf4dcca229457035603ec26b83c900fe49d47f2817f21f149d630892750136266aa32c6610da5510ea2b81a507c20f641f283e3078e06ac9f084d726e65114a219463013618ac4dc899f134626644d2878b103e093423f81ad01be0dbc4de83a7133617a448485c3135e253c4d6859712764c4aa31c3e107b20f8c0d5801f00220204308945928c2267c4d189a51336115c22189a1047a269c10c82a1234151860088017012a14fc03c5373a8ae06949b983c90356281ca1c899d0a8628444108833142e284c24583e509b14f86040848727c1515e9b983c90356515ca2fc9a9140e517604d86172889515e9b981ab00fe21b4a2b86170c3a51144ce809528b2276c0bb945b8f92149400f801108ae114c4ff86d126f60a4c11e545980fe052c87c545790d6216440e9373035601fc04d9439137a26e4a2194450f1a120c3d787650c261ff44c68991131e261c4c1890f28ae05dc9d4899b134e10b41fdc371025e0feaa2bc41f0f99514e1b883faa6e70f240d5852500fe147c04093df034617ac9b98617013626f44d789a9091221b443581a1136e26e41df80e9062226644d186f90b2e1b7492f537383564f7c1e487c9034a10cc53a9385103e29bc5389373288f026c4d45373802214f49b9543780fe46e61d783ab034110ce03f91b8879306ac21981a5107620941e493df154e50dc04d89bca86f06ac9ef854313790f2621981a510760f24a1c8a110a862672219c3c9286e06ac03f881d288e185c0d1944d10a2285ca299455095a) (q (ReplayFast.packedGroup 6 0x294c1c2938a8b234dcc1f183e100f10fa603781ab00fe068c39a438580de2a640d5809b01b2181c0d2838528d6275c0da8591142a519c548438590d2150455485a31501036603781ab070a03641f48a7315322ab441889bb034a509c04d45f1a7d226321f4c38503560fa4a1b80d90be206943ce887710961ca404d484b835601fc29181a30a3e17cc07a81a1091e11bc2e99437136226a44de89a7037a06fc3c687b3133626643fe8125132e222ca28479d870a06ac1f4943701b217c40d2851f094e149442d86f90f3a1fe42a589bd13461b7492a47f98a3e468404d479d83562a5453781bf136e274c373d46b013517c640e867d26b503660d583e9286e01fc0d1838500de03642f8809b27e2185c0d286e70cfa1e74553882b15451e76417879c8dcf4e1455245f180de26ec2f883e900fe06ac0d185eb094e50dc1c285250a3e1b9c0d2886110ba1be44dc8999135e268c2cb938a8dcf2074a0c867d8f264cda2f8c385137a0fa40d5807f01d2068424789a70f661e3403789bb08de0ef40d185d3286e04942f881a50ffa184c4c69459131e266c48e94508be320741e4941881b306ac1f4943700fe068c1c2806f14e629d42f889cb01d206841de89a90136185c30881a501b204922f8c1ab07d2129c523807f034617ac53383850a4a147c4d4809b27e214fc37c8a630b2a4e2a253c07f010250fa1f4c38500de06ac291807f0a3e0fa40d284a70cfa29cc5038a75288a17c42fe86110f3251644f381751352036604a93f114de209c53883c901b119f60d2806f0356148c28f867d036651142fe87990dce2ab44ec89bd27e20f24553879d90822aaa373c799035620ac41786e727e2274c55283c915451b9e3cc942f13720f244dd467d8356285c50a882b105e284c508879307924fc4a1744a787d206941c285230a3e17e4a228a0f140e20c450b43e9870a06ac291851f07d24f242fc94570e5251aa1f4c1ab28be01bc0d5807f094e50bc1f4809b0a7e06cc0dc861d141228544ed885d02ee284c3ee85a924b9129e40e806f035601fc33e809b28ae50e482a89bb0c2611d40ba8177089e217405a80cb0192107c4d389b9135a26941e88769094e4c0233ec81d00de06ac03f86170c3a5114a2c9455142a51344ed885d02ea05dc50980b50196032420f8a0b140612b43b484a7a74a4fea1f4c1ab285e51744e0438580de19f41c283e92792212c3fc8a7287d30e14373867d00de06ac03f808127be068c9c09447100a025418a83e9108e1e742538a69148e47fc538479d81020c544e889cf2886271a253c081062a06fc5268a8b28b64e2a1f4d42314e50e1637383850356147c1f493df2342511a1f4c67d094e19f49e486e700de14fc3ce83e90ff34f944eb43e98dce19f49e4853f0f3a06aca308095034a0e143ca83e927d64ce450943e9834a06ac03f81b3035e51144e989bf0c2221040ba89d501b30fa406c479d8cfa4f244e58a0714c651149c685e90b2a299a373c67d0356026ca2389a927be50ba33ec06f035619f49ef86e7013626ec42585f08dcf06ac33e93df00de1b9c42586170e6b511450a46e7835619f49ef83850f2a01bc0d286e7142a4f9ca228aa9137617a41f587ab0ff24e34548877b1502162454446e7834a06ac33e93df070a1e541e486e727d6284a373c6e70cfa0e140d79445271a17a43088735151e21045464735835601fc39a89b913ee1fe40ba8a7f01961624543473590824fe42c987f914f91b9e0d5867d27be1e54037807f14e6281c42594450bd217c41e4938d14ce1844538858b28b229944f380cb02e919f61c281ab28d6026ca23438580de06ac03f8385109221545398a99036e508c9d98a14870b06ac00880170a3e06941c2867d2792511c9c0809b012a150427d80790d021b9c34b942910862744545939128b64912373c51f002e13ec5348a6714c629b430384ed248919f60d593df27e2129ea1789a8870b06ac1c293f127be1e54037899d137651149c685e9079217c42a184a7137117c60d5809b283e18aa253c5430a7a26bc2c989aa870b06943fa81ab070a181c253888724d9129e0d286070c0a06ac03f81b7037a1294421925b24b248e49ab84a7024a05c49d889da894f0faca1b8a12870b06949e293dd0f2a01bc0d580170a3e2a645348a5b149a1ed42f89421094e12941b8809500d61fe402b8a2314ee1b9c1e48a970f1609e4470898f120224341d380dd0cfa4f0c1c285930b3e04945458a8507520eac3c085510ec20c5c2c0867309f919f639a876b0f3a4c5452b93bb24710e1605a827911c6261c47e93c3070a167c52b80d115090f261f5933680df06ac00887c9079249d4037867d28d64ebc534943b27ba17c49e2809500d61fe4a108a23289e0694a1a84e2a89f0f349ee8a5b084a207442784ad152e24843c58765289d50ee33e83c9275e29a40d5927500de51ac54d88250e5206929d7c1ab079249d4037946b00fe50ec42b93af0cfa0f24291851f141e17e4a22546b8a3e15143fc854aa87701bc1f181ab287519f603781ab0cfa51ac1f1943b89b2122ca1d546b835601bc33e81a5107a208c443860724db4e34503488780fe03a421981a1092e29d233ec06f24ea0f243e481ab00fe19f40d180e90342202424494268cfb19f40379275079206ac291851f0102221c2fc946d0ff2) (ReplayFast.packedGroup 6 0x15ae05c88fc894f20e40a380b900de148c2e685cf0ad625dc30a86130bda18446e681a50136129a4bbc523028e173c41c856b0b9a05f405c807f034618840ec81a512ee06a41de8497094d273e34986cc92ef069405c83c30f5623f2486c07f12030ebc1d581a891fb230c0ec88e392d626e2461ca07142a20dc5094839882a051c0378523029e41f482685cd0c3e41e23cec6150b99129e3d59418882b051c03f90f900fe01bc8628523082903660a3806f0a4601fc06c90c50f3a10562e6861f21e9036603780d902a6457206cc523028e20e42e785cd029e02e4008801d0c2a18840d280d902a63f74708923d20ea06442b5896b133a26e40ea87ab07be03520edc48f0829036641c8147029e054c29185cd03d6076431081a50c2a173c05c8011003a3f74708923d20ea064406a856b140e285441b8a1307be1eaa05cc52301b2076c0f781e30b9a02e4253879d1073054c91d479d80fe43e2253c0b9275203640ed81d703d2078c0f7806f0a3e02044f789f9137e276c4f280df06e211ec25381a5097e1e7442b885313ee1e2c3b283d70b4e1e8c4b9897d131e253c48088c3074e043c1248057062202644f08545049a094c4ee868713e51e764ed89ef0a4601fc28f80810bf227ec2ec923d21f60fcc8fc44a793f220743fc942507ca0d1624584d2817303640ed81ef0a46078c2e681e90022007426384c1034a0d14a0089bf13ee0e143bd877d01ae27ac4f180b920f90e163c987aa868b0d1406c81db03de148c0f185cd03ae07a403f80110102007487c91f7029e41f406a838d08a246cc1658a2d025e27fa1a2c0d903b607bc29181e30b9a075c0f480110a3e00749ee843f0bf2035403f8fe521f2498c83e8191029e276a0edc0d900fe02041c281a50f3a26ec25381e703b60d144cd899d098212dc41c89a706f24f7420e89bd0e9e1d1c40f87ab137120e603f812f21e9129e4dd879d070a069406c852300fe0044040801d1362212c411883907ca26f44db93dd09164f144d384d31346238c2e6899b21f247dc0a782a1094e41f44d081d308a20352471c08108ae268415091f291270fcc0a989e48e6b1cd450048878102504a42dc97111251e7628f879d0a8e152c4dd8385034a1a54425c9b9106a26c23fcd40113ed1e7606c86190c3e076c03f8fe521f2498c0c8899c8b230c5450044338e1e0c521f4c3e913ca10ac4ef43e9885a10dc516438581b2131c9d48525010226ec4d38345086607344ce8591084e10ac4d289a105d60bbc11c86cd10d226e41f483848b23267426383450a4601fc28f90f11fba0fa40c889b9247a214c2fc44339376148c2e6899b085a48ea1f4c7650f16131c1a289b12752269c3d8881d00de0204097899b03be26642d383d70f4625d44bb898712f226144a587cd0c160fcc0c88fcc870b26ec292807f010243c4213842b134a268417582ef04721c743664345a752269c03f81e703b6266c4ce842d025e43c206cc5250a3e02041c283e9068a10cc43680d9062a121c22dc31104c61bca06cc06f1f5a02048a885250a3e1be406c443387d201bc040915100fe43140d2843309ae4f8422d84d9090a129e4ce89a3134e04bc150899b08ae268222dc38507d20d141f2946913750d169ee848b27be0d144ce43e9870a026c1f4848b10b213641f183e128c10fa61c293f1013601bc7d6808122a201fc86285250a3e0fa40c891670c2e06949f086f922d60c0452a8a531042293a1f4c09b070a01bc1f4861122c90fa604d83850a7e4fc4037807f0346284450a8a17141220840d2886b1426458c2d4859f0b262704505936314190e160378fad0102454403f90c5070a026c1f484430346459c0c88a15141e285c41181a50ff21c6418a916b060228021f4c385012a026c28f9473012a026c00880170a8216421c2c06f1f5a01fc86283850322459c22193dd09160d16037808122a201fc862801f0022269c1f9812f22ba266c22b845313420a8416589a3227e0d1411e438580de3eb4040915100fe26740d18433094e110c40280d993460c048b5406f80de0e144dd83e901b206ac22d884b09ad0fa61f4838501b206ac42d879d1097212c1c280d90356147c42688630886152ca2b485b909601bc291943113f1212e1c2806f13760fa41c280d9035621943cec43313391cd64ff82a114090fa61c280d900de06ac008801d288a1cd41f481b1035a51644dd89b11332184c2e083e309ae136422a83bb01b6049239ad445070a036403787350356110c4dd845b109a135a39ac38501b201bc9cb89ba87d3266c1c2c0d90356026c1c283e9272e4fc443281a509ae4f8439a94450c22518ca2c84d90cfa27d424594108e6b0e1406c81ab07d2219426b844508b24f84219939700fe02044ed8a0113fe2814150814b21c50fa61c280d9035601fc1f481a3288a283c39a8863034a1814303925a8e6b06ac3fc43e987d21fe2221c5230a3e17e4a3385f287d3025404d85230022005c28f88630a8210cc2c885f8870b06ac04d84430e6a0e141f480d9093201bc0d585230a3e4e3450a946726f617ca39ac44307d206ac04d80d90a4a147c9f8861709ae4f84a3193ab0df1110e1f481ab013603640378081062a294c39a93f10c2e184455284d728b2518c4fc84d908ae110c2458a3f14c22ab415086dd23f91cd60378081062a)))) (q (q (ReplayFast.packedGroup 6 0x1b8aa22c30705e1510e01c8240a877012ca1d544189760c2c1b4543f8a0213bc94285710ae650e4944543b809a0f12543c081150d4cbe53a805d07a64cbaa1cc5330b5618542fa54358052040c02e543180ba226648d889880fb0a6403dc07b001e01f29fdc61d0a9525be0218a748e87010c9fd4247874e1d0c4b78902847f091c00a823ea85316b43b0429b85360f12a13c15902a64322a12c883119d242e1d38927121523264c088c8a27f1adc89f54238d4e1a943178674a83f45cc0a59108a827224444ec98111395006021802727f70414281805ca7f300f4272530f86f24c3a9f5c5ab0b952a660408a98a7d3054c89653c389124f0c0d3441986f2123c20c53e782b2054c86640dd8c2e03729f1c79928814f861bc8418a7870ebc26845818f321602463c8c7017a25fc45853b98d721d829d9c1f703e60f8c26953b18aa21d829d7c74b0fd54eae32d84e8a74b1ad437c53a38bfe07129c8c51710a133fe0748816969f33fc2a1853d169d33fe5a9853f19fd4e363018105038522ce4c088b2a70b144c3485381877613429bdc5670ac249b29aec0e926b94dde2b09274a6eb1e64a2453738e2a151299cc5f30f3203d42c048b592e222d24a5d3cd129524e64bc8938a66f1adc29353158d724c0635b8760a5ff070496bc8c712fe23523cec5ab0f3949d6293926d8d661ac43b051ff894207128fec2ef162947e61778bfea34301fc293516b82da172a8a8c61f0a8d44fe10682be942f186c50b4811902217e2826c8050df13c4e3c087609d671eec20b4e238c0604140e34e1f840e08f26e6c56901ad2aae28a88509547185c2a5491792c2245a46dc96111b523ae475897f11ed2a6635a8526952316ac2fc4a8d8b5620145464a8f8b562a3630985f895171e043f54a8980fe02ac9b34a878d6a0afa542c7990f2a17f2540c7990f2a17ca53ac02700bd23364b088cc94e7081c1794a17900a17e24c7c03700f1263616e82070481133625f84cd078924961be837b004523ee337850909f923c64a288fa914b4b5c30092d090a300ec2b484e290731abc293481780ee01d41f381248f9f00dc27247ab849e4bfa2fdc03d09cd17de2fd851b0bed1ba628e85210be91b9637486e50a4d1a56078857e8b231e5424893a28ad71e5440b44b58156008a20ac7af0f1a208436e87fa87230ddc06483dd0731076e03f808106f2076a06ec7190a95036605c806f0a46004400e814701b2105441c80dd0712119c06a93dd023604741f59165286e025425385cd034a1a544ce40dd81b2107c05c806f010203741c8881d096a15ac5038a15289a284c258891d131e26343d5886710a2284450b878d0f5e1fec36b86dd0b211eae1c880b901ba15ac0378839028e148c28f85cd22ca07d40fb8fe501f6046404c8f2b004e010404388a512fe223c02e85010d231ca42a2456b896a0e4406e8839082a03640a380b900de148c28f812f0d2a17348b281f503ee046404c856b0bf21a422b5c5250a3e02049ee846908ce297c1c6884f05da1b343478544896b0e4406e841501721e6c3d584b5140e04bc34a856b14b11eae1c880dd082a02e450a812f0d2a29842b5d3dd10e512d61c8881d01b2107c03783d1096a2494493898b0eca15aa34ac06f0d2a3eb48b281910c26459a34ac61b0c421a467f2819124c515ae1c8881d01b2107c3e7439181ba105405c81a50722230c09784a727ba2964530883714bd129e9bb8a8514e6207c53a4391907203640a38011003a1e4c3d583910ef6036a06ec83901b2051c05c806f094e45942b58695072203741de88f10d222a040d2469191e2020406c88390172051c03784a722ca15ac34a838d01ba123c23482ed092e124c43a81d50d2123c604080d9107202e40a3806f094e45942b58695071a0374247846905da1c7405c80d9028e037441c806f094e45942b58695092e0ef41c8817d11e12a1641588371559037606c88390172051c03784a722ca15ac34a839102fa03740d2838512ed2a063d58a6da7ce29c4554883b154529a62b2876093c709349c940dd8a4a020406c88390172051c03784a722ca15ac34a838d01ba11a417689e311fb194c36646918172149400880170a3e1be4366887110ea0764347869100ea268c4d5899f1e263aca06ec0b9028e036441c806f094e45942b5869500fe4f740d483c3072205f406e88f1834a0e1447e88f081bb02e40a380d9107201bc25391650ad61a54040807f088e06a408983bf062203741c6881d00de02047f28e2323ee387c8d982cb145e271451583cf14af0bf426d469580fe004400e846701aa123c08981a88ad701bc2539165107203640a380b900fe02040ce856b0e9a1d1c1c8841d08cd15ae03784a722ca066c0ce883901b2051c05c8011010200742b581d103b203541c686950bda069443c887327ba11a417689e38e46493a34ac011003a20e40a380d506ee1e4c1e287ab0172007c00b851f01021a5404c87290a8a21d434d868313c51a5600f8011002e020414380790d2a1a0c43a89e384ce201418a456b80de129c8b2856b0f261eac30d89e3249d29560438a0b80ba280e452897f111d278e28f87290a9515ae253817d0ad525de47e85ec8ad701bc8b280b901023f948fb856b034a186c43c8873278a20149338301134515ae05c856b0bdb4f8c9dc9375152d) (q (ReplayFast.packedGroup 6 0x531635482e5298953ae9b39104a87f49dc79b80430a02009c94592870ca64a14a2e90850206017444793211252021c277817d0ae215cca1f9289251a1854a3e94cd0dd248dca719200a97749dc79b8043004e38e471d866129d65174946908529764a149a48103141553c642d805ca9df064404354ed85820b2c36786af240153ae354803d0cc213a4a2a85610e161b343ea86490ec153a644188b8a9cf25042ef4a75a51629d4a58851714e94c7e16f931ea6474c8c99354e58d5e538e16d94a6a93f00dca4f54e18fb61b32a6ec04f11f5534e28586610f9d4ca601781ff01064ca499d54b18ca61f3aa4ec2f729a6229c44e934b293a020aa51c89b01054ede1ed83989e271424329852709fa13ec27086cd0cda15443dc8f1294eb3cdc9db928b14ea0b6c91b82df237a537493b94a3028e009c041889b263a52c47f854dda946051c0138083113e216c13894cb12dd513637f87c90d994ede9db920114ea3cdc01394a3028e4a2c7f894d901064a3444d9321289a0bac01e866129a31424272544d8d521c44a68944ca76f5374946920124ee4edc7f854df807a536e33084e8a76f4a2c3548f37004e528c0a3808311364c84494932729a64edc17a92370e22537c29992890322536c94354df9e6e010c37b8665299613c2a6ed201028e528c79b94d91fe1536e0b19104a9b3009ca6694d7a646020aa6ac4910f82206aa07c651281d534e17b9326a9a30bd49a454cf908e1fb2a66c3012691529628e86ce94eb3fc4a5181471e6e009c53a9201294a020c44d931d296352c494354a5a51629d4900931f237a3cdc01394a3028e49dc02194a5246e09c4041889f10b6017ca65c5032509529694586af294d29d69458f37004e528c0a38a75237a07fca52923704e2020c45188f11106194c99d928d0d521b3c37f833705ee3fc2a52ca75237a07fc79b80272946051c94594a50d52532c94654a5a516533494687112949533653a91bd03fe3cdc01394a3028e532e7f8830101064ca41534a75a516528c01e866109d21394280928514ea3fc2a64c5510afd29d679b8027028e0104041889f10b629d402e8269020608fc0699084a98f1aa4a62c7110d9d52ce354870b0d9d4c7e01e866109d21abc10394b5048a09041ed94b2823f047c98f54b1828e4a2c0b68163210a4414051930d2961530e39094c18caa1b3aa5fc2d1294e48daa5ec2070579528ea519286a9770bd41808961240152e624693e0a96f250c49654b58cba1b4c3c084e8a967034c1cc54ab8f021fb2a51d28b058252b4a5191bd05a252ac91b54b1a51252be2d5852f12fd52b671c8e3b0d5e1ab43559201059646f401e94550cc21d842b084e8a9570b04a5354a99252223aa53c721294b194c36754a3807a1984a50c6d30b8e13a2a4fc50b009e01d2a4ec005054d526e40285f2a9331f1420c5497878a525607780f30045524e9908086a92323344558086a91f028c09a548d914e021aa45c01900e9522633784f8a90f0a8c04454858a664d02a41c55d09d152060278022a87f50fc2849276a8ff223c49484eea8fb01049a2464984121922a3dc7570b0151e618082a6a8ef19942b884f4a8eb081401154739226265aa38c03b09d1198e0af93368c9f193c3318760a8df16dc4bc546d806e51a6027850b00ed518e0518138a8bf02ac09f545d807615a4274545b8a122142a26c5310cde1bda9dbcf3727070104043411b8226046c1e2535f8a6213ea324c64926b319ac31d53378156035a543c5ad0b5e193c3b04a738d6a2a1c53982baa65f0bdc154531383224c340038086852b008406a428385060a541e24eb38082226c546d3210111285e013932e930f03a49af4985903a4eda4c0c81d0709037629980dc92ff020441c49798a66285a408c533102125c6a38946e8f571e3c3d54957829e4e0a3c8c79526b119a63c786688ccf1e3c33343ff86e20ffa2bac7910ae925563c893128f471e2c3d147a78f161e9a3d0c78b0f411e963c587a48ffb1e343fe48018f1a20023fdc78d0ff50ff61b883fc87070dbc1c1494f86f23aca4a2c081266d23ee29888fa924f14cc5464913924e244a474c92711d1234e49388d2918b249c462490392f2240a48dc97912ad221648d888491e7246c47948d192362342457c91b115d00364c0800c9277253c49d4933929e24ca49fc987130924ae4c38954921f261c4874919928a2462440c971110124264b8892a90f725fc43d490792fe24fa1d3c909074d241648383a6920724141d3487d92060e9a006c87d00192216442800c91032204006487b90f60032a16c07f03450f263c983c8882b120420a536f86c250b234ac5590d290c5e3ca8316a6cf01fc9b3414180fe050209ec07f0279050e03f8142828b01fc0a242bd81020af215bc081056d204e3ca8812883b0de420e441b86f2106a40dc795103520563ca8814882f0de420b42bb81020aea15fc081057d0ae604082b8827f01fc09f48198f2a2062059c37d01650e661bb8398a60b1e5c98246758f2e19d2107c37b041d4c0e3cc93028afb1e642be45858f3216122bfc7990afd160e3cc8582a27f020489f447588ea51324b0c2df26dd250e4b08942a8b30b5c9b65457851a0902a2ac03d0ace198c27454518a62149aa14c5af2851513e28d85ca92c725144b154498c8e195c3b054478fee) (ReplayFast.packedGroup 6 0x1c7c2a255b58b5656ce2998526a8af00f4103865b28ad2216442892eab631eec15e55af892e206aad6c51d0dd31ba42f98497102923fe47388fe96bb2d74a2f55ab891e253aad4c5210d9d569e0b185b10b95569629085caab47184ca4d5535805254d2534c56d14d156862d88142a93714cca4d5493a926223a0afc15f0332517aacfc7930d3d547636a86cf0f6e5472acec65b28b9566e329945cab330a34172836aab2f194ca5955958fb618842e685210d994eae01e93aaab271ab435585672b2315843b0558f820602f2a46c0a3291956363ed85c8ab170cdc0459589a64223da319c6330c5e008c27f84fd0a5e1a52ac3c6130b99561629784fcab07006403c55818b6e069a944d2890a4d55fe35486f8aafb138c27d957b8ac215faab8c7872ae14a2e281928aaaf316d435c8526aaef16d42d9940eaaeb16d42935573915e54eaab8c239072d54fe082953ea963145ca58556f900a1bcaab6c57b102d55ae17d808aaad30bdc15254858d6a5212ab3c2f7054d55961f682aaaac70c04993510582fe01240519104aac3229c4648134aabf1fdc5c9555d8b9a172c3c087b70ec11f06051893689231f04248881496d705f409a4b5d891e050a276cb5d16ca13b45b5555b8aa215baaacc5270b7616e4a07555780520104a9a888f2aab4c84aa254e79192539a67fccff00e9554e0bf9382aaa34a34045553f8082553aa99c65b04855236024817f001a52327f8c50b10a138e671c8ff0aa4f00cc2b4945d01ae036c3c3811d072d532e07a858285370a1c14d54ad87ba0e62a48c20705be09022acc5590b0151fe1928c98a51f059c0558142a5171d0c021857328fd4a260a187c3082d4a1e2d585c8a50b02b493bc5790ab548de2d58526a40308bc0114937830204d22bac03d0b7616e432784e88a9f153c2ba855f126a24da71cce39250d46f6a8f8526a2df12443e08416a20b524409a5085823a50ea79bc90b127938ee180950f2632022a71cd5271c7245bc0aa9085295a214271cd28b299649dca56952722de38e471d94eb10a254fc8de9085250a040479b80370f9e138c325865d0ac250a4a8f87610faa4414a9988b5113e236404182c105960b443689201246e1c944bf928f0a5e181c94495438312070a882ce3b1c724a2ca568f370f9e197401b84e30ac2547c325942910a24214a93916f299649dca9f9285020253ac8de954f251214bc293897f00fe550c9009105116207fc051887aaa9f0624301954daa7653f60e1928d91b622aa79bd4ad299649dc945953f29d646f479b94fd25194cde0b39336aa97014c1e25549812e551e0918aaeaa8b05fc0435543802201fc27191050aba550605180bcaa770624043553390a24214a93916f000e010479b803709c64a142ae81010179532ea568851210a4a2ca93916f29623cdc04b80ff299654160918abaa977081c16b8240a95b52b4a5d55038d52521603f9484a95b540ca93916f295a052c0aa9105210a16c4055953b28bd540e0a394aca9e705fc04254ada5161404a93916f0a1654fc9428f37020a010402e8891111e22749908083010e5414a56817f03124414944807f0a5e149aa62c20d0c7552eea5d927725161404a93916f298a42140aa85171e6e025c09180ff155d53160248e391c7615a4a2e94f30c96197445494291212173c27787d50ae2540c3b054bf8cc25312a5dc14724ee4a2c280953f0a2e54cca5d8891237a227404182c1295a52faa9fc02d005e42148de953d8cc25172a9dc50b007615a406b80db01d20f740945539820a54de020805caa67145ca9980271e6d54d607f805caa67549c8b785171e6e1d0c94254f3aa4e45bca82808702fa05fca79553185720af412b848d06314cb6298932caa5f0bdc04440b783fe0b0c11080b7110151463549450aa5b22dc450552b8efa54a61ef8384aa4f4a2c4ae9527296101f6046807caa4f145c4ae55258322022a115c07f015603541158022aa4703543c480d6aa4318842e6551f8d5a54763558760aa37035406b95198f120e5aa8bc78707395456051814f2619544e11e82410cbe0e62a88c4f105ea199437b550f859651e2a86c07f0b62149aa85c57309dd51e60ff9478aa0f50a43b086ad0a4d54061dd831692bb25749434a758b76104c0a1495d9fe2257479b8027251629d4a8091bd2a0e4a3691b827100822144329908509ca003c47d9285251a040ca84d47d1406016aa83d28b29fa3cdaa82c5ab0b624a24a779104a9fb1c8402080271c7238ec4288653210a1394270800f002a15842b388fb250a4a3408194fd1152216c02d82690d4219b43b086ad0faa1b32a81c0ad0ab554064ae94eb251553b60108240a9d719849fc4a759fe2257479b928b24ee532ca7592372a0246f4138896f111e4c84a3e928d0e1629d2a75d28b1e6e49dca659503237a4a2c3908f3714eb4a2c020802714ea214432984e5210a53b4009928502060174448888f113a4c840418087029e05f4a7555038e42195414682e52986531436a86a10d4e08fc35587e10cea0f7c12f9443a8860e62a80d4bb251550ce2789433264d2576284895ca9ff16bc2d893e0a9fb53349a4920105ea53ee35782db057153e6325865d09ba50a42e794f78d82149aa1fc5b90ec12576a1f8ff08c7f2574495863ea9eb053ca4754f3a8be4412a18d431125d))) (q (ReplayFast.packedGroup 6 0x276a258c07f01023e7c81f90e9219605544cd809121ee0c440eec2f713c10726b6283dd00fe02040ee844908ba07247cf90e90962049409190cb02ea0eec1df80e92dae44940c48735133a024418844b1810201fc0ee81c921d211740a396c52da61cb487b82c72d8d077603f95c083935b141ee80812da2506c0e4812507760efc188871b0635072622e844908a6118420f8147003e004400b801d035607840ee81c9134e267423d89bb13525b1c42987b1107a183c4a489512856222c1fc82c709615b667f187272039506eb68845d0892114c23081472d8a0f741bf96d903c207744d3801f0022005c040801d137626a4b6389a310a6506c150883d23ea1cbc91356d9828e03ec03f8081024a05d407496d7231e1cd483692211fa600b40519313116202eab6bc61126ad5b4622e844908a61184b6283dd0a4a01fc36896d3024a048c0ba96d101d25b5c048946b0c225b648c7d18f1f66060480d518f832205fc8c756d981021cd491156d78a3e5b5628c8548ada7147c0f081dd0a955b46040812502460eec1df831106360244992807106d557060b981e12b8205e2b67c1cb12f15b1603f96c5222d5b363f386d091c70e1447156cb82fa0644855861526ae07dc0468126ad93022c0448009025e0a92b62c08106fe03ec80696c521395b1e4d081dd13bd512e291861502de512ab62c02d0146053c05d88b1116e4c744508083058253d409c92cb242a4b1c0bf83ed07e60b1c8c18e39249a130c3f39614ad870b1ca4e55c18192148c1ee816f073257043c485c8ad8327dc4f8876713ce27e44f28471279d214e4d88022868b0f944298344a6ab0ce49aa808288af115c26b55898116562419c56bf806a0e1c147823cad7b07fc99d55d58b625752b5dc7e50ec15ad62d5852b2d695ace2d881692d650cee13882d106755ae698785f6ad6f09c419b40a5814a037c09a56b58c2217e2b59c40702815ac60ff82aaad5f09c402d56ada8fa0becb55d589066d5aa69469382ad4f0f9c14e548f8c32151a47cc149291d0e561ee839490ff07fc19b887f11f15a961f982aa92cb00d4a5d48f391e62592b51c5290a1e013c27e56a1856e00840a1569faa7618143fb81891156250c2f0569d828a008415b569b919e5a6644182aaad2f02bc0cb813ead2b0f6c1ca5693871a08f2b48c2dd26d959ee13f82050479197e17486af2cf5193632f864d0ec15a3e01b84e6ad1b0f740688126818f0dec49280c7006e4daa22cc4590fdd5a2e20382baad1314342a285e929115a1e38f8548ad0b1f9c30f816f0da6173432f864d28515a0e16f94bcaa23012499089292a220222ab9d5e9009255cc497568182b2020ab3fc5170f9d59f628384e0abeb24a499080492bce021c2b895f4acf7081c20382bcacf3010c27856778c22151ab3ac4a90c0e071ab39c64b0cba50a42e45671840e0adab37c6550da959b628384e2acd703b440b566981261532b33c0b10ab5599630b87230a89598e36996618f0215bab2fc7dd0da956362d586132b190e862d5897e82230f4c02c95ca81cb03944aa410982220e84084554b80a2552ab2ec8110ce9596e3968544acb30e041678bfaacaf1cb4353565582b605548bb565382a64c4ab28d3c10f4952262989488ac9f0f8c26a564d81da1602b25c3bb075604a2b24c4fb0a7214bc31456478086542ab22cae115aa162c56b564395c2166c56c5641802613a2b1fc35709ad58f60108242ac7700dc274563983224e0ab1bc15b2c6b0b5404156338b821e043f45631892e2062ac2c36327e1033e2c095850afd031e06780c7004558be327962d807a13a2a49c0412926017ab15c2cd21d958a616682d323f558861bc83772c4158560b7846881d70344b0a40e781d6039c01156278a2e138a505c16d0ad200ec06d430f8082282c044430d861a0c3c1e2562582de588e3ef85d0ac4305bc26387df08cd587e323866b298958760c888cca6274c749909312abef1c34adf5525aa4a57dc45380032c37227404148cd805a2332b0cc0f10045585e1bd820d28512336a7a814f119a228404156158f120e6ab09d611247e0b548db561185a60b448e2560f96362c642c78b1e810b0104042560d8f5e21243e6893f1321575e2398325049a575ab05c77512915826192824d09b5581e9e68966ac0b50ac4c156038f2e1e5437956018082017aaffc05109f957f601c80d4abf7015449255f9814657dea92930da6364c3238cc52d0e321512afac17d0be957ce26381f4abe3012427855ef8bfe070aaf6c1432b5604faaf5c16326cd57a62b995e7809213baaf2c52b2bc716dc0cc85f4abc31abc15e55df8a52151aaeec14300420af2aedc04309dd576607f8149014602f445893212aa5575e1e695ccabab101c0a155d3849e09daae8c7670f3d2316087860d118a2542317c20909162054269834b06c60d7437b862f0481573e2db814084bb008c492825d0789573613c93a1a74212caae5c0df036a043a3dbc7b70f72149a240c4810ff5572617c82a8ab8f187c2a555c58f66514a9f0c48527c121263d787fa8dd7212424a86eb062d4d963c187bb27c24d941d5848d12c20e5aae1c82508ee12ba372c6e510291e8e2cd87a2ab831e0c1c853cf906e0f443d193cf095d56fe35486d0ab7b1ed42b555bb8a52143427084e30cee56e600784fcab6f) (q (ReplayFast.packedGroup 6 0x295a1c4c4b100fe046c4cd89a108ba441c1bf84990a9e26b448088a31142246446d83890879240603f8011010600bc86e94db224d153e3c480d327790e263e483d90932266c22e805d133201fc7cf85230aba1dbc2e485ff27de079c05a90cb038a037c0c491250a9e184c4d78e35225617a41ac89710efa0e1208dc07f0236448c08d8081243e506c0a99291071a476c16583890022017400e81472a4601fcb6494191342117c228890103f60e1431192c6ad934634a0cc14b2245292e5259107029645c2525c15302b2432a08dca4b0ad2046a480c9a9137626844dc8765088e4f3c23889a683e310fc9d4411b94961e2402e807f02364c440f893ed277a114426180d9058e26820f8c07f2622051c0fd81f10b821854310817d12020e14a0c814f12ee44aaa0cc9772161292e0a3805d0a4601fc008801d01ae173c3c193ed14964c46988814b029e4142988d03f02aa432a525c1470a46173c2e5801d0022035c03f81f10c2a18849888901070a292c0a794192255292ea0c90b0823701fc040906d029e43a202ec05d0236020490a49498a4a1f7639281c98fba1b4208dc1c900ba252406483770a46147cb6d8a4b13365b2416582cd058e5b4c08c96cb03d207ac04c89db13ce27bcae08a850bf24f744f282a113c20d1c1a7849513ba27d408d83cd108a0924984892111ca09d2b64c1c901925b6c52589df129201744cd96dd2d92026c04b89f906820d6c1ab835300ae27844fa89e713ba20ecaeb56dd80ba5b6c52581c90192266c0f5852301a2172c96356db80ba01fc88b56c785960b3486e838d220d292e4a481c902a6292c16596d32d8e4a44b6bc38d23b55b4e8b8838d228d5b1e29181c9019203442e581eb03aa1854ae0899c9497054c4a4805d039203240688523258e172c2e78a4b283a0e348b881eb03aa269c097899c949725240e480c901a20f7429185cb0b9e1e0ca0e83970fbe115422f8385145a04bc4ff931103aa505c8ca49499292017403f814b222d25260e480d1002201740d580c91336025c0e8c06d09c504c64f0852500fe147c0408f9f21d20c04150912913be0d6c37c405d83920324068807f1292017409881a31496448a098c07f00ba072406480d120aa448a02ed6d72d8e25240e480c901a203ec28f808102a65b4c08c905503aa07447af90192522487c2a3802700820e3428091db00ba07fc1658891134200342238131134d5b4e03f96d2adaf5b1c4a481c90192034403f96cb2da7068c525918cad97072406481d113355b1e4a480e90392032406883dd00fe06ac0d181a10252124c2448a4b029627844f396cb2d8e4062b65c0811336024403591f5064a2772b63c2f7133602440374a4b8a4618442e54949ad96252452596c7039203240a5873513b6463c3089018ad97252452596c70392032406885230102455cb65815322e246341c686110b9e451c8c7845f2da30b2c4ff56cb9292292cb6381c90192276c8c7861123195b26040915703920324b6456c78392032406885230b965b1c8c656c9a83a27941f99171071a117c8a382cb13bd5b1e29185cb0e6a4062525c1c901920344291807f1496172c8914a4b80fe3e7c4a490cb010243a40e480c91496441c16681591336276c4ef8189224a185c895963f094a279a525c07f2246020403f90e903920e3486e82cb1292432c7cf80c901a2148c30885cf224a117c0c489fe9293072406480d100fe415489181c901a2032482a894914955b160408fd303224882ae0c2cb059a57041c68ff303224a4aae0cfc103224772525c1c9019202044cd8a4b02a64dae948921f071a4d5e16591daa0ab148c30f85ca9497266c4d0899d02a604bc9488447134d25260e480c901a2148c0f585cb203207240498523019203440f585cb24b2072429180c901a207ac2e58081243e0bdc07d81c90232148c06480d103d6172c25881e907ba147c1638f5f004e01044a4805b00ba09c428091db0a8a1ca4adb838d07260e1497387ef0bd92526448888f113a4d2c99096c9010512c603f912283930f7403f80812d8a12c44a48f9f21d257040e4808f03d6024c9b5812726ae43dc1dd83bf224a0bdc1888a4b1402175c52641c9ab8201fc4a484b103925b1482a9122ab8312c4b6283dd0a3e03a40ea81d12d96049a4a4c4b103925b1407d837f010225247c38fd3005a028c0a780bb116e22844cd809301060b1c7f1494989620724b6283dd12920eec093808f2d8e187cae056c7ad8a12c4047851f2d95252625896c507ba147c4a48127011e5b1c0ea96cb8a2a151ab63d6c509620f744a48127011e072482a95c19336506e0a790a8a0ab148c30f85cd27da07da4a4c4b103925b1404083bf01d24154188941b13b625244f0819103d64d5c92d82f72441506e0748081029e41b483d90a905ee5b5c50081912155415607484b103925b141ee80931292053c0a990872152130cb65899c929307244cd44b183925b141ee80fb06fe049409183bb077e03a425889490122415439a9051029e266a82ad6c502460dfc07d81c907ba04941dd83bf01d212c44a480910a4a3e1c7d9814f20aa276c9f6918f26ae185c80e84d50e4e0b9c368494992a20204188894892a302048ab87351fa525264a48f871fc600b4051814f058e02eca96808292931cd48289163029e077239ac14b02fe) (ReplayFast.packedGroup 6 0x27823d2c3c712aa020c45188df06fe089c31e88830606149404086d30f4a543c91147a586fe020c45188df0442089c1e389df12aa28fc02e89c508a628bc48f84710f62107c18187a5147a0dfc04188a311be088411383c713be255451f805d138a0f4c3e6863d042200441ef88e307351e963b683d311361e6c3d293cf134625cc0d5817f037e4c4c3ba89ff146e20049ef8a408f9b114c517891f0f621db420f877d147a1e9441b8975127e1f321e3c08306fe228c46f8227078e08444ef863d002226ac471839c935718f4008878909d1268e4518883113601fc04090e928f2268a4d3c3df0efa0e5a4d1c07f225218f41348011147a1d9c3d2897312b61eac51c896b0cfe13921e3c0850106228c46f837f044e18f411082690422220c44d83030a4a01fc28f808105e20bac1a0835b0d9a1e0c1cb83df078e43a4a3c91290dee25ae292807f0a3e1a9c33785012a2244421e3c2110a4a020417880850106228c46f837f044e18f4175835b0d9a1e0c1ce839707be0f1c3e4834106ae088444d891911060c0c02e8011262625ac7028e03240610ec1f888e3133d091e1238041008a4e7c0864247910202940538246933f4c744df89e113ee09343b387a512e60294446496b84221e0c1cb83df073a1f24181805d06fe1494008851f003a51e448b929725261be440588050fda4a649c385c50b82035a1c4c3f301065a64451430380fe3e7c02e8011003a0c0c0a3814f1f0e373480c430386063f0401780811fa607fc1c4837f0106228c44f88df044e18f44b58f8728ba40624b5c63d116a01fc7cf837f0022028ca4180c086070e2403f8f9f0a4a0c0c7f9838d1f0e053c4aa901d0cc20ba4369495588c2117c4ef491f88ba11245164303a03a01fc7cf80811fa60fcc0a9838906fe004433083030f92507448b89e5005a3e1c471c0d309d10c0e33085250da6238c02e8011002e08c4181807891c70e240408fd300fe3e7c04285251d76009c47180991fc6407448f87c912aa3fcc0a983f30106228c44195c9203e1c3c36882390d9925562928387071e0ba40e486d120420e142a1893da76a28f248fd01d1d76009c1c480811fa601fc7cf837f122e3fcc1c682e91f0e28fc0a7846113bd072629287230391245e0a983f3010610ec486c9171141238e1c4807f1f3e0dfc4868f87071a3fcc0a9901d05ca277c06988e2921b3aec013807f1f3e053c0518083113e22d4060855d203a238e00894da871302047e9807f1f3e021402e852505820b3416382cb1fe63f8c80e8fc1071a3e1c0a783891d76403404996d91f661b4407f8461137d0e2600f801105160cf633082408607145480641f9a7ea27da08dc71b2b8d02160fc805d010202146b88fd31aea046c7f982cd07e626844d3835511c6267a08dc081010a3f4c08d899b00ba266420f845d13420b1c16583891f81021608d899b00ba149404080850606107c22e846108a611244d089bb1352269c3d8847107f2243c48f833d05a20cac91191a5133e242e11a86d2867b26641e784ad0956209441e81ab285e26f49ef89b08607021408d899b00ba26640fc837f0a4a004400b808124060cf424c81f10a9e269c4d683f1121a0b041aa8073133e3c641e98059004e010404188a311362464990931d12524c4c21e80a50f920c0c17582ef23ea08e49a288f58d9a13ce3859224860726ac0408e031c0a0c7419f8359134626dc1268903121623d449e830312aa26d427989af09ee483a486c5250102268416a82d3234a47d4480d4c324450cf60428081240626a419e89a10862108c4dd941d134d0cf602e89a9010a02049018e031c0a0cf417a8355133e238c19289a723ea10941b489bb0d96488a1aac52501020f6c11882eb05e20e5c1aa87870f061b3219ec2c1010a046c02e8011002e02044d1887b1e3201cc118833d05d521ee0138eb3010512c60998086810b017408d899b0962268422e8085046207e443d8011002e01cc79c80270106226c990934905ee48e4172929491c726641e9807f01024f749d4941d03b634bc24689bd135226eca17899d1346209406f960890f70174291807f01020fcc4d393dd275250740ed8d2f091a26f44d489bb285e26744d1878d120220940c883011d12374c74689791cf9021608d899b0962268422e81f900fe020404283f3134e34bc20d83ab0e8e0e5a042c0810236266c25889a108ba0bc417581f900ba0dfc2928011002e46fc0ff802f0106228c44d88df11064c8411082272a1e09a431e929700e61c4479c86cd00821e0ca0e887b072e269c09983d9010a0bd41b444b18236266c29282c1058e0b2c16684b1237e477c8d884610e421b42258c2cd058e046c4cd805d13320e2491c82cd00ba266408d899b058e0e2494a82c10a4a530a1c4c38708c2114c224838f137626a44d387b1079e11c41c484ad123e24fc3e5876d0cb626ca1c4c81d11c507e608d807f010243a40fc82c1058e0b2c166912721ee43748838949071e0e1c8958385133626e4230845312d507e603f8db71b6602048748f9f0236017400f8011002e00744cc899b1342117488384b1071226a448089bb0f06171442981bf219605b40fc8399073a24341ef82390ba626e44d989850c16252cae8490193320f3c03f8081084a269c9ee81db1a5e12344de942f133a268c41280df05ee))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c153817f16d627fa153ca2f079e043c45d8889111a248c3c584af130228f2152c0a526260f3c03f8def068622341d388bb1276043c2bb817f037e28d44ff85eb146d091e48f830309622202050c371083e0c0c03f808121d236dca2990dd12220e3481f81331102028448182fd011104ce02280471205029e0bc89df00ba2714042808306060dfc03f82a7026605cc0bb80d31466091c053910721960a9425281b3037e44ac4ff8a370c26068a152c07f2196228446d88a312320c0c1bf8523087a1f242e485ff038a06248928611222d029e041889b014a029a123c3d3079e0f5c50c8a2f147a0d744d382930129029698e80a4814f020c4518883048e01fc4ef8173016a226c99080a70216554c086424785fe0fd415240a7917a24d445d808311364c74990889f014e1ccc39c876f111a245c17e804729e645c2053c55f0e7e1cec39e8741014e091c023888082670a9c0bc89df00ba2714042808311360c0c0d581e303ca072c5178a3713fe11d41e780df026620f424d9313118a0f3c44f80411d66220417b80a3273612ca24dc8a3110601fc8838425055504ce02e89c501be0f3c0d5889b2642227c181808506fe01fc51f941d145a0dc409983c71d660bdc87b83f18126445a1e3cdb703563b9c087808d117643dc44680472a5d04ce1b880df122e04cc71f86fc854f05e44ef805d138a0214041889f11360c0c03f80811c0a380c8749203262648841538a2f079e0f1c51683f1084a28fc24d81ab039627fc06f81330dfb220402089ae893701fc040915702ee06fc2e28a36878f020403f90e90a46147c9ee81db0bf227fc0f2817f22ad0a9e040920300fe43a445088db11462464181808506fe148c24c81e30a9e10f48ab81770f9205fc9d185c882f3021404188a312320c0c1bf8525010205e4153849906ae11441758239078e480c8fa843d13561f2417d88f4878f0214181808303ba05e41538451078e0d5c1bf896d017248e43e48916854f05e40ee80831146220c1818081054e0ba417391a52ace46c21c4d39f021d0a9e15389e702f20774040835513ba0e2490191a505ca47d425183250662489c4f089f50e1a0c521c4c303010607740bc83c712da0e248df82e524710a9e0bc81dd0106228c44183030102117415383c709364694b5291be893711741aa889b2642228c181808500ba0dfc040823905ca1bf47028e03240647d44d189ab093e128424d899f22ae0c5491281cb138e2804a3e934501be26be0878047273d26ae48c88f10a4a0ce4a26843c93470c0c042808105f648944cf8a1f064e1c2c537499f8a46020425084a322ae5b3c91346fd88ba228c48c8883060602141bf85230a3e25b403791632472072c0f283f30bf210e415293dd2716296c4bc86fd24c125b645188832acd0f1e451888300fe020487490dd05ca559c87b42a788ba228c44188f111360c0c03f8081078e0d0c11c82e5054e1bfc4b690e921ee4cec17b912906721c34251912a92db228c441889b26261c14910956924b50d0e86e931323b90a9e03f80850606226c22e83c711d2228c48c888306fe149404086cd0f920d0c21d82f50e0a0a9c87443439146246429286cd0f920dfc03f830311360f1c21e941d06aa02041a1870521d2437417290f705ee286c1988a4e8e0b4c4c1f99220878f441c9899292868701741bf8a591392291450e8a05087650841e78325049a09d406f8e3d1c7e2a4a0bcc1dd010a0044040834305e20bbc1aa823906ae0d041ad83c702f21c14274496ba6260fcc94948e980fe072c0d148e3835650b49e441798a3e149418180831146220c0ee831d078e1eac47186f92aca0174291807f02f223a40d5817301a617249ef84f312b729644e481b3140923a60ee80850106227c45a88a311060c0c1bf895b11d229841528a5914ba287417e82ff107623824adc52300fe432c0f2816d0b921e241cc83df14da21e489548e98a460fcc8b881e502da1724843855d01460302471c07f05560a9c180929707e644a20bcc07f0022238c0bc48e1879a4e8413a47cd87be0e623d5c08124451c1606985c7025634b21e3c31d0106226c98e830300ba01fc04089bf13ce27744f089f5079e0934239827511c223a447288e712b625b449083c713f250744f283710e0a381487480a512091c164fc941d13ca0dc43c189dd13e22784239805d137e0f3c18e808311360c0c1bf83010f5627cc38289171c7e12b44cf87a5903a54a2382d41d13ca1e0c181808500fe44a4098896b07be211c1c244f380fe020494a922307e6449a1e3c83b24460c04382434383ba0214041889b0606020420f895508a2117422389e713f20f1c176823104720e1c1c789dd06860c544f0832527150d0e4f389f909e627d44f284710f621b5c1a1832500de5b0438983848687228c441889b00fe020415389e121d20fe41a19313121e27ec4c8880089e70cc492e43c78a4a01fc28f808105c60d041ad90dd234a27844fa9313060220ec8ee91e1209a478a0eec0850106228c44188df11360c0c1bf852500fe147c04082110442089c31e83c712aa1e94228845d13ce27e43e681dd05da449c976834106b64c4c37c89f525d220ec40292ee83bb1174181852501020b9c36684f31346497c18a81dc9347149438586cc8f9b020436b950f24460b9c8fa8315064a) (ReplayFast.packedGroup 6 0x62c4e68a4914ee282412680df1cb611fc26d878d0f163a3c541884f14fd11fe4218a7f07be1df44c0418b831e02141348011002e017410a807901320d3c0f283a50932091c1d181dd03560c0c23f89c5138e27044e8824d1cb6062c421937d13aa1e0c3d2418b879a01fc04084b31242126c481818b21d20b2c470449b8f1a1e2c74789d9109e275223fc0590e423d8a1d2c18f010a09a4008801700ba085403c8099048e0d0c1d289cb14c611de02c8f52874b06ac0f1834b137e276c4f489e101be01644f143a3854e0d0c1d181e30696276c23f89e087470a9c1d283a30356272c531805927250a9e23a847108ee072c4fd93dd13c90a8e4ef81e3039611d4517421583ba063c123808505460a9a0eec18f048e021410a81dd249a0d5c1a0849b08ea11cc0e589e089370d0c503847f148d092e0ec81e508ea279a10ac18f048e021440e924d06ae0d6c19e81e513ce27d4420952b13ed07760c78247249a021402e835703ba080e1e983cd13950776042808d0582063c12381ab0406077412580a1004e3d4a0eec4b3123a0c0c03f808111c2573401781dd03fe010404183731c0a43a444d888d2642062c0434203810a0d041ab82c1048e06ac02e83431396281c10180df0935080e16081ab048e063c042808d06ae3d4c01380a104960164334821511c20d0c53189e7140e079422e8203134d19a6334824f0dde269c22e89e90d1e27c2377c2110472238453546698cd208e453c8683153919a64d3845d13d21a0c4f9449b87a6291c538824d0f161e9c9c98973004e22341b980a084070214123818f05460a9c1ab835b04060cf640e952b270d080e04282470606063c15182a705ca084406f83d306820d5c28081ab0a4601fc19e810f004e010404180a11136227c3d5837304964c8442d94cd142e36dc0c88202867b230444488e7124609d425993fc854f09a40d5805d003e00444e289df07a607940f181cb146e28bc23a89ff02f2037c2598921279a22fc3d3810b147a02d41ef877d07361a3c12042a384d2020490a82cb25960b048e7801f00220cf20c7c247010a1494040809323ea0a8c2a0818f05820b2c92e94c12361063e04282a30a020c0c0498247011e3ca402080271c3a386403f90f7010247d404180a11136227c005824b03fe4c7442d81350316063c50b42a3860602140498247011e3ca4013807f21ee02048fa851f0546020c44d93212626533492d925f0c324dca151c08123ea0946165925d29d646c2123c26906060214040831d048e0e1c15384b109360a8c163832b04a210cc911449b85f60bdc38a9224854702141238269070e0a9c258849b011e0c74181805d00fe147c04082a30e2a0c5451589c713c2094422e805905de3d8479c966509463d9a258c51f13ea07942a2449b863a02044f48a7d03c6298c192832b149228c418a845d0e1e0bba153c08504d2091c1c3808f063a0c0c02e807f010215044fa89d303c629bc192832b054e293c18a849b004e02942869110870f0c0c04084b1070e157e16392148963004400b805d063a021404c8079063a021404c850b2559126e18e8525010228ec4fa89d308ba07940f181cb07a60bac1778a9514de284410882392b960c9423a86cd11762304527941d0eea239c52e95d3153e1bbc553937107ef1ecc1c7c5d90ff9091e18e8303010a0cb4193824701320e3c1eb889b26420224000c009000202821ebc083005e4b2c8e794d325590e3e0408387a93a4852123c085064e0cb41818081011e0a9c12343438396075c4f342a7a93a4c9c78c82a5914e009cb0d424780fe0214181832d064e023c151831d01020cc412883150dae091a151d52510f63b9a128ca4703c62782123c017048e4bac95b850d2659091e30c851f0dfe04e62898544814b0c0c041889b2642028400480a504a20222052c3030142020c44d9321263a00240058135079e02940bf817d26260dcc09c82a484073a041538e8e82730c0c050808311364c740058135031e091c09c83ed093205fc040881d040638140ff83f31bde38fc11c8387071e255422e83852d81080e04280a106e60c0c041889b26424c74005813502fe02940c782470272029c1e7817d26260204481888d120a264c48889211176257c08780570686080c1f982a307ee5334255932710020c74334809907ae11744fd89f313c21254131831087af0fcc18185230a3e02044b5929724f20bbc30c870f2d1217e21a1c34306bb020490183f912aa11743d889f88687021404084a323ea0bfe04992148273020c44d931d001604e2152c0890a46020415284db1c0a3a046eb8e8f06020a9e4bc8e8a854b148c04093452a5e4894910915712f2489a123c0850142020c44d830326264c74005813502fa05fc4ef82a5048e04e2152c52301020924125825104022864515922122ae0d1c188831503ca2042123c9df079e0214181808311360294990931d01420024005813502fe0dcc04080a703ca28dc0bc8247095e12cc1f98705268a267c912424786e600244908903290e38120bcc81d107a210c51f8a3d0f0654a2053c3cf0102455c6eb8903111a248445d810f00ae02541f9831d09550286041889f11364c74990830300ba07740bc89c513be029c20f895508a6247c51f8a2f06e211c43d883cf0142029412380070082012402382a5070e)) (q (ReplayFast.packedGroup 6 0x18ac053941d0b8a277c4fb89e713ca278441582a113f643a49ef8950814f20742a1862b0c524fc41a7836100fe129c9ee93df0bd2230c10085c301ca289c5388a5113aa297c23a824d27b206cc05340e5903a150c31485e927be4f742e993f1069e0d8403f878b1452039423a883713ae298455093d327ca029e1b880a72195039610189cb14b2291c5338a6527b20dc423d824d1e6e0392100d3f313ed05e640e952b07b205e4229845513ee1fe4ac293da82f3207426b84d506c6122c4b8810f02f24e5c5548aa5104e2ab20bcd41113e9043e9cc94088143207405084512c7d028640e952b021e0d6c9f880a10bda117c1aa410f903a54ac03f833d14da117c0fc810b8b8a05da050c011002e025404d946100f2150419e4059810a01640858179040227740f281e308ba028419e937f06b64efa050c1ab00b205e4042810b040227740f28a2303c6287c0e5847500ba270c1e789fd01be0b0418180a1021e22244919309042a0644462421580fe02048748db31dce0f1ca4e808f114e22741eb40a1810a01640858179040227740e581e3143e11d44fe81e5144601744e182c100fe020401380a1014a43a2100c525010208c41a9835505da117c22e89e926de273a0bcc10b00ba0854100817907b6004400e8787046a0e5c0b589e909ba035a10ac10b00b206ac181808500ba01fc50c89dd138628840f281e30396288c50f89fd08ea0f3c10a824712462534304860f03220cf42a09116848f021425584af067a15041c34215883e0b341534201831e05e608580850a4a02040bc89e913be08049b786cf03b905e6085808500ba149404081e503c6072c12382151462271415189ff146e28bc9b781790d9e3d8c0509222842b0214292821501260d8436792ca8403042c042852513d24dbc367925d01264b2a085c10b04a2092c4ef82cb058e080404282ff071a46c404991ce85ff092c02c89dd0a0200440c784e484970804125816f1ebe08040b7808503c6042c128850100fe448c01382fd05964b8c088d4eb23b5042e1008081021605bc90f410b8102092c03f90e904a2042c02c808513ba276cb6282ff0132186408842ff81020bfa100c25100b21494040820113ba277c0c5838f24060b5448091a484030944125810b00b20214292807f010207940f1835d040243a478c9203004e0bf40c582d506c24694a0a922285fb01744e280a5145d08061c78a2f146e27fc02e89c50606148c03f851f08ea05e417e80a11dce06441f98f61145a4f742fc40a1879e037c181807f004e010404180a1014a226c1b982011b6e4c84446891d2a5e4c2217ec07f1e720bf4883438f810a1494040818b05960b341b09295282a46fa1aec1e303ca020450c8a1f0316024c15382cd12b90a9e4fe852300fe147c04090e924065b1421185f927ba2872128c24b021601640d5808500ba01fc04082c104a20d544ee89c313fa07940f180df143e0a9c8748f1905fb009c05242a786aa0214280835d14360c0c04082a705fa0e3c1ad809905de1c3c9c5438f80ba270c50f83cf0a02147c2a2833d1cb6397c26d435d8a3e02041a0831501320bbc1a1c70f0a890a9e28f8081063a0bdc04c82ef143610cc2a242518582092c085850100b20c0c042805d01022554228845d13f2279c4ee81f507b608c41a9829d05da026412b871f0962188c4f0883b034a0bdc913424b821614040d5830300ba004400b808100ae01e412382c106aa107c4aa844708a211744fc89e513ce26fc4ed8471079e037c08788bb111250ac491835d095612bcae182f7107627ec4f0940313e9091e042808f011a015c0d5805d0102091c0f781e51c62092c4f389bf13be037c1e7818b021e107c44489230abe12aa123c3db010a023402b81ab00ba04440f18215138a0a8c51789ff146e05e41e795cb117622243ba8923095e107c1238a2d084a28fc3c18293072d091e03f808127ba106c52087ad071d08562928081031611840b5818f0da649740eec2c72445063e1ed8787046a0e6a0c5c18b058e0b3491c418ba3ea0b4c901411180ba149404081f513be07c444389e513c20a848fa82d305a2480c91191a508aa242a085c50100b206ac04281cb03b20d0c4ee89ef054e042c02b808d0316277c08882c704a1062e02e89bf079e0b041aa841f12aa111c4fc89e50f6220f42578921123a22fca15810928a600b4052410b80b202140e589dd03b2140428f8081021608c41a982ed2b6e0262085c0850396076402c89dd0686075c04089df02160bfc088c08123ea0c84a0289e08217277c28080850a3e0b1c166810b06c20264adb925c8217140428f8545067a026496792cb129238e202cc08500ba004400b8269031e085403c8059039626fc23b89e880b30e941e6805d010a091c10a818f04d2004400b807901320e8c0ee81ab0102042c4df89df13b627a402c80df1e32043c166939c82170e941e6849900ba02141238215031e09a4008801700f202641d181dd03560c0c00f81e503160cf42598921124622fc9e6894d0222273450480df0f4e042c53f80b507be1df41cd82110482238433c824f14f5044645f811113a2283c02c80df021d0446088807f1382445c0c8860c8223239445f808100b2044478c96d104f5062e04281e5074a0f340c782690022005c02e821500f2026412381ab069e) (q (ReplayFast.packedGroup 6 0x43c51593bf0b990286a95807f225602048748001028e017405280a121ee0b1c05381f501a7114422a893c814f186488b40a580fe36e40008147010a01741bb85250a46004428f801d220e056c81f91232a46035c2b186150f3a07d42fc83d909161ed4a8d84d30fd60d5c1b1864d0d9d0166040807f21d205f4000814706060174291851f00b2029487b82f7014e449430d897903ea17e418a81f1098e21345229107085a294a053c08100fe43a405290f7058e0c0c000805902fa051c02e8523014e448c31081f50b9a1f6c42682ef1482176451b40a780fe00040a3805d098e07d43119116814b0c0c0008059014301fc1f8808480b3051c03f8a4b2d92432c08581f880030c0c042805d00fe01640508001137e029489590cb014e06cc0c481b513ce44944f781f110b2185c4f2809b069604c2053c07f014a0164000805d137e028489590cb13b6448c03f81a30a46184c4f785cd037e07244f340a58002020405380a501a6076c4f2929107e6487a069c05d000226fc05280d313be0d544ee83d301420164181807f0102276c4a8873501be374c6eb917107e627940f88d2f13ce1234b0489e081a7029400080590606034c4a88735059a45c2069c2c100020284292808103b627940bc80d313f20fa408486d12529034e050800103b627940bc8059286e02040c582c100ba26fc2928783072e07244f384232986034a0e4c07f0346148c28f946710ca21342f94179848e4a62069c07f0346174c1e78471010207748c884ad037e24744f7877527be04344fd40a5814e028405280d281cb4d5c90f40d3a5c64b1c0e492e6814b029c02e8001137e0b0422889e7014a00b485482c100ba00044df845113ce029401796d7014f000405389df01420164181805d0a46020406980e5042a17342e782010f12276ca1b839881cb277c292807f010203944ed81a30216489c16591e325de1f9ca32410b8a461f7cac340e58a4601fc085820101c31f7c2e640d3802200746e640a780ba00044df80a100b20c0c291807f0582029c22f84510b9a173c4f38201014a276c01681a30c2615a485840a786aa029c008801700ba145c03c40a78582017400089bf00b20214008801d012a0d5c4f380a5004e00b46e68ed48003028402c808500fe029c22e817302ee034c0008027005e05e4072824b00ba11741aa80e100fe05dc04089a705e20bac8df91a523c61f6c1ab83f3040621c49ee93df12b5092e11c945c81cb3b9c07290dc82f33bdc8a380e5847258ea000c0a70582000403f805908ba05dc0508303010a01741bf80810106226c990808702fa042c072835702f2184c10193c90f92432c8ab891722e105e603f918f219654ec892410ba32a05fc89540e580fe11740bb83550102026ca3082ef0fb6080a070c011002e0d6c04a809b0a8201e2053c0a100b2149404080e5014e03840859299244e118416591e328ca4bba085c0850102042408589490392026a085c08103ba4644037872f259504260c587252529038620f82cd0316489c3929222814f03940508059060601fc053841f02ee03840848a2d021628bc212824b147d042e431886d0405042602e851f27ba07c40ed8a8f0215038620f807f232a44ac123817f145a076c4ff40a78142016418180a704a205e494c845301c20422128c07f089245c488381db02fe27fa0bcc0a701ca01640bc810908a6080a0bcc86d01c1029e07280a100b2507423080a72532218c08440e58142016402e807f010203940bc941d08c205dc10a89c5146e28b4125929922e204240da884d13fe110c0d1424b80fe05dc12387db09e5091e03f8081244e0fcc8954215842a0b3491387db2445085694c87db252905e607280590a4a02043688203083e114c22481790212488c02c805d0102149436891912792077403780a100fe0b2c8ef92ef10ea2014404828d03420d941df831a8213028402c805d00fe271451b8a2f145a0f3c0df8471219612bc17e8921004e00b445f81088407148c03f817302ee034c2e4417980ba114c471919081cb0164181808500ba149403f80a70da2039420f8453089203840bc88e90f560b2c8ef9191224e4ba41c6895b215a0a84afc41798142016403f808124464bbc165861323be0e340ba410d8f661ff2070c0a100b20c0c02e807f138a28fc5178a2d079e11c43d8810d13fe068c2f593df0ba628d452080e10ffa26444c98997121e24e444583f90aee5274256410d945e01744e283cf0142016403f80df0366432c25782fd1242009c01688bf021903962928059014e1b44050830300fe05dc07283d903e2080c0bc89ff040244ac865861303f30624892417982f208040fc420380fe068c244861309a908068c7817f0c2646520fcc4f31409039603f805902ee149405386d1010a0174072861311d2042c0bc918f140e2854218929482f301fc040962b220d042e03f89c513fe28bc8c781b32195039605092ee814f01fc05340a180b2021403f881d2a5605e4050833d14da07e4053c46102150286042805900ba02840bc881d2a56020405385ed26b61e0ca0e86eb0f6a4f1c23087eb0402039451e8a9714a2275452f81bf0542455a100c081145e2964523818b05421c9c90a40e58102210c51b8a4d14b6108c1509202814f021402c805d014205e440e952b00fe02049f88543069e) (ReplayFast.packedGroup 6 0x1b52491c6af05b61b3a490c2e72d99247e36685210b912476390966e826f060409b491786fa0de40a1490b8b7650fa482c2bd29720ae243dc24510f61b4a480c5210da523d628e86d291d31e1c1cb48e38f2e567a470c7e702de1e72462c0e902491d4616689168c671d44319422b807208aa153d3f7054d230e16393288e671464399436f80520dba0e4c833039123060139680917f00a4aec48bd8e4256623d1c7690f451cd617294c28c73146439a42b58c720ad21aec09106b922ee01a967a821b11f4086488b8a56599235bc6b72c3d22263109624910f0b5ca2b487b88964d9243ac47d2b8921c60cc946e8a9f114c2a7484f8d5e5a0a404c85d0791200635b94c481d70f7407547f981da4f8a324c6b10c911a563cc86948f97147436847c196fe2d6441b8b808f5b510c11f47ab8a1a14a4b4347a781d2069a3d2c093269d1e362958619269d1de6294850f0a911d062d881630b991cfe0ea95ea8e7b02442bb473b890e0c6239cc7e70c111bf604786fc8e6b024499a42b58f860ad435d473381224cca382d3cb0de5029601a80a48dfb14a428791508df70204abc46f58a262142378c5ab0ddf18542e546ed80725a4a1bac8b511b10dbe1ba836f01fe02ea375c167151119a628587ce8c9b14543e7462f8c3a1512306c5af281d18262d881690b9d17b600388d7116602f22f4c6030ae6177a2dfc6110a9515de393854887ef0fdc7a194b12555157e1c287490ef219d435044f38122146414c807b0e5a00dc3e784d509c60d7422f8785009a508c26dc3eb0709135601b8517266512ce08081c2896314a427d44af818a008a256c5bf0a4d12ae35786ce894f0104a9d449b928a1d8223fc52d26e511de0a487c088eb1ad415d44618292550222fc5290a0e152222ed511111d116e2b085bd24e91126289844687ef0fdc95544478cb64fe2211c63d09c1057e2db815e87ef38e49508447254e1124497889908460fdc94180430a2621448489435253111261fb92830846010ca859298888f4a84221c52b0c2210ce28995b68863144c9e8442387ee4a0c281929888371abc15c43f7a5420fc42b49091253238e4294850707ee1c9c2a2861f0c2245ec95383871ff90fde1f88e4f1c9a0fdc2b3951f1c7214a428394eb0836108c2a285bd12fe0baa211c71f1c71106e38f85450b821b421fbc56107e314241ebc65309c10f4e01b850b09c50f3e2838544827704eca4c43c784e2010401583a580be0e8e44793212a5d0e3e295854a870f0554a9f43738aa215f21aec71b0a2a4c921adc2d101050d3e0c4954c867b14aca47430388fa1ecc1fc94730ff50bfe37d851d0de90bf6055813c8553014ca3a42a790321644245846885471bb4378852684a31ec43e5424b80fe091e9f3941e842b1e2406894ac8407148c28f844303a617e2100c76703e30f543d041dd88fa0fda0ebc5250a3e020422d831483931d943d04179849a09d2098c783072d043e42f83e50cf90426064817281cb0b2c8ad40df82de0382069c01f0022029614582408143125440c40858f5e1ff202ec51529d5016647682a88003007400081470022017403f80a50002051c29180d300b218842e687df0fb601fc94a8153224d016606980590002051c042805d06ee007c0088081003a54ac050814f02a6039406f82c10212035c2b1810f240639041c782cb237e4a5412087d50c99043e3f3838d2446042e16591de8213421c3f390ac81cb06ac29185cd03b207bc50a8a07142611d43b293ce81bf00040a380d30142053c0a980e50f0600040508153029e54ac0698059028e021402e8011003a1f9c06f9299210e035c2e0833d021e0f640eb848b072e27fc17284d281cb54ac02e8011003a4a5497790ad08be1f6406b8a3d2c664eea06fc7e70d964a644ff8a3d03b2075c4c28a36814354ac06980590002051c18180850a4601fc04090e9014244ac0ec81d70b9a0cf49ad86ff092e1ed440a95bd224e512c388910721ee062c25182f72b11034e03f912301be54ac02c8001010a02040a9941b25224b9c1c680e501a625dc22f89ff147a07649dd40df8a3e4b1c053c623270901660008147060601740be805902a6064405380df02124b84948861b2be50426291851f0c4207d42e684c7109a2a3c94940df814e000402c815302fa051c042805d0102037c90196c5243e1e7422f810a81bf029c1818059032200040a9814f02fa051c042805d0102037c160810902164daca0d410b8a3e148c54283770a4a004400e86150f3a07d42fc85f50b961e0c1ec845527da1ed42a8951b0c5e1d82084d5c12155037ea9580a7060601640c8800102a6053c0be8147010a017406f941b210e42c485580d30c2a07d206fc0850606000402c952b014e06440a9817d028e017406f92e125ce4a4406981f50c324b1a069c1ef01a5037e00e801100ba3732053c001028e017403f8011003a02969888dcd2d9101660be800100ba01fc04090e900b202849888a4b21965b1c0d681af138a11444e540a180fe02141f880a12a5601fc895808121d20c0c87b82c705ee029405380df08be28aca0b84952b79037e53684a7278a291c9ff8a50814f01fc000814700ba004400e910702b640fc6e69122814b020403f90e9060643dc17b82c72a5644ac0008147010a148c1ec81ef01a6134c24584872246)))) (q (q (ReplayFast.packedGroup 6 0x1aa417394a688cb0b4416a84651c1e4ccc724538b8d5e297a9bfc37906ee1f9c0b7846aa6fb0be4475c8eb066d378e6f18de5059637f26f1c2d1058e378a9b9c03d048936066c082f905f6358a706c7e711f936066c082f71c194dc62d585cea6df0b845dfc37b06f257820dac3b507660dec1bc82b7057a1ad418c41ad977e06d40d68c3c977f2efc0d88b8896832cf45a0842716ad4dae1bc837d13f5089e0188226a6cb00dc271491787660edc1bc837d027a560448b535b8d5256ca9abc37906fa36ec9848e90a6670dec1bc82db2bc14ca61bd83772a652a5e54b81449bff051c0a78dd92556367a6c9c0ff020a364a232c2cb05aa37fa1a5c34b08c94c461bd837d29014c262db8144a60b05a4955530187520edc09452ff8b864aaa95bcda7255716c448b40d781ae0f7406d52a7aa3a1f8436a52a191aa070a4dbc0ab081626da94cc509088d4a3e07a857ea50f23e446b52838c8e195cac8527985b2373293ac8e32a3d489e01d86530e4213a42b28d708ddb05c43f388510ad25174a7c851b0b9d0a5614a86eca4030ad42934db3851a19546d951ab87e6518a440c1ff110127361ee89cca34b1404a75519584d21a7a306c5ad0c1945eea729156a2e31f6c36a516385ce2ec24a0c72b0ca6327a49ac181128211da496c2e70ca624d22eec5732c8e1fdc49689430bb923be46094132a69220605183f3110223bcb58513f815626da13ac3d504e944ae31886ba9b9b16c40b48dcc91f3232447c5091aa3e2a522efc5df08ed4216a7394f4928f00dc49248d18b8a1f2a2efc5df11a2251a820c8831146020a81dc7570fd5160e0188157070202ea076c0ed0b0505460a883f303fe0b24b4d9462844f0e041134941919225042f04ffd82f604fa7a1c39500f53cde0a791089e0303a4a8d4ecf859a4692759cea11d460f12747d08902a64102746c7f716e53a260a5815520893a066ef8de1078939f69c78464942b1f9c50a45eb8bd615fa72fc7df1429396e3ec96ba9c9f05a44c24e4d8e9e4e524a4c9491c7138fe1f18124815b158c05680d69c7b3be40a58ee8927724ec771814f1d9d38d694e8153225d2816502910d02b24342718c0412a693876ac081429c33595482b81592119381694e8159232d380e51a91349bdf0e043a844b1809e143c2584dd7877e0eb40924dd38fb6188448f4a9f953e0b3416a8efe86370eb418d4dcd880e5a826dbc5b102de101cb0a81430fb21f9401080b126020af2482d5b1120936ce39086d50d9e531c1b583670d56043c982869e946b14ac3088a3487930f2408781fa86370eac18d4d7583fe5a926b8c2e70daa1f8ca8e46ef8b5605b43774d698ae6349630087f71a4934b66b48d6b0ec1327e173965e96d714842e7455f8a9a29fc30e933f0abe508a556c72712452aa633a869e954f0b2c90f4aa58c224faa550c14b225d2a7e78082cb1e291e36049878c8897112c06d4a9da4560b2c8f345118a2213ea072c0e522992a5e29082bc952b1f9c3694a938e42529249ac72112692a460198077210a01ea547c3eb024929ee53d836706d6121c265964e951305540ac8f8092b7256c71c4a8382ca517a53fc7970f261a9253ec3c30762049253dc37706f608f253cc15502b23b3a53bc1692ba929c639793fa8db74c9c36d95f094db19f41c2877b0b9d29ae375895d2b5625e2533c15520c5278e1bb89e294cb2264a9b487d86124e921f7c3ef10f9298e0b4936694bf0de41bd82be94af054c88c4a558cde5224aff86f30e0a15fc3ab856a94a3013c27f4a4d8cda20024b2c28b12c9046e049811a9497187c2e64a498b22119a520c04114a928f63ca82fe94733e740a78f84823714b408d4a378a36152251ac5ab2be90e3e30c838e9467046403e48778f261e5443b4a318332058420395ce945307ec07481f6900f1cbc514430b8e5614c433788072bfe0c2c1424a298126288a403c72b100d289e48581449447188c2a64a2191522424af446598cb21e0c11f48078a6219bc99686a52bfe014c3d483c506170c2c40382fe943b098412e4a17978e2aec2a18bc4942b16c40b485cc92ef0e344bb46918c3a1a424bcc16712f1284e15f913f27712846308928680b30fcc02c4a0f8c2a2a42503c40712b928160a9814b22ed28060b8962293ff058c4b849fd82da17424fdc5b1028927ce2a885848ffb1ff4b05860a93e305bc2e849e58d720ae24f1c3d90789276616882c72355275e0a5814f20ad27561f995c893a71e643ca85f693a30a6c08f807a939f213418b49cd842a0e643c185d09397060497f84769393041407f909c938f21b426b46678916206231fc8010ec104de0a683f3026d18b6104863a871718b431f8666823b04741c549c58066045405480d693830a3c13f83c4936f05940a149b586560c8464f49b381d20f121c5c38b2bf926be10382dd0dd926ae0b885ca9347008411e499f829a47fa4cbc00b0181261607480af26cd0716254860503892606057814492f316c42e748c781fe11dc0a480a3118d177e0c085de92ef02ac0b295fc92e316c40a0496daaba149a4b5c1690281257e24484d092bb16c4947495b82b2056c827495792ae256c0aa90cc92b7255c820423b847648024aac01329d925460ac81552075252616682d5234524f68b9815b20a524ee0a9815b1d8d24e617389358fce) (q (ReplayFast.packedGroup 6 0x48fc7fc80370a2a138c2ae9295020202f42308007221a4d14aa792a900a25374a42927f2d8648223a4caa500a113ce4948a352bd201421b5d2951c724f148bb874924fe0dac0488ff91e7e009c281928b0e8601444478a3525390dae93f917706d63cfc71c872d0a2611242a491c50a5600ac945805086d738e47258e49006e14541ae84f30e5a11243998299009a012c03d942309962a3c1b4836b288a2a423a4c749253929c62b294488e9338e43a485070a521844b2d4749a78a45dc94a8e391c963924028874901223fe479f953f028e28149d78e048e934f148bb929500a2180c71c85070a52392c724874927be214453892a9211a0fdc3fb8ff9126a4434a3093af1e7e051ca9f53c5a7e24f1493f53f19c72024ca21929ca78b4f1479f8e3901264fc4028851306794fc693e929ca78b38e47258515100e13ca991c0ff28114a963c2856ea547023426a411d806e051c9518e19140a3814a93936728ba15a44ae807f023a036c247943b0475198e2d8803b0ad21bac9b081d50cc54a8e70c80ab14094a6e0be95ea900b0124402853325271be437982f50cca50ca93ed295280a423402185032a1624bc4578ff926a258e40be86eb221948f604793f0a40f4824163923ea38700ac138805ea2eb19cc9e2405180a238e2185c5090615442e47d800f2729422e28c933e9fef12a41fb4f3d85f64c8a722c51d0d991d26294850708be151c39786268d8f1d6c3a4856e80a34a6c722908b0d8e45d49038f3d005a1bf493e808f00a2442c28a8ff722a214b49529293247a4d1c8e188a6a5271b1c8ba92071e7a023c28a861f0e5a1532903ce4521161b1c8ba8051221600a494980931fee48f48e188a728fa51bc95251c3829e2274464808325460b4416391c3240e518c1f6884ea8df1b1c8ba861f28cf144c23f54438a52141c8a852938d8e45d430f85130a9a1c7c95152878ad200ecb364e478a1a11fa722c5690d8e45d40b6861f1c8e391482a944f28ba2144a7c92a28d8f1bd4028910b1fee05fc84592930202052494381c30bfe1b1c294927d26a623e647c88a6a50f05fc943908a8d8f422c949810100a2442c7fb817f0356068c0a4817303562f745638b830c0e048c036869107ed01462d8807f2886149c02892a50d524a8a028cff70a261b1c8ba929328ce3cf4082805124fa010c281944310a2422c0919435111e4c8449486910db60fdc3038a16a8cf01fc2d894430a4e391c72280370a2a138cac992a2a8871474949805124fa1b1c8ba851310a2422c08092a32962194c38f8f3d0246138436685030b8e05545c540518d8e510c283807f0b6214a42938e471c8a518402884fb001e59b42e193170a8a5196396809480a3519400780512af659b2a32c69500fe16c429485270a0e391c72284fd0c6a51940a287c328ce1d842b386572cf9519e2a883f12545519636391752886391472381672116141c2d8852928c23cf49498101028e05f407a857f2afa00f48e194650bfe070c46b889d27a20b2c903897f254551962a885292b761512a30c07f0b6214a42938037009e5194abe84fb0f8602bc07a8144a8871b1c7238e45275f01fc2d885290a4e141ca21861d28c21f0ca328013001e4d9c27d848f251225fc07a94c90afe4ebc2e754658a0e1394b3687850c625642a30c5b10282050c009801901de55f2a2bc4f9289b57fca6454438a0e14a429385cd0b964c5c2a287810f6e1584ac987610fd618d439796a301291b1e2d8807f1c8e391430f81630b965a5c2b0857f0d8e14a4283852709f218d4aae46c782c64a4c7fb94430b6249f4363808f01263cf491e80270a06040c18782fb05ee4a94903944b8a5a2a62363cff724fa058c94985b10c3e1734a21969728963cf432685150a9a1b1c951544b805a02d402b8503020629040be81f383e607dc1f18126a88716c430f85cb0ad2422aa1bc08f0a32288e3948a22a85f004ca45542185ba52f224ac4951029507e23682ad08cd5076179960ea837004c00c8076a833006c00a8076a82f0b448f34d31906e343c68ac8371a61344668a8d0f106e344268ac827105e208468a4d3389260c62698c83b1a6520de420882b106d3446413881f1a2120de41b8d30a82b0edc3af857ea8235aac04444b38c0612caa04c1891481501628180432c8e52a4a1a54038b62059c2e549b78b7626da9ffd50b296e17a296bd2d708ed112e2258608a7fb1f6ca9053fbab26149a9fac52f009e13f433d8076935718444d553f38ec215942ad53f18a2a0cf29f7c5690ddd4fae28a93e78a5659da9f2c1992bd54f7e38d845ea6f74decada47198c2e1c629edc6110b561f9c0b885cca7b31c3c2a553d389ae2c529e8c0270105112e0b880ab089625729e7c77b2ab54f2e0f6964f09ae121cb25806d06cd4f263e586f89eef054c0ad8f76a78f00e41c6824496bf22945b28b6f0b162d7a5abc81f16ad4f16355863a877f0efc1d68126a6eb16aca4d9375124d0fe63d983f8a77b198401e8240a7771f6cafb53b982a64ed61698082a71b06049c653a58ef60e12582cb09160a0ca457f53a3890a1f1a9d0c03d051a4ca21d2c27107494136299904ca73f0b941468655047d0e9602083a4a73b0c046fe52ab82c64aaa9cdc6a92b694e6628093d09bc70b045df8de2a72f0dec1bb866104854e5632994d0a727) (ReplayFast.packedGroup 6 0x205c563898502fe43c2465d23b0b8a48d4277850109e6170caef8e388e934fd491f45c589de140491d84f309d6140c71c8f2327ce111ca58803700a2138c2b985610afa584c1798b1889df38e427780510b8a4a4c91a45c58e9243c42778051247606ac7088e0f250e141c9d7907528c2051c08085c48e9313bc028923b02961d240c08477126e41d4003928727fe48d2277d23b09e64f9c9f585071e4613bc91a4749829604b491d81ab1196216c45a8bcb20ea05cc016810101462f1405e81810aba1d225e5d23b250e214491a851528023c8a5e2c8cb116a052c096923b035602d40168101014605cc05e855d154a0144457d31d11aa12ca41dc6b30a4d13ce279923a8dd3185c9c244f389e638e401b808f0c9a1454271923922ba3f74428855d0ace15840379075005a055408086e900a217b60c4954f0bda12ca374ce111c1e14ac799811c89e73c8c71c8fdd012a01043749235107643c45e28501247222bc2798051111e4ca25e2c02710a241d4051814f22da01442d5852b253a2f142718a1100221af408e4bc58aba48e40818503017a13cc458483ba46a187c2d881632d2e569c91c8561115e1604af280508dd338e429480950c3e10cc08e45c58c06048c5e28b8b142e18742e283f709ae2f2c41d8bbc89df010c03786110a563844707802724721d0c44789290b56149c277811d0ae24d6cac986ad2b1a1ba299fca35111d4ca6a1a93ef20e922be791850300861ae44978899115e4d44a1a963902fa41d437590f0a637501483a5293aae63f72942c049252549ce0c4956aa4df164417f4475861211d2934c23124f9498612a8022a4af1cb4b34524b9892167c632518f8f7a204a6bac2570631233e2838f468f43144c99f41f9a31e432c0fc8f9e87cb0f9453642298d5e0aea111c02b00b500161148005044504de09b88cf110635d21e8c3d110824a143d044738a52149a238c47108e62c9a880c6d9220146f636e91018ff61c263848969132918de02b8128841f097c31b820ea10734bc20b80ab0b7639227f6c3b907560a72799d57723791dfeabb95a88d7b1af429346c18b5651742b4852b13562844293877f0f6e1b043f54e378076503c2724e3380764e52325c0272515069692b9269034a1bd484141a58c96069246cc1912109192ea589272834b49a498d92610ac2192c92b88d90c3e3fb47998e33034a38dc994926f280a45b492591010a5216c40b196970a4e325c2bf863509f14ca692b9269263638cc0d28e370a5616ac293959324e54c6e325925711b249a430f8fed1e66069427095a7220245b4937852b0b56284429386c10efe1edc9d3516daa2a4c6cb1c41f5824e07d2325c64b11b3144c92b464b8c962364934925727d64ca2325cf3324ae02d446c916d02aa192c07f937d24de4984a9f8feca6fb4f9c0bd95468c97495c93488d9251249bc32585150a0e3ccc93094052495192e939926f24d245b40aa8e331c6e1f9c9948f3301fe4df430484e1220219743258477030250a498e85c911aa57ba9bed16d1e6603fc934815511b202d42ae88c7024644040b48aaea65349bc8b6815511b200dc32684e324c248fc7f6810124964aa6024954ea513144c9f348d9a4ae49a48b69289005a05549948f33006e145493092a9253a3fb445a926f11b24cb60c484b2a653015c04a52a98a2a49842718fed0202157405e80072a9e49bc94ec611252b14ac2a252898e3e49ca942d6070e1149feb029452a4fb0f6c09844138826284a687c095013233d630f854499bf140c2b98cf48f8f146c28e87c6914b22949634c7f98fe337c50d83231449337e196831f149d31fe51d8a19064e28aa63ecc7f19ba31f42ed8ce698ff337c63d85d518fd337e2eb85d919bd20de6888d0f106e344a91fc04f0a1600dca4f807726c619ec52852098c96541a903d4b10239471601b850b009e01e28bbc15521114436b1492069a231fd4688508d8a5a4f62463c029118d3fe616196bc96bb02ac5ae4dff82aa37fa79fc03d2651392e01e939687f311f41fc4c9f8b664a122dfc52b0b7d24763928c9e8ab30b9448e41c987aa0722078c0f10ab1392603f928899330ba4b424c978a4255725d8c7bd0a4d29d653a87608d73140cb23436b8efe284208ece3908920dac94e811d1e7e4a54081908d020a45dc71c88510ad2141c377927f24fa01421b5ce3906d61bd494e436b823a3cfc1b5923f238a09c417986b91ff238e494a8c9709ba2ec4281927f0a523264346867b08be1514a2b8c9b8c32025264ccafd1756048c0f5854519321a242d18c9a992f047479f836b247e471413882f30d723fe471c92950a26138c5d8800f0a0649fc29484fd2b7619ec22f8545175607ac09146b986d638e488682f30d72144c27046b98d72159c94e46b9823a3cfc1b5923f221a47141388ff91c724a547258e490a2613940078011007642340818bb10a0649fc294932d09f613f495485510cda15bca1487610d22149c1fb86b90e0248249be96bc9763325c5d883bf2d4d44362248e389ff338e41b58ff8823b38e41b5811d1ff31124b09411d86d648fc71c8ff90a2a1124179811d247a023ca1b8051267e0fdc95482fb0fee2c3c0508b22823b38e422491c5005e392c724851522ee0474041889b113e4c8445a910d211a214494e510d9c7211248e2802f06d6))) (q (ReplayFast.packedGroup 6 0xa0c50e836686ab051c4e6843881a7051c2fd83550d16034ca2e83dd139a07b409240d3814a0d541b1872b0e5a1c8406987ef086e38e222cc20504810d6672181531b790d561ac83dd06aa0fa632d88e886b3051c052821507ba0ddc146927d05320e541cb87f30e8a1744400828486ab034c1ee837711c60d5434f877d134e1eb4a95820509950d5606985fb04c60d9c11cc06d260d034e0a383dd01a607b4ab8823928ba273211cc0d3014a17ec0e9823916be054c28991188473051c10a82fd072a08e4b1640d3828e08541aa8459048e173c1aa835906a2034c0a385fb042a0f741bb85d10b561fcc4b28125095e031411686390476238c4d3862907d21a7a22cc3dd024a051c05280c513c90d560a380a507ba1e0c09893ed05ca03141aa895d028616ec3f84355828e0f74098822d06aa0b9411c93ed0f060d641a880d3042a0ddc12388e30b9656943dc94290fd618ec1f4c13b09950d569f680d30bf60f744b284ae81a7051c2fd80a5042a0f7400e851f002e004429180d306aa0d641f481ed0fe6215c12587330b9e1e0c098880910ca08e4172964f0c521a7c3f5848b0bfa1d5c49b43e981a6148c03f8147042a0f742e58247099e0fa409882e508b10fa62918215028e172c069852501020fa403f843988723cdc84443e986b2085447e947104720bc2069c1470bf6029406983e916bf144c71c40d387ba08542fd852300fe04c45af87f310ca01c4069868b27952d7e0a385cb048e133ca6f87ee84eb2b2456a8acd15c2093413a83d50ed259424f2c2fd03a6215a2fdc21513ca1e1c2fd8395019a139a51fcc01185610ac6264437886e2d2c2148b20886f10dc2168b128bf727943c382150bf527f65b98b650bb62bca4f2c3dd073203344f248578912215a4fdc5f717b601421f4c3e9147e298421489f893cb0854271496580c61fca48ac0cd09d121be3ca848b13c5098e243879704c6278a42bc2b30341200624484bb05fa091a3f9c1ed025116160bd89fb02e510e60ad8e8e81670e643a580b2877f0854b16437f903e0fda15ccc2d186620a461b42b39c3a04f212fcc67185e10ac602413b84be04ea052c3dd014a0aa61ca88e9042a51c209dc265095d029624283dd06ee0aa426882b90566029420b874f06fe04ea1c8c76d0dbe0e2a09dd3a907ba121405284170e8e0e641df84ae814b0f7424282a909a20efc16b80a51c9a0c144f240a5890a0aa4b278391027621b41ee8215077e134416b80a52c5a08d49d4812914fe018c257439187ba121415484d1077e0b5c05282b905664ea41bb84af06ff50ec9ae413b842a537c10a848505520f7426882b9056604ec1bf87950f260efc16b80a50726593c3f8886f069a51640d3851d15010dfea278a81034d0ae61ee839101921d1c3c3812112ca105a159c2b907ba12141df93a906fe105c697874705660e621bfc2b907ba121415484d1077e4ea416b8305014a279415993e085730f7424282a9077e4ea407d89e31c9a1d149f0839907221baca2f85b7095e00fc15c837f0bfe3a4c6ed834f1af10dfe15c87950f322f6c74942b99c8605646ed42b387820e4c1bb945f0a361f142dc8857095e420c3b0823904ca2002154c21503da074c3f989fd018a03340ef83dd090a0efc9d48e0f05661614154843906fe4fa4a2f8857057212ba21cc15f179651ec9f0437fa7521fcc06680c5042a07b40e9811913fa383c159858505520fb424c80fb06fe2d7c21c92bd1ed24b8448a85030086009ca784bcb82be5ae25afc3dd042a07b40e981df0fe627f41598585090a0efc9d482c110ae517c9f08d2f13ca098425748578a361484257908304c24db22c2c48513c6274c74942b39c1e08540f681d30fe627f40ef81e907ba12141df85d30b0a0acc5ed815310ae278c7268e7b1b7a105ca2f851b16be31f416f8e9696bf1e4c1698e251d2e133c3d28b5e90af2f6c1c98485275212bc1308d33057231f421b8b7115f217645c042b987260ddc11c83c1090a099415c87c528be34bc16f8e34857312149f0841728be2004a1f42b3890a4ea43ca8591261e45bc42b82b913c60ab41598bcb095d16163f981df03a612143cc858513c52f6e5ed8be7189e176c62f4be78bb2175c62a4bdb97ba2f6c2ea8be69c1f08540f681d30fe627f408c8f3b03da074c3f98e391c1e014410a89fd019a03ec013966d252249ec281804328621ae2707c52b02be4f8498787c50bf134ce4a787bb12c21fc24fec6eb13fa33fe3dd93e097970064132813f0a3616dc37b94d4926f13dc2c047f387ba0e643a387450e9608541bb962e8b0b4ea406680c5055216143ab855728be4f82052c3dd073204843c380a4877f081410387f2857312141ec83770f2a45bca6a89e304160c3435a82b8847708ec474428387ba0ddc1e28283077e096412a84af819a12ba279c25924c1095e12b8d3289df38e491c84ef22ba13cc91d9443246a481c791893700a24c6c91d84ef22ba3844707816d10a251742b48e390c3e4154a2794f902392f163008e8c926f38e429584ef22ba186427988cb8a26151a40bd5f5111d13be27792388b8b05fc98992a089df171491a84ef0a0248ec279885120ea05547ee881711960f4c791953f00a24f9c71c48179fba13bc280923b10a241d40aa81010b8a48d40d584f3155e048c01b804f19fe) (q (ReplayFast.packedGroup 6 0x55c411d876d04a631ac6188be118de06145f882311fda01ac56f41858f620dc43c5824d07aa07c44b9942b0eea22340428849030a063486282f907fd094e1ee821508de55c411d876d07ba094c639825f17ee09341ea81f1064e25ec473863704f1097e1188fed00d62b92129c6dd082a26544b48702847730d463a8c21189a319c6368c710f661dcc36e87fb13264f34ae881f10b3e2fd40948071188d08a606481090506099c244823510de034c052825f0c7a0c0c2fd8253045207b425d84d70daa207411d8c35181a0a848fd96712c2508ee11d96132ce2443211dcc0f18121b7438484148453085451f87730ba208ec87c822917aa303c5fe85d907e604348fb8c0b2ce2269a114c2cd24ca08a48fb42538506032408480d310de097c18182d304a504362cd88290219094e12f8215014a0a0c064810901a621bc11a8303147e1dcc2fd8267091211bc1ee8bd504a610ac1c58c0303da12ec604832717d22b2c035812887173034607881f0bb2166c2eb43038c7a0c0c08e86d50e3a135c1fb81e915c62b9440f8ae0860718f41ee877d023a1b54434838484a7269c1088215181a30046078bf90ede0c0c5f486850d2e301c60486d904a60e2a181c32718122b2c43481e909ad097e0648109050608d443780d3014a097c2778303134e0fa460c8c0506460c7c631869717dd0c0e27783dd0bfa30bc60c8c6918ce301463282a106460c7c40f830318c62fbc36f868118c117f647483e98caa047212fc0c902120a0c052825f07ba0fa2215cc3318e210ac60545fb982230842158bf88be31da43b78c708baf30346078c0b010a17c43cf458787aa1e8a2bacc73183e31ac5f983272379133e56a952b2c8512f641a882318e50d5662e8be50bb231d211dcc2d04763172064c35507ba032498544bb83da271a21bcad9158e1764572410d8f3e17c40864355814a099c2448141027a0bf410a80b10b760ef41bb962f07290a0e1338489014a0f740a3828303da0d5417e812486ab0f7410a80d3050607b426b886d10ca051c1238b6b140a5384ab886d08507051c133848901a6029410a828309ae0d5417e82470ba21f6c50243938a46172a1bfc2090ec10d9eab8947086ab0a0c1ee81248507051c1338489077a029410a837705060e541b3835486c73e240ad8ff486b313bc0ad907c850702944378267077a12240f484bf050654ac08c814705fa08541c982030bee0d8c1ac837f077e4eb43ab87b70a5e16021dfcb4b16c22df4097859b22450dfe1bf842d16862d242cd8397906a4b9a1bfc3f7221220d40978b4886c754ac5a28b6f16e60d8c2fc85b5275a2dc4216837e86c7031410a83dd0a5e01541b14393828e0bf41a682a926061d2c3ab87ed07262d145798b71025e10b4884439386b217645bf8b4d17022d8c097842d0b36441a1accaef15ee2bec2cd882925cd0aa64fe82a915f61754578434da7d20142141c215050645aa19fc15322490aa62eb85d916cd0a0e1ee8147042a174409883770f7216b4b174267846a21bc06980a5042a0f7426889e303da07a40e981df0e8a0e5c1cc82fd04ce081c15f82832b4a0d62133c3dd01a613444f18745073202940e981df05fa07b43c9879903d2134c437821504ce0aa472083590ba21f6c177910d2c1d0aa63a2839713a61e640a98dc11b4a36a41628c7d2ae208c447187291b61099e4e987930f32099a11ac0d3014a08541ee848709a207b40f481d303be08d400d82a90621099e5ed89fb1d06370470483f304cd0aa624389e30e8a0e6417e886f05060d642e895a5120a55c4a2e428393a61e4c3cc8bdb2c8a3a0a11ac3dd01a6121c4f1874507320e5c11a831084f70f742578023072a00d40904275890e09844f140b387ba0314059423b8856300a117c81f18bd034e1ee80d30551072631493710c55034e0698437039254ac11d822f0bf908ee2fd8239086e034c10a8ad4845f034c21b822f047617ec2cd82750476034c21b930715b109d60368ad884cf30ac619859b185908ee1ee821501a610dc2ba80c50bf61fcc4b2806d13360d8a0e4c3dd01a610dc2ba822f0422031406685fb063a133c094805700da01c4031826704ea08ec43688650506008c4ee89f513f20f540e493c104f50a0e0668215045a081453d87992c8908ee2ba822f04ea0f7410a80d3086e17ec267812900c603140388377050612bc11d820509961cac471428393d6166c4f742758bf603341ee84cf025201c40318267042a034c21b82750505099e1bb87930d1e132c341820504ce1162141c377189627dc62d84af0b0e08146298799099509d62fd83dd099e04a4031807100da12f406280cd086e034c435886d13ee12bc11d822d11c60a0a11ac081040e12ba117c33f0f3608442ba80c5019a10dc06985fb063a08541ee8001077e08bcab8823500462594031812926ba4c1c25d827500020314066834d04c20a0c437879913a62f6c741433f8aea0e4c06685fb07ba0ddc3f587930d1e1a6c1c28683099e132c094820508b2018c133c33f04cd1fae21b80d30bfb17ec2fe863983d22b822fec3dd025201b45704575842a0f741bb839507321d143a587472c5d10de21b810983be042221bc0a5086e031406489e4886f0f7409283dd07321d141ca80a5042a0ddc0e981df06cf15d40a04363847651c2141c3dd13c6) (ReplayFast.packedGroup 6 0x17e2033c3dd019a52c4093405387ba014c03380cd024d014e1ee805301d6034413f812680a7000422a84510daa1a64273400181a60f7404283b909a207b40f480530002063c1ca8233042a13a2052c9df09e5000610a825504b2033406280a50046000442989b90b3626b2052c281134d014e1ee80d3010a0ee426881df03a607a40f684d3014a08541bb80c901b21e0c09893ed109a081406680c505fa0424277818d03e20774029810c83e3054c87d418d89de1bbc0a981f082130ee426881d303be0bf410284d310c6217c42681e903da0f04084810d2a9607740c685f70b021bbc3ab94df0fe106360c682fd01da01442148051067e0d34b0795a50fb60afc17741dd8ba603b4154410d90a6008c10189bd072626742ec834c82130ee41e0826103ae097206cc0c907ba034c04283b909a2077c0e981e903da134c05282150ba204243be89a7068a21a41cc82fd021a03640ee8205077209840eb84ae83bb06342169109025e2bac573832715e906365818b47064e2c9a06cc3dd01a602141dc84d1040a077c0f682150ba207a41e080a509de036421684af04ea099417f8b4d168e2c9c36e9266821b0f7406980850772134405281d303be07b410a85d1019207a45a5818d07ba034c04283b909a204243be8399134e0814269886903d20434585418d83e204bc57c410d818a03341ee80d3010a0ee426881e9078226ec5bc8023064e09d459b4109821204341ee80d3010a0ee426881e9014a2d241ee80d3010a0ee426881e9014a063458141938f5e176424187fc831b0f740698085077213440f481ed014a2d1406983dd010a0ee426984d1035620742cd818d0b0d043608483dd01a602141dc84d103da0324269881d03a607a4086876f085a1ec40ee89891306262c9e6942b11a6064c1cc8787045e08c41168c790402323a118c0d307ba02141dc84d103a607a457b422f88f60fea116c5870f460e7ca29812f15cd064e0d580b502ba04bc5738af30b0e2bda086c3dd01a602141dc84d103d207b45b883dd01a602141dc84d103a607a457c80c902120dc41ee80d3010a0ee426881e908f62c2c05280d307ba02141dc84d103d2074c0ef81ed042a174408682fd077d043606983dd010a0ee426881e903be07b410a85d10356134c12483990ec61e1c40e8b7516fa08043c5810d07aa25cc446819306c507c687c82fd06b104261ee80d3010a0ee426881e9042a2d841ee80d3010a0ee426881df03da08542e880c907ba034c04283b909a6207426881df03a6029410a8109190e33e423d812f085a1ec4a29910912260bf44c583990ec60772084c0c907ba034c04283b909a6207426881d3014a08543b2810903d220743b281f112ea24fc5a181dd885a0942084cc77195211ec097842d0f6249fc12840c987ba034c04283b909a2077c0f4821515aa0f740698085077213440ef81ed02121f2406484d3103a07a40d585f115b22b842cd879f031b25f44a6860e821b166c3cf894b0c15042606480d3010a02941ee83b909a207a40e984d303be07b410a8ae3109a2b640c6823a81930f7406980850772134c26881df03d209241e0877d134e0d14434885f0732084410280c9021212bc13a810d0d1e2b8c5668ae515b60e4456e410d8cb61a82084c3b9002e075c9b440c9840a09944cd84ae816727a40114085819204241418267077a0f741bb80850f064fb408680b303ba133410a822d031907761ee80d3010a1e0c08680b301920424141821509ae07a40c6cad50ed22b82086c85f070902ce0698085021a4fb406481090506099c24483bd10de02941bb80b303ba13340c6822d87ba04a4066821503a1063610a818c84531b7424041dd81a6021408680b3019204241418267091221bc052821509ae07a40c6cad9086e2b441188ad4821b07b443284d681670a0c064810901a6316c059881d0c72135a059c28304ce1224064810910de31cc0528c330f6608d460f808508de034c05981a510c646f463540b3986631cc60f8be303ba264448780b3021a0b4c605410d97c631cc2ec87b3042a49a411b81e92c7e218c2ba40b389de0fdc1fc8863054231ac605832724d22fca042c215014a21bc13384890506032408483dd045255c404280b3031a30bc5ef8c691892319462b85d90be204320c6c0b3010a0324084828304ce122443780a5042a09340c682b9045a12f41178c5a849b1d9c3b98c4a84772b4421b823795aa2b84118c10d15c90636114818d046108b663a822d189908c60648109042a02142e8828304ce0f7409281e9097e133c973422d86aa31740868c70831b08541ee8366816702141ee82292ae2032408480b30506099c24483bd10de034c10a83770efa269c1cc8237045a08c41c284cd10d204a40c6824d01da2f6c11d424d8912080c2fb84af2c9a018c3ad85572cba1a8211dc5d1047612bc373899a84770184031854d25a106360279469013651ac13d408587ba08a4ab880c902120a0c133848908de08d443780d3014a08540f684bb09ae2074435823b031a30545eb8c23183e306460e8773049a2fac0f889730eea021442485d30bb61b6460b8c1b01da13dc353424d84623fb40358acc831b0f7410a846f2ae208ec0c68c2f17be31a46248c6318ca10542f88993030a4f345f7879f0462492c7f68071188506361ee821508de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2c759400d801a0324071871f1aad038e09d80c90dfe1c7c0718337026709c479f8df881c7010454688f6819b1c7c6bf400d82760ed41d980690632032437f837b06f2077c10087290e3e074c14f82bf1afe14841d98759102a14641da8319019a0becb51805706da0de41bb81f1165201ec5928b31164e2ce457f83cd08e210843c7824f07f224444728133120609dc9a2821d0426229c00680e3006e138c3fc8b2a83e30bec1bc837d011e07c4ab5934702fa373c0a2817f1b5507c645688f1067207c42548ea483e30ed41d983a9076e3a020e9c0c90e3e35fc064871f2d46395403481d307661d640648729102a1c7c1da83190dfe4c9c45688f1067207c42a182ed197a32dc4188ea4840304ec1da83b300d20c64064837b06f208046c082bf07660ea428c872909b2023c03d81ed262d08060ef80c902760ed41d9806906320ea428c87290e3e1364047807b03da4c5c52f81f185da2c3a0efc4490191074e6c08e2f273a359209dc0c90d1a11241da83a90c9a0a72066c3b507660ea41db8eb28193385c0348e71019a09a437f83b507660c646b682fb282201040248d4b01923942066ce17019a072409d8d4a83a3128c19c41c9a96239b209dc2711e7e37a2069c2fb28210336736871d00d21d641da83b3075220543988e711c2e39d409d83131c020be40698c951bd20ba426980cd1c7104ee73a8e1707660ea41bc837726de2efc2698e390d96128c6528ca7084e32b2069c0690dfe0ed41d9829f05f23fe41898c95194623b436588f71942209419a40cd89463272064c04f1cda251c33486c91455031628a9150810b2cfc2108b4a80d31c2c38a8e6c80c723ec007850929121acc27184e50aa25122029c65d1e65000602983dd0252000426384b703a6130c09d8053010a018c2288453087e11541ee968d024e0334062838d05fa03240f8806901a504ee02980850002114c22a968d0ba1014e09d811900a60f7432d938e83271a34345941882770f74000813b071a049209dc3dd00a64e3c06680eb2c4d02161ee81ed010a0492052c0a50296053c82540a5a186055481c4085814a07b4042800108a611541ee813b0fe614540e4413b819a07b404284e2814b029400084b9098a07b4228843f07ba049406680c5071a04ec0f8806913c637d41688e24814b07b41ee8125014a04ee0f683dd272204a2052c001018a033442c886d03da02140318451087e115420f83dd014a04a40e889a103be2c7c58b81930b161e6458c40a58002031425c81ed08a2114c21f83dd040204ec06280cd00021144229843f1cf6278c4f296c9014908060f687f300da2794b648aca8277000443684b9098a018c09d86a483e307c416882c7234d07c68d982cb23ed064e243827504b9018e03180d100a61a3c06684e2821b2ec42f940d98d524f22031c0530d1e0f7409281e900c5014e029968d0002114402980eb01a21e2406c83dd06ee043409284b7023e06163a9856e821b00d4086413da64222c2097caa1232d014e02984e080cf42d40a7912e80c71df43c9800107ba0ddc1c284c70972049409489e3050e2a42029c00107ba014c3be8385098e145c094405380ce018c06c805300020f7409484c324c9018e03380d900a6499411c806309a901a60f8820b04c20ada033c06704720364029800108a211541ee818503da01a4093838d032501a60008185096e074c0f6806704721144229843f08aa01c4034812f12aa116409e80d390de034c4f1412f800211440c28119096e074c0f681ab00ce08e406c805308a610fc22a83dd07361d1c0974193a82e03265908b1f163603241cb412fa82e064c2b595cf16262b2c57480c9025e448a0c9cb21163e2c8c5748b1b0192207c0c94185863a019c11c80d900a600042288453087e11541ee812502521364062838d00e211bc244848b090e04f4a0b831d0309019e11c80d900a60004228843f07ba131c262812502520334062838d00e2018c100806710de07c40ee80c925c5019e2288453071a1314263843f08aa107c0334203a27e26dca1f41f1841607c415e406780ce45948c6914905a2032658d8b1f0b362c5a033c81d23ce019c0a580c904060b44932420396422c4c58f876504a1080600083dd098e049425c84c510da080209dc00108a211543cb813a8403000422884550d3e238c09dc26313c604ec63f80b883e314940114185961e2c845898b1f15d22c8c57e8765103e06120efc1df161e11e4589418d903e583206cc18d01b207b4042963a83bf2c3c58e8b21163e2c8c36e8765104258320eec9d926f1063e29185ce831b03640f683dd28ba048206cc00108a611542e8968d0002114c22a85d101d6114401a80d9021b09fc22c40d98002114c22a843f06ee21bc06c81e903a612dc08f84c713fe034e4e980d281b300042298455010a1742029d4b100a502161ee80d10249014e029886f00021154228890108a610fc08681ed03d2074c25b84c7028202144f180d38f261e641548dc11d3e0364069410d87ba04840688914821323c419d40d981b204240978ad9106a2b8a084cb4b106a2d1206ccaf3106a2be2069cae1169204bc57b40c99312260c9e6942b019221d45bf8b73161a161c5b140c996922c0c5a185871689019e5648adb04362b2a029c06700021144029845901d613a2042c8f51202) (ReplayFast.packedGroup 6 0x8e4138821c849323ac7fc4239a1a2087486890c904720924863424d808258045019344849314a438f8139218a36846cf83f1272a38cc00780111e261abcac990c312ae230a11cd0d1219204e486280430862144c01d90370492435438082388493222c8679405219508ee17a82be8473034c7c9423781ce049211ac517088d04e609c90c884671984118d4df2b262a52117c6a90e22248209cc13921a108b62b3845a827304e410ed4b11dc104e67c9821d21a608bc09c851d0e6904e67c981391dc208c4860821d045a434a09cc1390a2a15da118c2e502724d3c393866129be1b542e090cc827304e429f80911dc23e4c10e90d329d608be860822d80d2539486141398e4e04e210ec52d08661e8410dc53f0d5214b43938431294e194c47e801105ce0d041a984e10d4e1edc25686f9108e52aa02fc04308ba017a109c51309c9081601d86af296a194c27284e90d9e1b4c2b2867f0fae18fa100c2e51b6507c6249949683bf124c4d941cf8ef6136a0e4c77d0f9903de07b9618819f154406741a985925ac209ac2c52b9104ce14c9468825314a4287854480eb01d4026804b13a101d603a8077050e047a090c60102690156071800d00aa0484094809106ba145422f854910a214ac51983b70766069c3ac881b0ebe16041da875d0cea00346ec8e991ca6077c1008132825304849c88e648243072401b800d0122145422f84e3001a02443a683b507521d7c14c855f0add0156071800d0242015409493a10a2635046c48d611bf237cc94e892d1bee379c6f6916d02b6368ca9f92ab1b8504a6090803b0a2606a202ac12101c6144c02a8129007606a642884311d2904a6289800d02524a746a94129876e0ea40938d4f1a7234d428983b31aaa50540e78d470ae604a40d48d3b0322421464285a51739073e006852908be151427d80930bfe00fc69f8dff02020d3a094cd551a9e34e469a8049025234fc6ff81012a9d04a69558d5280ab04840718513001a0ed41db837906fa04a4049966908be0e3c2a48a370c3e015428f89250076084c0a181cf028904d628185dc8253048409493011baa0484289821b02520edc1d98135034e08140f8421b828e37fc0a589171b7621446c24205801a048428985ff0a8a147c1da83b70a520154492803b06fa0de41d98135034e146c0a2875908fe206c3ae86750402084c1028b9717462e845d4847d0f6620b488042139d2235dc6cb916d1b7507c60f88e79040b144c4288d9283e308040e188d5264207c2100c201031206046bb936b1ab908066bd8e9102fe4dac6df41f19cfe129c6b94129826a144c10083b7075204a41d981a706ee0df410282130076214406a814703e1084e6ad8d991b2e54fc9b5814b1b0908160829415076e0ea409483b3034e37fc0f8936b040a36fc6bd817f2aae22fc2c48b9c840b54fc6ae92d7271908061db83b3034e144c6af8ddd1bb221449b58d8722da367a09ac513001a0ea41db852b253a151430b8129026a39e46ec8d77020a174c0178e530a0629040be817f26ad04d63a683a9070a39e46ec8d77026a051c0a589171b7504d608285ff0ba604d40be81f5ad52070a09ace9b001a1d649ab812d02fe2e945c18ba31732167c0ba8833173638ccb198ba68243038c09081352556399209ac0e3024235b46d78e65274237a46a5802707520edc1bb837d141636340a7916d014639ac30a82011136227c98e88b5026a05f410284c302de07d2102c37706fa282c6c68e39070202ec0818e5c8403020c160846526fe39b2090c0971ba2352c6b6820100824e840a38de9024236bc732955511364f44232892d1cd9048604b8e651a9637441d483b706f20ddc4ae93050242363471c80ff07022ada100cd6d1ba20ecc1db89171b5e06840a5817f158d07c66bb8dd91aa654fc74841df9cf215cc74841d38fee24d2099cc8b191a1b6464440e39c2e038c2248de481c70844071813303a6013c4a394b101020bb20e9c1df114e074c7098e2b1c5e0ed41d98d650632558c9c58dfc83bf35949a581d31c5e038c16083b5076651e418c8dfd271638aa0e9c13301c60b04006802f006e359470b852d0a2a15240478dcb00de251c988803f1c26074c453889d010638840a3814b256d074e1bc837d2a76021c9a98da702fa4c2471341338266385a09dcd111a623462099c5130266384c294813b282a13ec00784311c5504ee289800d253a3882099ce1b0a260ed410883a9053a350c006874d07661d541db837709d6140c0998e270a5615142ff86170c320e1426c8dcb0252508c08286d7142e2eec5e48bbd0ed60f42099c3b70ebe13ac2c08e1b1a86140c28983b504220ea414e837719be15cc657821f1a3a194c71540e39c5652c47158bbf1bfa350cacb8e2f00d23592064c5130ca61a82006c00d019238ac064800d0e3e385a006c00d0582038c5df813305861c7c700413381c604cc38f8de881c704cc064800d0582038c6fc4133801a0b041bd83771e7e1a349b940e3858606d470540c98e5a0322006c00d0e5a0034064c7211cd901a6a879319299900360068e2b0e3e0322006c069001903365968b3510522ce2034c0c90e3e35fc06486770c9a032438f8d57076601a4064871f02760ed437f83a9076e3acc020813301a5003606480cd076601a41da831907520edc0068d8105f6)) (q (ReplayFast.packedGroup 6 0xe92214c74b20750a5620382e12bb9021e0248189010e4a348ff416b80720e34174816b0529108e83582c720f1086649e815904311086210842319ce209c6724423905a20fc676442199d233ac4148ce288372c7457e8327161d105623183e8857f050c01082be880b1ae42818a65125d0ffe17983fb85d61abc36643f98a1252221f4c5c729550e0e24c86ff06622c12147c20705ba5afa11ec28f006a01eca0c83dd047908668bb893c82f31dc410c838311fe05e21eac0f50bd50d461f0835109a505e618f817887a316ac2e643cf97621b921e6c5cd025504f6080813c877f07a4998411387b2114426940018226000209ed353027a11821dcd1b912bd0e9637d849a873f1c748b843978e3a1f4436643958c821cdc32143918a36151a1b3c067028e3b1c772836707223ba21c9c2e90da90e4669e8d3b1dd6187ca2e856926c2197482a944f0b5a48221c5d45d26c25154543436780ce051c09c8e3d02b20d9a1bfc2e921210d9e7638ee31a7a34ec77587e7031f15a40c786ec85031f5c3f194df0cc215941bf828081a71abc170836680cf034c0a7806707163b92070c62101c10db69fe871d06d90e2e033814f296244721c2c40508cd0dee1e985610ace19a4027850b006e146c29185af06f24c44319876086ef00dc28b967f09c6191c32b85612852396c2e6436d8c1a5652033c36d029e02d40698ee92962019a1b6c36d01a605540a78139016a051c1bb8d3b127634f477587e70e3e292c290834c86ef187c28c808f286e422c19e85470a9a146c38f8a4b227644e489a93f717890db60aa814f0272187c1b68519011e153438f912686db053c0698ee68683146c52542338e3e1532069c14f04663e7c119814f222e053c0a3815b02aa04e40698233068236e46da9107070a449a1a0c23301a605540a7813902b6051c1a0912701021abc883936f05c21f9c54a8a4b0cba146c2d68db924110d8e35782e12d990d060a7823321ba08cc0698155029e04e4016834106c644a408d90f7074a43a21b1c06921d10d06280834106da0d8c8a880930726438a1b6c5010c3e11fa1a0c5010c3e015c18e83410dfe0d8c68795c686c714b4874806922510d0613882d10a025ab419a847f21dd0cd616882f710fd08ce0698155029e04e40ad8147068208cc1b18449020600b419a953706f6223c86b90e507160e94a21809309dd0cd630f8041020600b42818391066a43641b683772d5d0e4630f85292886024c21990e100820e4402d827121c6391c1c9c06921fd0e4602090ed074643f21bdc02d0722510c049837b21c243b41d290fc8723040c01695370c3e0ddc3f38a4b0a3610ca1c5d103280a28d402843858fce32642908a4a86c7056c0a781550272034c1a0823308920d8a1bed42912d90de63cc879709f10d8e069814702b6053c0aa8139068208cc016836306f20dee30f833e86f3187c08183352a6e223c9908379280a28d49938dc100a20bd43f382e10836292c4f885672c2d0de66d591031b5a1f9c1708a4b06e3183448043358c3e140c6d591031b5a1c7c19a436382b6053c0aa813901a60d041198041020600b41b1837106ee016ca1a82710a0643621bbc88f222a140ca028e0286e3187c1aa90fc86db1404281925721e50d8e0ad814f02aa04e40698341046614a430f94430a0e024c2a286ff21fa438416882712d5a391c89c42339c720d8c887823306da439c170911c86db0db486d8069223e442c88e436d85d24472119cdb11b5e0db48738371046644721b8d0db00d2447cacb911c86db447435783678ca62a521b1d4052236238488e43598126510a1aac72d0a2659a21a0c0d302aa053c09c815b06aa0d641a094051f3223847d14359829e3e921aac0b514710d362d685af281e1b321a0c61f1f4a3e6c19fc71f066f14a41e740d382aa053c09c80b522320cdc033912321f23e84020871f067e444c294850d0a8a188c89984492216437c898827105a21c04069433fa80a44b419dc619067314ac2194337829e446405a83370e4e019a19bc155029e04e488c809308be0e3c8919113280a44b219ac7e713e2564c47e43138b5a16bca2484e10ace146c29094290cda18ec00d84fc86071c44adf42fd8ce618b2150d42926ed0a1e1d783ab034d0a0e01d856908950a0617493c684ff1e0c1cc424d84e200ac126427b8f6e2a2a13cc5ef251d09de284856109c109d624481a684cf128c167833881bf16ac06f42658b6e04fa10dc21b1c71098e38b8299011a510403a421b8436481c79c421b8436480ca72811c8437086c94b8ff300d211248df421b8a261e8423f821b023909862ae842284bf16dc7fe425d82ce16c43758b5d034d096601b874884ab58e40c880a32ac1094e0b495a0843b0874168914d089208748c440a9935e02a44e0421d8ca60872128c52b0b66149a10ec2d3058e0b44160821d22b20b0416882c705a608748a482c105a20b4c163821d22e6091632f8252846308c4639883118b508c6415884318bd087610e86af0da62a543f09141007a517410393bd276e091210ecdc7227a454c6e4823082730944861821d058204e486282d121824344129c6af109e081c330803d10f5094610e8139058e431210ec21d21821124864421da1a252c410e90d3219204e4127c0950f4108e63c085530add08768688139218a) (q (ReplayFast.packedGroup 6 0x53ba05bc70b03fa3c9c35488fd040a084405b959b0fce1f849269079073a38e404c940507022694ada9250840b07f411d8f2683fb07f405b820505a200bc354870b0ca6566c47e858f1da61f243f38f5d1c72056c25183810106243421e4205808607f41688211016e1aa438582052b2e194c47e87e70fc21f5471c82eb01021adcada822123862244447889d12524f440ad95db213a15cc85042218a02140c2708561044107f611d8f05016e1984ace8241071a3b4c78b8e3903fa3ae211dc0b7040a010c354870b2b2e23f43f387e1047637a48e7905f05d6501404086b70ad6474a11dc6a90e1623f43f38e390faa1f84acb82c10cea53ac3248501044208ec0ad874b286908ee6c88d8d0ec108867308e5d0ec10816acd80b68337067440840b7a49e02dc80794b10132066c90b820504824742102c19b242e0204a588f55004e39a4732870b0d5213ac138803b0ca623f410284e909ca1adc3c086410aca140453492d10afa524c1cb87b502fa1894154419ba9623d540248e691cca1c2c354952f115200ec32988fd09ca216c48492c70a0259e435c83c712de199496891d104d21a7c299819b09764a1205bc70b0d52493c84f9597296223f47aa87c9201e02dc8e882df0726485c71c81fd82b65b0a05bc043058200b413880b7242e0b8471c815b0702020c451889b11be2464990822108764c9c0fe83ed047502de138952f074602dc454429b93020a6c0a240b7816e016a3afd40520191d7651094ee8eb700b40aa94d72a751d56024953b26a6446a3a9c2d1058e468a3a6c50312dd1d2ea0993d0896b01fc25a440180fe556211cc2390d990e4e35482e929810e3617494b2861b515418e80550cc219d4172828d0e4249d4a5340e78cc2039a0e8c2d303a10b760aa90b483e305640f8428f82aa42da140c15b00ce5acc08e41f182aa423a0cdd4df0ada1594a8f86610501046608c819a81f30b4c163920a81cf1f9c1c940a9871a00e404082070d6a0b74a10828f2d2222ec200830d03e250ec05480e701ee03e2386c147027d18ae386862a8c5b515401e84e90c5a564210ac80b2509006e95185170036085403e473582c2102c0a046758ac2537a0e4c7210e6a116447186ad0d5619d4534869f2a5624740e447498b564fea39bc0132c791a663569574848353ac01e8655040e0b7c35782410d32530238ec6af05c25a2a384c17d144d1c0e2d88a988df30b34028468391c2058c34145f981020c2423a85f924dd1ba676594b120cd183e307817a8dcf52540d346e58b62038236ec38102b602fa131c717063a015414c803714fe098a207c40f14251b6e05185d083370e6c493816d015a066c2c046d98e3a374a368d4a92bb51b3e2998049264224a4044935105ea05f437b947728711b2644794348d4b058c51893b285370a6c2fd46a385e62c7234bc5b3289259fa342c5c111f91a0e9f286150332573c078916f0bed19fe3298f2e8ba301242e84643861211d498782fe8c8314cc22a85f90fda19acab744558a66115231fc31f19dd18ee1e183bd03422a12306c9230c1a25fa14ac5b1052918e635782e115290a560b482948c6f03fc7c3462b8d525382311c5f1034a1294277439f8ca60e7a23cc03108f1183e16c84072d39182e3d482368bdf15944db94488ad71ad429986fb0bdd089e01882cf0ad5002e00582268bfb02ac5ae8e488ad7055c2b545fb8026560a2fcc5330f6e17ba230c461111d081617082048be312847fb45ef8a66580c9a6852685c70b6c36841b785ca537c33085612b261b4c3ea81b6842b145c14c80370cb60904b47824305c60852140c2e905021b4a2f5c7970f261a8a149c2930cb626322eec2e92cdd176616494788baf5a547a145d1a61a53ba2cdc6a90e1a20122c7c71d29c1162e3cb8a3c8b1316b42b0966687b750148b3439b8b56568a162d463284a0b12161c501088d092617c8271058609220dbc241047e08243c4876083671e241ed839a835b06b40db81b3035e2e322c3c785276115d625896a30c9a11f433d9363238915ae1c08997044d155e2ab856b1a1a1634683456b8b46164c68145579a0233f42c78cfa8a4b20944158b7c8187170c2e0846c817f030c00180be8a470a1c78081a68a3f29ac3f389788a2312449cd859089ef15842e544f38a5616dc1d244e7810214ac3088527128a2a0464b44d3954a1346295842a80bf009c02f44cf875e4e02266d19101fe42b2262c3b1077a134a25fd1b9118912f61d683db08c912ee3da8777299d12e60f69330890b121420b44af895e0bec17c8fd0895f3f8418091f2895b160407a85f889370c54246884e892f1484ad642958d5e0a521cbc6ad072d0b1616289d481c305bc070448785ce1f7206fc61301bd032638f80c8890714544674463905e118a240c5ab1355091629586e883d30ba4122400183d200021a1c52d0685086e10d923888fb14549b242798aae09e223dc48b139d02de46e80b688f30b2444044718a622952237d2ab1b6d119653f942288c71bfc68a43cb8c264dd20a4c1491395031e1d480c682f30f2c0bc4317892e0c5a230d32112521b6a187c027061d096e12d867488bb1e241ce445b8016088222ac5b51075114e027804b0b0111461d792408897013c2884437806e16cc3e792a509c510b603f85b128a110ae2d585670ac2) (ReplayFast.packedGroup 6 0x195414688e3010a0b9432c8059007a537c94c84592a3a159411f86c71551021632a966f0ab2177416f81e50d9a1ab4a5894df28ba5154ac9809907620ef42628399082e02120f2d66f05be01642ac83150caa0844a5888fd0c4a0264452918f16da2cb45b88b6916e61ebc1ca882103ca08a2193cb0509360e0c193449b96a60c9459941e78b92079c2e7418f92c2126c6ba405f831e46846974059a216017c72880590c921c2c35484b488b7144422d8b7710522dea288cb7316de209c5b644e78b6a1a5a25ec5ab09cd0f7e1ef84bc886f16ac21b44138eae104a131c51704c510d63cc858682f310d40bc44f58b6649da278d3dd0a2113260f4931e88271d3c20943138a120c4a12cc4dd04b112d6a5f94df11fa09043c084b50ac21f543b083c1878213220f2c91b132507860f281e100f513261de83110b150c9e1938b28847f54ac33e8291047d11d64da863f19550c860f181ef0b990c7e18f847514320c8450d447586560c94515431f945e287c18f8a468647069458d8323165910e642589ba8837106c21c8b09063e2cca231cb7716f6207c5bc445b907e20b45bf4439865a0c8c57f442f8026268a042c0851c710c26184842f108220bc5bf442f96ee20ac5bd442d899e38fa212c96712360e52194c329187e2fc41928c1c86531094194832717d910965f5833118250f663e0852516ae2d52184cb5316aa209c5ac408596820214212842f16750afe52b8e38827f242c09f413b9a2204ec41b84631066345a110c46b08d20f649c7418f8f8a105a02cd4b100be0afc6f491c71bd63c142988027096a10b402c91af1f7e010418487e7044210e40a38067031e417a21cd1af1bd6020c3a9847512fd088644d932104420e84a9791a2861352c415f8f051f7e010402c8099235e017c8e384b5085a436c01385311c724ee4169889b264208849cd83a108b5016615f805f238e12d421690db29623c1401385311bd21c4411783091f7e38e48d189490082054c041889b2642016421c8220857f1aa438584b51c1a017c88594b11e8a12d438586a91c720afc921809904e223f4acb959b0fc21f6c849839d25660e042518b01167a3fb41a842bf80be442c71c82d529623d1425a8fff00821c2c01586a911fa194cacd94e50f924ab4849920d0702056c3a882bf221e227c11d84bb90b61404a1a44b580be442c95744758582378c1b8430987420c2221cc2f50871116e17589a08873116c9cd801d0a621aa4b01957f0dee202c339865d0871116e9cd801f003a14c435496030d9a1f843ea9175087316ac3b085790ac2156a09bc2c9026d0c2618482db27750e4e46b88d511924c84a1e420f841e0e4a1e2c15923810e4e01984b486131c4416d84750b2221f2181c191235a0b4c8dd40b78702056c05b419185aa0b4427740d980ce3ddc7c040b788b6030202fc0b7297e02dc9c9805f0322403a02fc19101b238e405b831d00aa1c4435494e52962194c47e89490606051c0ad8e691eaa427c05594712bda4b1c28d85bb0a064a14534805f097619ac8ca4303a9620c0c9e88f548607540ca58889b25a224a47aa86b9258d0bfe2b4851e8323064471c82ff1f623efc0ac802f05aa020c44f885b29623ae43a1900c85ff064417f959b12b50bfe02480d900fe1aa42d880b70e225394acd865311fa25242e8862b11364c844949351264e05f417a823b0a0213c433282ff0a2225c40a285c72c8108ee2d884e509c2004c2e395ec83230364354807f2b6a38e405b831d00aa1c440c889490476226c15f815b0606198c7c2430382c616c40248663296223f484e869f20be41ac8508ed32bda07fc35c809f110908ee354807f2b6a24a411d9011201a1ae4a588eb8857f566c2e8423b809216c40b193fd00fe02dc388932112524d44993817d05ea27fcaf5851100260bfc332939909e106462d8816327fa5a5c38886a906120b6c25594fb057e0c0c3288645041610342fc87970cf60f14264836481b3036488c8e3901b2436c16a802f016e1c443548191284e04e4041889b1142236c7ce8929264201243aa9351264e14cc2d5817d05ea544449386f72242199425284f50ae217d42ff81c70b2a445a0c8ce3901b2436c16a802f016e1c44354823b1f3a1b3c44d808300ce4fbc81e40d9832202dc1c980d90872403c29980b70e221aa4a53865311fa00ec27484e50ada14042cd9389250910e671c8949201e054c00192d083230e4c05b80d90872064429980b70e221aa44a485d111364c848079511264e140417a865311fa1384826957f0f6a52aa08fc11f00f90366388830905b6190c23a930f10fa03643208a928727566c1c9469f805e00b482f43938d520e4cada8e390d3e509c0b9899b2962025a34fc3930d5216ac299897f1c7202dc38881531292174444d931d0d9e3e148d58fd08ba3020c9e8802f005a1ba21c9d59b032108eeacd823a800717449898003294508ee0c8911b207a52c47729405222d064605b8e390e221aa4a5394b129ca23f416087c9032240447c2875f1d7106461c981911eae474c85080271bdd064611d8191055223342818ed28c8333fc33d83648877135c57643c78ae6309a1cbc06702a640f21c9d21921ce5874835438d82b6020a154c0490eb908ee88b961d2139088686d94ef23a5081616388cc816f52c405b41fd8092)))) (q (q (ReplayFast.packedGroup 6 0x4ac428b803709c615843e7868d0c8e195c428816f296200340f790131cde4b2c85192d90c0250a41bb87610ae6236488e829103b21cd2199c4c70fbe038431088730f2a50a2004c009057f52c492940098012033e03a82bf238a045c06786770cd1033e285804f14a2033c1e942bf8d1a19a2004ce3929620afc28b8333046a1f3cb0982f30cae0e7495894b10a2e00dc271823500ea1cc496580092146475496c8373070215cc66142bf8a2e52c403a8333046a1f3c32b839d05e6584c71c81ef214647541c082bf16210cce9c88321a9624b4a184c2d302390a6e2a885c881770e040ad80ba8527058c89c429180f6506c39f41ef80b21c4c96f4075a96201d20afc2d3005a056c9aa413b8c2a058c0cc89ff01be07dc9d984110909037e30a819913fe10343524075a4a601d494c80df00ea04ec737850b009e39b401b881d23aa0b4428892d306f63fc43e783d30636428c32b86330ac206cc15f87611cb605bc1e6832102be1e74524829082775374a0540759cda00dc06f881d1cde4ac4149940b0a2e4b4c3e784e30cae191c2b09429289249b409d8075075620349d2845b061217049d1413b9cde145c3e78e6d006e138c2b094490cae191ca149391214608d48ea92cb2026037c40e82bf02de0ddc72d85ff0c2a07640f781eb02be4b6409d85730b22203446c829b22390afe168811d05e60e74251815b070259640f18cbe852708d49698e6f1cda00dc06f881d052605bc15f851727220ddc03a967f09c618542e083ab096e057c09d938f14910afe95892d3052605bc9658e6f1cda00dc06f881d0a2e0ddcb3f84e30c2a07ac2e0837325b2057c2314293a5a6475416892cb01be047417984a319ae12d408e881d03de1ffc6718c090c02056c96c93ef214509be0b7803709c615843e7864706ee512472d81eb03da0e1403a415f82de15843c287932a564e9432383a909821d841bb80c308ce102417640dfa962037a08cc49f04de0cca06fd25325be156c08c80091c72037c96940098012054c0ad911d02be428a004c2d325ba0a4c958852f1cde404c73692d31fe2428c01680831146226c4419321268a002499d921b08560f4a149ce6f202639b430d9347114e22742738e390526051c1bb92d28527404cb61921b006e0afc168829323a9139e8099347114e22747378e6d05a6139c15f815b25a64d8485142bf810600b485193ef25a505860cc816103ed04662ad92d329ba249c0be901325620f2c08c93511112428c4538e39057e00b444e93b4857f38e44388397057e046601981188ab752c42ad418f831e52422c3d4491499156e002925287f7059c1fd452582ae12ca28fc51b01c113fe3cb84fe872705a42d88392807300e437544b5ac261a8a238cc5918a2175463743938dd62d743d38976807316c403f803902ce2d74373414d829a180c1c9899e87f7517c5ae89c5034d0ed61db83b52bf50eb6026846487173b6c7b181011df509660819056830b1d140c24227875a0c62112c06308e1001696c838b23aa0b440178005231208949588259006e145c96993910f9e138c96590a30c7a1574301857302aa04042ef8083223a228c44f88a111be22d446d8227017a12cc08e809f02fa298a12cc225256246242928f58844b4b4c12c918923aa00bc1688f5904e2516c28490a302aa03fc04188a3113e237c42d88b504460024003822504c202f2002c38b23aa0b4496f8e6d1cde4b64969800525620fec7ac8037259615cc9c885172cfe428c27187850c8e50a40708e3905e60e0425a43fba5b24b7c1c592d3000a4ac48ea827125961ae4a54874c800b475401782d1000a00dc7f8837b009e142c1e990a301c2404c0d98e3905e6056c04196591136058cb29911c800b18848ea802f05a23d64138945b0a120fec8518e3902b60e0404188a3113e237c45a800504c202da1c5d2d90716462494c92b10a3e149632592ca8a3f08d47ac438ba5be39b473792d925a618841c590a325324ac411a8f59280a4b2a288c08105da28ea1c1c313070513165019434896b159c1b9839d1985096e34e825b0d4d12ae08089c91ea50dd61ba80be89370a1c46244638ae6347c5e785a91a4d03460688236836703ac0d9807885fb49b417e42598a16026c12c87ce88b300dc027850b293e3fc4b35935e87f7588407084c710ee0c4a1e4c5090cde14c4a2683f8876304ac21a43998016160a1c1d3150a4d0c9e18e805505ca51541934365ab26247a193c6610cea5472191ce332cc20fc218dc66904b309641e942e987f61b52148c13b03de118a13fc65d0d99090e2b8866509fd08fe8c788130f7e149a093c1271ff108a669586671a150826a9686dc824f23cc37140ad9a5632442ed8d20800352c4000808585be19842554001815a54f404280ad0fc21f9c3ea800100b20c5404c93f70caa00f4a7594df0ac2171c2e083c908b6069409393ed098a564c3b0862d04121a1c1214127864e07ec5148291024d079617b9232815b000404c808500b2079417494df0c4a4a64a5588a5136202b20f2c00100b20c5404c80850caa01649fb8625114a08fc5b6845b064502b629a87b680030b9404280590caa0a349cf88e303ca4a9c11493ed02da00e400080ac84530b9432a84ab0fce0a3432c95a9273e22f41b2831b0f5a09fc00a816d015a158c0f585ca83cb) (q (ReplayFast.packedGroup 6 0x153438f800d067a1a94326847d0d1a1a241b9807b01d6419c84082d12c1e367413782f280ef023408f8077005a52c4326847d0c5a191c32b8561229a03340b09169043a377c8bf8de1268e50a4453889d2696020ca87814700ce456c1bb807f262a14e42934161a2d204748bf8f3d0d4d0336046811f00ee52c4326847d0ac2195c36b862d005a14649f38373019a0bec10e8ddf22fe37848cd93470ae6229c5958b19113a0c541568083262a019c140825709a10336a58916880ef058428c861f011e153438f800d07220cf4a1b86a50dae00dc326847d0d1a1a241b9807b00ee03ac02681e102de09bc0fb83bd063208c417d80cd1d4d08c60d28e151ad238a20f0c1912839058628c861f011e153438f800d067a1a94326847d0d1a1a241b9807b01d605846fd826e82c3584ca0e411f8012045ea589188811b1b5c061808d2962428a061c2990a321cb431b80910d590236a5886b7063a01548c480c305320234a3640c3811a0a6408b84c302de047c01b851709c601ec14880eb0b8209bc0618467077a1d3c20e411f822e05bc261808d05321b5c08f807f0b62058428b85352836050c53b840b0f9e44ac293411f898605bc04686d700ce145c3e7840f06ee047c34487990aad047e3e7840f06ee1cac3448795046239da08bc08d053238e416a815b0702045c28b85d703c22fec08f82f0822f38e41c082d5011a0a6428b807b0bae045c01b811f09c60bc49f1858d1981047e046933509aa00dc3e7804d09c61584737811e8d6f1b3ca5886b68d9f024404691448d6f0a6436b91d50a321cb431b86ad80f61534235861f1bad1a9e0179636817700bc05d46a58dfa0022339c6730e4e1f2a351c52d00b100ae015804104e254222ccc1052aae166445f46a1895e2ad22ccc599096d12ae4e484ab1da5115e22b85568d2f062488d45c58c061712343d28d096519f6295867ba962144c04a96868ce7145439e466b8a5213f4a2b800f2cd9199639680912da900e603f85b1007248044ae465d8c3a397a32cc71f0a265a1c2a6865307ae1704722465588be003429486f52b76048c2b0856713320e0c176865183ba2aca1ebc51307ad18be397862e8c8b143494e46438e5a1906289929c8abf1ca430e8d208a7714ec29c8d2089a35064a0d82bd14ee0bca244c4d108f90fee2d883fa87a318441e8446b88ca0fac2af4469925a38e20abc10102ad0c1620381692d6649e453b846b08d2122418280af13c518fe28c8a3284f71844552827b07a10f6e8af83db1de118de048872d0ef118b6289864d0aea5a8c3088677252918ae289829901221cb426a807b009a012c54784648c4b490c2818f268c1b02041c1460b996e16942d18bad039e32ea2fec60119b91636662858d198517ee7858f071e0635a478845f9898a424c2ee90a08b6716cc2fa45dd94424d1a2edc16f0fce292a18bc701288d07de30f8a4b062e11ec0fb43558c3e0d520f9c6150b56058cb4b819903e5131602084c528f9176698a847289db180427645d18a5e48da2e7d23d0ae90ec636383b08833124420c8a0e8b670c5c2f9459b8a560e822c5c7270aee23442a6455b8c02346a23ac4750ab5161e18e82d103ba29dc87041dfa4f229dcb5983050bf60a1c0ef43a792660e9a121c6e10486178a1ccc10107310dd639294e0823f195c28b944906ea047a207c0370a2e0a6426a933509c601ec53f8017009a03ac232826f0c16073a1bac307081d055e0ab852507020dd227bc7850749032e01d80cb09c509e62bf827909ed0fe61fc9415079109de13b85670705156e2ad8cb68af7191c9ac42fd82c60bf22add47f19a915662ac8105020641622acd0af01fe464a298ca810855089e113951282bf128c0af4511909e25844bf848d29fd13fe3628cd6883b0b6420e44f58b62059c2fe40018e4215643ed800089cf054c1b344cd8fb61c9417143838a120de41c143c991f60fe4284800f002e1e64271937b0791131e0b786f08983564cad3448580ce056c242437b82c60bf432b862106f50bf6284827709c229342728567002629d2142c28505f912de0bf94fd2aa512d60828636893f015406744878e421832242c11d08b7130c22d420981fe0822237c1690239118e533914886c314bc284835f86f20a26284852f08561bec27184e1002613d4a24427da72a0fc400893fa83f706644ff41b78c2a00f417294df0cc206dc193959329420d841af827d051207dc4c381fa81df5acc53b830701dd116e16c846e86f70c4c2e685cb0fa615841bd44178f3213fa1b8c3710b9910467e182cb1fa903be07781a685fb58bc327856d05fa29a21e6c301288d0e1602885d91e390dee2c387608693121c48e865d2a3d0b8e35782e2866714bc37d4259899a041412c430b8a120fc432993cf0d4d017e20b87c300bd0a162b28c9e844b0b6c357803d0cc22584a608349297508368d494eb245d082e1a986d483b3004c27240cf83b214c42848379019d076638b85330a120fe433783790af615e403186f30e0a202c14294490d41033e38b85090616089203ad36f05c21abc38e8407057a0084105820d06321cec1de83ab0926289c3f18e7d0da5002603a8009019e0c84a58800d0a2e1f3c32b86470d120ccc398800d0a2e1f3c323803709c615840ec81ef82de16ac3ce86150a662a0472d41d9a962) (ReplayFast.packedGroup 6 0x4afc3808529014e4be2156cf6925e600ac2188103007642ca152d1e50a263c248f38041004e51f4218871f1152003c01d885b1212418c35c81032392016c29484fb04d20c2a050c2fb011e173c23e94b1286e0dcc97986d7257e4be42b987f716ce02845954239811a01dc133826f054a46cc9318f2b00d247dc04082ad248e14a411c9264855b501483e803b0862499211cc65307ae1c7c35788391c6608e2152d4b124c90a4629484fd09f619c4a64830b05030ebc14e426f811a099c03b86190a5610cc91e91e71ed60a04138826e85031864295843324c909be02082fb05a20934a0885010dfe1512133c08d00ee099c01d80930e5a18fc289845f08620e3c27183731ed64afc2818b5b0ae64bca133c09300fa1cb4289845f071e201c2a4851d04ce078639683d7294e078447e42679ed64bcc95f940521690986081830e84af00ec218424381261cb41c7421f900e5a1c7228a9303c304ac093c2e7295501f636b85cf0a2a11f401b880700fa1ccc3968299039e0eb2046c077230a049c03b81e1011a002401d924f1eaa09349cc92d2811b07840938077043e0232118c5090076138c272833314e1087e28b8a3283c301dc8e84127824e01dc8c2412780ee049c84f800923a2493c0f58f54824f01dc8e88321011b3d54034921729ca4b4a03bc0770dea0232069c72d00661ccc14c85190c6e0244026846b00f503365528563097903060138a40811b01dcacd945b2312214428085690dde198c96c911d05524ac203bc0d3011a01dc06080cd024e078404a865920ad078601380410a26187c0f082fb049a51f416882710a06229ca08889d0dfe1c040418545028e146c2948a4b212e1f6c84d41e18c3e01a436b906921021c7c32983d70866166c3578e450b1e1584294907f27ee06942be8d6920ed049e289905b2092419ca3e861f0e3e10cc454929d0a52242483286b920b9033628986d71d92187c76d871f0ca60f5c2198e45253a158429487db27ee3b642be8ed11ad23b7a060c0d30a26023403b80c1020603340158127012a19649f3865507b5049e020821d020600ac27780690c3e049c0b7861f01c647ec71684d324d645b4a0290fd24921d04ad382fd0fb24a0a066c0c101a6023403b80cd012a19648a640cd8c3e0334093816f0c3e144c8db8df91bf6131428191cb0a520c4c52585cb0fb21f942b08761289219b4adc8212819b00b428980cd0e3e194c219929d294a14a416081e128fa13144538503113a0e348dd41e1a36a50148d640cda36e584c08e947d02b60a92060c0d3011a01dc0f080c1012a196477d40c18c3e030406681278e3e194c21987e71c8903360b7861f0a261b5c7978d571ab20bec16880cd1ede087c7a6852906261a442a28a4b0b963dd437f93f70fca15843fb86011536049c1c18f1e843f3dbc168816f005a1b5c9a38573114e22749a580832a1e019c78f85b12d2e1d0437296b304f24fdc6928f74819b05bc30f8513048a131c269831505da182c65a40c18a261b5c10f80c10e3e194c1eb84331c8a4a742b385610a52171c3ed93f7073a15f406680511e6a35a41fb40cd82b60e040058c290b4a3092060c191005a0474179815b07021a9c005889b113e4c8445a9345000e0334060859d19b5087e2898f2f0cfe13bc38f83d70866056c1c08e45253a159c2b085290b8e3cb41ce857d078e3c920f0c5130dae3bb4786861f0e3e194c1eb92950a8a39142b085290fb615f49fb85fa81a7023403b81e101a6451477a916103d7040c01541e19da641e482f804105f60b4413880692146504483586530d5e1c042c790a681a70784020810303d601a401591f3043a38e40699252843b040c353800b0976227a0f5d1af1bd637a4a3e84c5115a22ac280850323aa258c4a191c70ca60c4c9ca83f104fa004c00795930a5e163c8e991d922da1fdc300870121b64a6c12141e19e0a35347938d4b05f63d64329811f1c7205bc470863906da3d5c78b8f5d0fee1c04093411f82b61a9c46188a31e2e23c4357858f1eba1c04133408d80ee0234396851302c2047c8248ec900d2412ca729056823f1cb42898161063a015408f810303c201a400581eb29ca24b48a941eb8e5a144c0b0929d063a01546f0915b2336047416c940522da45fc09c8529062629dc18289450162396a005c2d50d4e228c44f88df116a1b74130800a83c3144c94e8dc5229650148a18529062609f48a6411f8e5a144c0b08eed1df653944968eef023e3bca0b0c61f2cd1023603b808d1da6417c034906b29ca428a05fd0a1207a0e5c989408d8d3e01dc04694e5125a252471c815b01c202fc77a806922a902fe4968e3902c2010408186a71146226c44f88df2642216c45a938300b650d4005817d0a0202fa0b0c92d1c72539478b811faa1e220c45186a681c33c14a6c91a2811b0c7402a807723aa462434f8f591cde040c034921b090a023496c940522da4ac488e816306f60bf422d92df2a2e38e43008381170e2b3c0f58c28811b01a490d8103008239bc36b85ab0c2a0a249588503286a0c3c5208891111e0bd40be889d12520232005c00b017502fe31e821f09c213942ae8013017e57ac03340cd82b60e0405d85a10181023635380832bce57d471c82c10ae2147407082bb092217da03bc08d023e01dc06694b120ad033628c861f011e))) (q (ReplayFast.packedGroup 6 0x195c0c2856f0aaa289a13bc1050182099e28192be8463144ca72872d063a0154275852904ce0de42a286470cae17fc13b81f501621c2209fc11705ba144c396801b01a6048c18e8055007e0414013804102f604745c882fd046214a409f85450bfe12dc822821d21c108c684b821d239504fe16e953f0a26041429485450bfe07d40be813f00260994979413f8a2614a41bc82130616191c32b84fb003204fa065c23d007e00ec18e8055004e045c00d872d29ca144c10984e3019638140978e970bdd032e01d851309c6159410986570c8e0414a9f80cb04ee4afc289852906f2151411885ff096e44d213bc2770515032e082850305fa31140658bc685174b0c72b84f284ef020429483791216176211ec01b01a6025c08b803f020a009c02094e523aa4b4c11081232146055410e8599155e38e40b4911c844321442808a4102fa05fc375911c83bf141c294808104ee13820abc2650b6e183a069c057046a00fa068c155069d00d6145941900f600d416b8e1f047a034201fc117007e034c0ef81571e123c6c0178e3b2a1e0b2c0be817f0312220c7b58ee91ed2228c21885b70106004c38641df81a600fc0ab94e51ed506ce0408aad29ee0b8a0abc01b0dae012e14c8091063a0154025946d0c55034e01f83211ea902be0aa909e807f034c01786d7015e030c396803f022e1bd4289929d036624b41eb8a9f14f2157404188a31106543c1c28ecd1e2a06240ab41b39ede0d9c78f40d38dae02bc061872d007e045c77f83010dea144c765929d02aa3c2c0c49551096502be01f801b015e3c1478b802f2a1e220c7ac88a3125a566c19940af815e00bc08b94b12722428c1a1921a815f52c48ea403f815e034c0d9850d0e5a14a42a285ff06f20a34348929d0dae020411f80c3022e006c37a812303be3dbc01f8f751db609b43fb81550d4e11bc5c9403f822e062444d88a12642241c46d953b011600fc17a84fb24f215c453c85e309660b3a0efc1171ede3dd476d81d31dd506cea7286f5022e1cb436b80c30c82006c09ecf4d1db609b47b7804902aa553a069d4e50dae04f405740c381a6030a09ec6f501863c32099ca771c7102bea7280ae817f055488240af822e0da400d80af28b602fc7ac802f063a015401b850b009e0a641b0841700f2077c07d8e3912b60ccc00588a12142236c3019542817f3d6418e8055006e04cc285804f0cd20f4c14c86470cae0d8420b898f036615843b0931501f602fc16c8e5b08120d2c15d40bf805e38e4199800b017e226a057c3691eb24e4401b802f022e006c36b837b0a2e59fc271855d015e4ac4851813d223902be16c84072d6629dc6e681690442008405780f1060e1f642e087df057a125c0d3437b8036045c0178333113e22d445188df1c720b54b3f863d0732428a1b4d4e523a90d9e0c48e3a868f141c294837909c21394ac985bd002211ca1a1c1552a1e0b2c82043339c72256cb1a430b8a0e59b41d884e481ef141c2948379010259b407b842b2af5045e03b8449022d09668cd8259080a45fa08bc0770036045c8c4953d2309045e00d904f2312045c03b801b044a53ac8aa85010602098208bc117060b112403b411780363bd400d811685fb140c230874285e3140c96142e58c9e4fe216fc2df178e2f4429f8ac085bf1bfc50b853d0a822af2026c52b0df5012e289803b09c6159410986470cae1cb4048866505321ccc3bc8a370a9a14ac03d941b14fe0134025845327e6189c54884651006132c40487c7091a0da2167c7f71dbd0ade38083cc83d7474c92881eb21410ab616993d0844f1abc16f884f12c2081ca98848d044d08ce28c8232803706ac00d427b8a5609ea150ce33061501d632f8074816f0b5405b42918052563a126d33304990a36999848684db09641c54119859e0462134c5070cd5001618e800484730c7488641f38eb2104a0e4c6a32afd05ae1a1805882bb423402c413b8e1e016209ad04300fe019a05bc02d016d041e2b382a081fb02042b5401b80ee112400d40a18b5614c2046c4290b91006e03b801b0012026401e82110dae196c0468027014253ac9ca82410a020c542578b2f26920c3c1ca88a7115203ec08380fd0206254c4ac892b2696216c469960104d204ecace816b1cce398c90b924f1c7209b41f781348277002484f909320f2362c6c7906b084617e4136888d2d864cbc0f9839707ea0572050c08d25a65674223850124a61314851408d8cb6002401e8f271a9635347aa808d28aa3d6433a84e905860904ac9837f0bba3c5c2c78e391eae5b0c09d84e6803701dc01e801b01424e5418692ae81434a64958408da5323d1200dc31d00aa01dc01e86d709d6196c146801b05ca537c0e4939e8037006c443865b05863d6490d92d3060251741878103214501de03b808d014208e48a4426f8a8e1ca43134239a32e10c4a58803b1df208e482994e5020600ac8b242678e5a117c294851304261384995800f00760adc27d93cf068e595a126c52b01022ab435786fb04a2503a11ccef900d24562053c723071d0286133808d00ee09bc11c80a1054a02841568513014e10c41eb871f001e00ec14882f100560934081850321290bc6168802f0dae3d2476b9347114e2274464934b0d4e020ca8a8ff91e760d9c03a8f1a814f0b4417d8f6b0082093413885032822) (q (ReplayFast.packedGroup 6 0x1c7ca5885130cf60f5c32980950a52391432c854d0d8e189c42e825a817b047c0958193041a193428a84370a5611f42ae803f089208c41209347114e2274459934b04ca00b40808155017e02f4041809f2c22161ca0b426588921ba46cd8d9d216a3fe4244907284834afc72a8e572396425c2b084f702aa230c908423188fa19343c284b10c5a15e42b7420d823e064c095857504624d1c45388ab113a250c224820d217247b4016815506b508c69619097031249cc0aa86868327047c01f8015003602540c9851327ce3daa0c9c0150036025408f803f08923dac1368655027904ae08f85130892005403780e300361b5c09580950c9a11f40c9852b048a10dc29381a50c0e49942b0929d0c2219dc54080a128920c540ee82ed0f7a32dc67086df19cd07ae01b84b10c5a0c2a0c9c0150aea4204080815504624922095c11f03d60c6c09593eb002a064c0aa9080832700548408101032608c6024954f24d5064e00a924882570c6c00a806f003641f4923812b02020554024954f24c504ae23e864d0cae15bc2a9812b006e144c29582450a92069434487e90d1a064c03d823707560f8c1e783d883d700fc00a8f2e823f00fc00a801b03d60bec118809b0dae52c4329812309563b4c55a8155062a2abc1208f0505a22acc1708e39023e05ea11ecdd706320eec1d581248463005401f81eb1eb200dc00d809b0a2e08f411882350d3e428c0aa92b123aa4d1c16894d6847b0c6c851810102aa4b6495492b08463013c297956d089507ae00a803f057e3c9a03bc1eb04ae01da106c1890bd1080e04086af08e507ae03b803f2962566c7aa407783d601dc224801b0076144c10986f509c6505c2b28e9523ce3a5ca2482031c0a17bc0974203805e230c041922b11360134990927325e508060558165080e245c10183c3077a0aca0f5c03f1eb204ce9c892d2822f05fc34b407780ee095c03b8015007e52c479340af8a564d0203bc015007e01dc05740e1940e1bac4ae80ab02ce1034066852280ef01dc4289264815f3c9c9c8924e80ef1454797403f807e01dc22480ae807f02bc01f810501c2015c00a801b012a144c37a950481c300fc0578057002a006c04a8659002a006c28181050892015c04a8655249200ac8e540af807e010400a801b015e01dc8b0947d231222a4a75959b10b61404a1a904e815f00fc0138015003604140579539061e290444882f505f612bc0be817f113a43d437596b3066646bc4b09252815f00fc2818501020a015c00a801b012a1b5c4288123015e53ac07082fb00562ad46f491c71bd6417c18a8155051254fc0f540e18a0202bca7588510082015c00a862520f246bc9ca81550b3201a410e801321ea04cc8f940af8a02111c08280af00564752057c01524a500fe0578077089200fa057c03f004e005408280af28120c3c52082fb060205fc93191f721f214ac2db897f24c902be01f85010a060384a758015003619ec29580ae81c3112408280e10056479a070c01524c902be0828057002a006c04a80af0a5209bc22f40afa48e00ac152403f8036461400a8105007e0c3c17d924e807f00fc0828057002a006c04a86d7024602bc557817502f64b4c03a80d3862a1a8201fc50300764b4c9ca92ae802b00540708449002a034c00d8097007e142410040e1802a53ac224803f807e034c7ac403f802a045c082803f06020b0c18740a5a9d61124969403f802a00fc0528449061a486a052c03f002a112490b403f910e005611e8265002a00fc08b801b01c21cb437a8513253a0294a6688a7113a08344968230841b009c4a8953f0df2020a052c72d0a264a7437a8105014a0af4a9f892d05160832070c0e1047b099400a8117007e041411e91a706020c3c28191c921be479c719814b0b32418a11ec23d0a261cb41328015022e00fc0828069051a0aec91492950bfe43ac0a584b684cb005401f811700360994070872d0dea144c94e8299125a0af40349067070e47b215ed073070e48ba14cc72d0a264a7437a831d00aa032c329865907ae08ec2b385610daa1b34a8f83530bd5038600a803f01c224b490d806923a9038600a803f0082034c08b89491c7205640708069043a486cacd906a84cb0c7402a8015022e00fc082823d0e5a144c14c8265057a479429591e7234e37d4329843107ae0c046b8800f061e154428184fb23910af618e8055007e045c00d953f23ce37d4913846284cb0a6411e85130e5a0c7402a8015022e00fc0828069057648a42db92950bfe381c91592270ca610c4173906f00261b540aa81f502fa0994227814485770c7402a953f1c0e48ac0aa922720dd0a6611e85130e5a005408b803f020a0a3414c91e5048a4a548f585ff234e470425294cd02b24a340e34299878a54fa146c23d0a26005408b803f020a01a491592050862002c01d906e8517144c028922f001610c401d9070847b005401f921700d24742077c16914ee03bc05884bc802b005411e803f022e006c39694e50a261bd494e80cb01de08c6744813faa7e42e42cc913481df03bc93c40cb8082386408e953f217208748f64015819608f408b803f0e5a539428982dd2a7e04fc00a82310bfe4a54979423185ba041425b912e802b0b64a7282dd2a7e0c7402a8105080e08c413b817d0516004c00a8a968517144c10984e30c8e) (ReplayFast.packedGroup 6 0x1e9c14381dd05da03d453680dd025e12a40dc923305ee2fe2097ccd30b2e336206ec31d062a2ebc5d684a903c902a60028015217a03740548499009e001400d831d002a04047509139017e052496292fb0a0e07ac070c09527cd0376054804f000a006c18e80150b6205a432e845107ca38fc07080dd020242f2070c65d02d216c4982807f0a56184405783d1154a2a042d987e5088a15449f1837d0286141c31881d881bb11440b485b1083e199c13a96b302824d9c2018441088a10fc26c83e1085e07745da8b95176e2ee43b28187031902a6027800500360c7400a90bd1d420404054913902fe02fc962850703d6048c04a8ab127ce068a054d0bd0202055432e80a909524bf2060c17f031244da054c169063a2b4c5c480951c9e01b4035823d024a30e419483eb0a8604ba031c01525b9013e00a92dd000b0384054800500c6006c18e804f012a03742f884d7034226a4a4286c10299013e027831d1556193428a87190be2135c1078455211603040bb82471872067ca2586b5042214b42a185e50bce30ec37985930cf23102060c5150e3211f401d831d290a08e41778165018233641d493a4809f14b418e92870a0e1c641bc85f109ae083ca6e8455012a117c0068285009d083e03f824b02ee279a0d0c31d0341067e18e823923f105960b28ccf0b26167c2d48cd319a21fe45d7416580da14fc5d785a719a9013eb0882f3063a013c04a80dd0be24f4a027c31d2d46013c28787190be2135c0b28177048e2ffa0b2d485041d05360bb824715a504be62085a318790386002801b063a093c002806315564bcc00d8063000a02a4a6e847d06e62aac18e80e105e6584408e84a1257e067c2b993c319a50386224800481b705fc0a6409b8082026a054c00500360c74127800500c6006c55580db29ba3a5c74a912f257e04bc9a996c3114e48ac44e80a9282e479c017808281b711f4326831d02ca245c070409d87a215e494e800d1cb5001600292d2813709c41d18222800b018c00d831d04620274428945d01ae00142d580db0a662a64ace809b05da077496f868b0d261a3c4d08b1f08362c7415188271645036ea2d8062800b006c18e809d0009035e01d856902ce02ac14189792b3a036c06b813084634e4403141a185de08e458a4117973e32040dc8bdc81370e6c49380f5063a026c30983cb124e28040d08e390772124c24782d3094229cc8fe4005800a180c96c40058346045c00d801515e618a440e8005103a045c0d18af310ce2184436885515ee2be45768afb0eca128424e960c80c7018c85a82770462006c18e813f049d08c603190b500c642e40c48d9b04ee0fe484b82650ae63b6c23e819304620dcc0d18a0c84f714b43814277a146018e03192d304f6006c03192d30c9a11f43c2856f0aa61544a2584b1245609dc95f427b80360c74127426f801a19141da406384de006c18e80950f4209bc091810100360c7404e899904f616ac2998e6f1cda56d40aa8a9924365b0c03192b084f73d641c392d884df09bc09f826f0a5a006c18e847d0a2a53741b98193034609ec10884470b7a2a6417681dd033e09dc917427b82024b0c88a81550b8909de0aa96c284df040400d831d013611640aa92b100925b0c05f954f24364474a4292d8842b18442d593392d69067e0c4857318f5064e108847d00fe4bfc118413f8c22084209ec71508bd04ce280872d253903f6308807f02ce1bac4ae80af280609ec0cf840b27c6125a065c5690a5a16c409940c18e2a030410986570c8e03f41e040c18076144c137404b8d66085200dc04b24ca00549388e2d00de038c00d80c108fa2aac2ae937b210249ac016815503250306025801524e2093c00d404b8036012c06080c38122422c06140c18036012c06580c10e5a052c09685130dea4a7409f813c84b700547b992c5020a009ca049539267e4bea065c04b00361cb406084490a261bd494e812304da04f4065826502aa54fc12d81692269099684b864b2171096ea9f82f11715030600d804b0e5a127c00a8f730a261bd494e90bd070e4bea025c01b009603040bf8241093e09dc7b540c180360304025c35d0095030600d84490036090424f825b04ca44bc2db80c105ba42d47b5944b005a54e454e874a818301fc2db828b020a009ca9c80c1112205f4a25889d15062a74460811c8517355c6ac851300761154137c21314e2138a132d2bf2ae64bca12dd2bf0a063daa120c01525ed08c61ae847d0a5a1c54108822d0b7a512c1e0422181224faa108c51908fd083685b91e900164a7a100c55902023b72070c56d0e2a191c2f78201078100fe01d856905060384535401b80aa006c01f90a3002a4b74106911d017e5374958420d806e428c0aa81011cde005496e807f25a6537495880492a9e4b649bd962682670a0c54c8a6a807f04cc00dc03f0422006c2558123012e005496e92530e2e196c5608abf084a1c1a01fc01b00aa494c7ac869f0956048c04b801521464b748ea8155019e2abc9588743017e4b4c448911d113a05a4199401ba5a63d6408280270441005600a94b10419005601f801500360c1477a420d803600541829188823f047c59686170c45047e5968b290c2e135a05ec5192b6d01de28c8690802b01dc00a801b023e02f433e80bd023e005400d86d70255064e08085ec8257))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc06583c904b102ce0029187079245f42819405080a0aa482780fb027200ec2b49336815700140308efa813b275c82b8255233501ceb2994a280e34f9c94e871b0129013e002803729624e4411a851729ba138c0278139231204fc10885bd289603948bf89d70006466a027d4b10326462200dc00500b24622002c04f00e60014038801a80e7006cacd8004809f001402c8257003500e60eb81c88047287c537832d145d007600b801d013a02ca00dc01b028e01cc0118005002a05d40b987e7009e048c1008039015614ac2d58065142218ec26f84dd018202544cc852704de564a060c727127102ae01180730036013c00a8201024600140ba817303460304558892d012900e600a90a5223e16647ad401b80e6008c00a80ab019a42dc00a8073009e080401180ab024600140668039018e1c9c5c8831d00aa03542958aaf005a10c4122851307ae194c21994e50e0e003c0c28b8f12ce246c1ca800b00360b9c6b88b850aa20b2c10b964921de523490940cd802a01cc0278201024603340028023088603560d180c1170503360398023000a005485280ab020252c4aa440c780e6005410080a88157055482340338aa600ca039c00500e6022a04ec9ed0b2627da045c0590a5a04ec35485132b2e1e84329867b086623f41a9965710ba0782043c1ad1706045c5ec4073800a018602c852d02761aa41eb8685086500fe4f481351411008e011800500c200fc038c257007100fe030803f0b6e0054011804f000a048c10080710a5625fc0398513089219ec7b6922d258247a410685030596458a039c03f00c201c429580050a0e0de438f8431067e194c33d8013001e0c7427d80550af20f546b8825e80e3005401192d500c3035c01f800508860182032d3e7253a1c9c04a4061802a013c01182010246001404b8f5b214a01040aa8aaf02d238e410e91d729d61324280921d059a23ba01fc023009e001403082570046013c01f801504020a3c03292c10092553c97a4065802a013c0118201007e01842838449000a005419f812b0c4e2504106403f8046013c030800500e60194a9e803e80cb008c0278061002a001410080650892194c095892d155a0a6403880491e9d01ce1db83b3034e4daa038c01503e2553c7b890bb00db47bc10e805080cb16c4011804f00c20014294850706f20cfc1eb92ff04f9018600a8f5b25b6041401394092a7e14040aa92d510a24292027d4b1000900e600a92d48067598413f856e8047008c20f80050d52016403f852d0a4e16c42dc85bb0276580ca8194b100663a447b48401004e52cc16088c1113e216c3a1910b257900ce00280590c060624019804f0072235410c932d2a7e3b5a027c13b2642241c04585e105ea1fd40e440238046001412b805880731aa402c852d0276580c9928e37012a0c7402a40338a02141c019402380460c7400280590a5a19ea019d5731e92041401394088047008c00286a900b201fc29685270b62540c0198051043254fc79d4033800a1aa402c807f0a5a149c2d885b90276580ca818055080252cc6b882c11e56498c83e80410eb5008e00280550d520164296813b2c061004326401b802a4a7a002c005002a4bdc00d831d00460254027800500664f9c280850704b500ce002809d004604740ac801525f654fc7b94023800a005497b804f155600cc011809d009e001400d831d002a05cc18481f1023a128401c90bd227204040bf8b8307722e2201cc173154a18442d5852b063a08f421680dd097e2b4c0cf89e705e617d40328061040e031c07b87f88067008c04e80050036005408e913901b64bea011c005002a4bdc02780230a560274019816709ea245c06640338036027400a8005009e008c184807f015e18442db852b03e242f4750811d020200b425080831142236c0e0817d2d6a17d43de864d08fa18c421a4023800a005497b8023013a013c002806d006602ac0b386eb04ba0fec06a828701e65464115803900e614dc03c406d800a00547508086804702740278005002a008c08a92f700d716c40b3895d04ba2d7448b80cd129e0f42011c005002a4bdc00d831d013a10b4002823d00fe013c00a807100ca01b4030806b124a03d42958611004611d4303869125f9008e30885b10a562a0403f80af124a0bbc17982b1046e008c1ee80b10e6e0e943c2836a81eb001400a808781ea005404e800503e2006c027811d25f607ac04392c480e3013c002801500e24fac07ac60325f501c600d831d013a10b4002823d009e03d4308811f27ce2d440388325160d03d604e804f000a006c00a849b01ea062497d40f5863a2bcc30e85f108750276002809d048103765658bff17f201ac1928be881530254aa3409d809e001400d831d0152037404e81a301fa0054060817101ea2b1a04ec1710a5616ac24083d10c76158c3ef812f013a025428693e6825f16ac308852b0b660854a8093e2813b16ac308852b07a21f7c2d996a30a1e19b404e411781f606fc08b40fd9556025207ac14b227103760548171009e006c18e895d0dd6197406e8445280e0f4414340dd815226dc503804f0cba257403f8171000a006c18e80dd0c2202bc1e880fd0d760ad422686350c625a8c9e3809503ba2b2c58d81bd16290376002801b063a02a4503831502e216c45ae804f0cba1bac00a839304ba) (ReplayFast.packedGroup 6 0x495c03994cd268a47d492d807d8b364972039c61f0a2611fc00d8003008e14acadb92ec80a7000c972404780064bac8b69128808b056c156401b80fa52c403e80fb00a6006c022804702b6000c02380fd01aa120ca7582eb1a9e3d9409d852d296602dc063807281fb3d9408d8f5e81ab000c79496c31e31011600d805301f601f402280031e723ca478c815b2d86230c24194eb1e0d011600180930cb23d7a00dc07d0d5e538c0298045008e056c040807d01f600b40018d4f1aa23ca47b282d3010604ec296889b26423d7c00d939b19ea141c06a404780063ce2022c053000603f40838f3900fa03ec0d5802d0006056c08a82d305f6020c451889b11e24c849a3956b0112120c6a48d451ea2011c02294eb11163c0c7a5800b023206541c4411580063ca2083c003020e0bec794410780a6000c79c80031e521c040af40fd81f6032c03e4053800601f46a78d5101fa014c07d87271ebe564c490405380063ca40298f19058e0bdc7af80fb00fa000c30f88e1142a3d8477380672a49014e0018f2901fa35446a7807d01f602d404086af03d20b8478382d1020e3d9403a82fb1dce019ca928f610a56238412880532cc5041e357813b28960d8c01940fd81f60f5c03e40fb80063d4ca58807d800a000c7b1851500fa03ec971407d80fa000c1ae92ec81f7023c00193e725d2023c8a8852d0c3e153437f80f70d4a000c95c800324ba4d1c456896305f6511ca1b92ee81ef000c97640f580063d8a079c15b17b5039616988c081bb15cc62740db80063d7a068c00300da0d7403080d081af0b54767407380063c1c7b08ee7153e00bc03940d180064ba40018f630082464403694670dea17fc13680d1215903560018f611e8e07f477340cd80064962063c6a92c06100204dc00324b658e487b406d80b24b2a031c00325c5012e07f802700824c8c1a785ff0a0205aa014c8171c61005600180670db6449a004c189038900169658003800600a412b800300520024002801501360104025871f0a26032c0368063016f186494a406d8892144c38f83d70ca6187c2b08cf5253a15f428e8e450b1e1f9c05b850300da42ec85f85730ab5018e03190b680db501403640b7a132031c8e6409b8052000c00480050356005402594b10ca60f5c38f84491dba3cc42ae8f0f05a2032c7a7809b1e421abc47e933d0f920b847a0815b07021a9c451889b113e237c48c9321116a10f499380b70946575a065c431001e1124289871f07ae52c4294833f09fa13ec67a8619299219c414082a08137000c0148009000a0054b61815b00ce3db47a0861f0fce1d02025c0290006001439380930ca60f5c2898659043d00a60018009002a00a4852959b25a900a6004801525aa002400a804b1eb6040c01480b50082000c0659255019a475c138809b00b64874448889d0d4e0b4471c808300ea019a066c0150012012c7ad80cb24aa000c01e866129d6063c280921d05ee0982065c003001200540258f5b008239c473980050002475c10e8468800306dc000404ba962000e004801525ee000c00a80091ee60334962850301960104025800527de28d436490bc819b002400a92f70012005402580050196141c19e809324e2000c7b98ea11d464a1c85e810308920a248f8809b2461032e004801500063dcc00292fb01964b142819405055242f489c866325ed032e00a800925f64bdc00a8009009611248f885290a0e000c7b98ea11d4600141ac86f519ea49c485e86ff2b7609c48b685670ac20cd489c9231262a5432063c21d2501018e004801525ea501496040038006002412040038012012c00a8aab217a0014004804b0b9e48f423e8373011e005496292fb0ae6030c0319271023a0c240ad800305262b5a031c0050096023c28a861f0a9a003405580090b9e48f423e83730c9a00540b7851f06ee19dc72c8ea909da3a72025c0630013002402c852d0866002402c8005007700ec00884308077016430f852d02761aa4293804b0ca61384272803b0065012e28980588047008c0258a19065e2892025c02306620cac51d4009800a0024025861928cd012e9698e6d1cde0024299800527de16ac30a83c9018e428c54c804f256238e4033921b223a012423c96c323aa494c324945505864eac38b856100961d82063c5330c2a16ac54084c70ace4dec2b0926d003e15ec0f74009800a031c29680090e2a144c67a92f28013031c2968009000a030438a851308921e8467a809304ce010495f86b9125e226493291c323cd031e004800525b2032c9588503018d032e1fc92d2818f501415490a3223a198c9694009801214b400287150a261e8467a808f1ed500260028f5904c6002200dc52d0c3e006a062c5cf0011030633782688157023c062404fa556006e03f95a72a1a1ac40834005800a013c00a91990156006c0278257011502ae0278005232d0276a6e80950279013e0028015009e462c04e80ab0a2602ce9f39465253902ae00a8005009e027477e80272316467405580950dea11240958559080a19548c040ab809e001400a809d1dfa01048c586f5089241648a7821d22f224b48cf409d802a001402794b1233d013e027809d012a1e8400d409d809e027400d851300e10276030804f0156030418e8055004e02cc37a8005013a04e2060c005063a015402780ab004e)) (q (ReplayFast.packedGroup 6 0x35c005875b23b9012e01e8041008a03fc01480330036002418e800325d2449cb4f851308924bbc8ef865d0016086a014c0330012006c099804b01fe006c01986110b5614ac01e800300520c3c95c83010b36483a025c01b0066002411086410036000c3938f62806700f436b801b0012006405a8003006618ac7af40338096006c0aa802d0006010407f80450066022418788a70a02227404180a522464b8c8ed807f015e1abc5534033807a012c004802186020bd4020804501fe006c0aa8019005a02d4001802102fa29040fa85010bfe1cb494a4021863a015402780130042448c73d921f016200cca248212809f448c0ab921e809701b401e800900060124970969f2a761d6c97388a7113a018c02589412521012e16686a7243e08948ed403d801200f4027805302aa006c001835d01b6018c02592e0809f00f4027806d80064ad2027c053017e000c027950325c5013e0019122807b00240aa801b0032000c01e804f0a5616ac308806d017e01c47b28133005101c630885ab0a56000c0388501005203d4a818ee680db02d409185ab00063d1c95d80ff25724d6c117950302e626fa027c03d0012006400180d125760064068804902aa000c7b292eb01fe1d6c1a782c10c0a4bb41cf92f0807b0024061801a80130024001803d256a02fc891403d807a002400192e500da006c027803d0012055400192b52d864d1c90f88a7113a1c7c039406d80120332027c00900c500f60048063003614b400c867a8013006c00180090a5a00f4354950d009e491405f90f6809f006c004852d007a1aa4a86813b0006013c888817f00da0814907406d827614b41b1851106062332027c1550036000c02480bf2d8643a42cd8363224a441c169875a807b00240aa801b0006497495c80bf2d86449c13d92228013013c004803d02aa006c00c802d016a000c0369347114e227404182d1025611248ef406d8036006405a800302564ae2027c03d0012006c00c80030a56013c33d92b8809f006c30885ab0a562a040aa802d000602fc9a396c3114e2274041804f1d0a0c24893922302d2134a027c6110b3643a450a818a801300f40aa800300124aecb61806d1136013a004c009007a006c00192bb25d64bc402480bf0eb644a4169865d252d002601e80032576055400180492d860024027889b25d601b600d80190006184451a8501252a4f9c00680950c2216ac2958a8109124892027c02d0006020c16982d123c24bb491281e9252d0026004928d2a7500f601e81a5009e000c92f924524b60124b4f404f81c601bc00d80030a5616ac3088a8124be4914024807d23ea00ec92e91b10e92537a01ec01b048a013c05f8049003602d4001925b21ee1d6c32e8191031649748d8803d044d013e00192448037000c002801b29623d4a022c17f11f2551201dc3012686543a00dc01b00ae00140238019016a000c8c192cd0956493417d802b061e46948e7401b800a006401680b50006006c45388a9113a216c8c192c71c621404a7591cf125a0cca00dc04700064b340028003299a539490a40198032000c96380030032398472e803b00360104027924d268a0bec45388ad259622744b180451c7205bc470836d25920c5c967404f800600647308e5d0076006c02b804f242a01a49658001239d013e001801929ca4b2a01dc019008e00ec96e4047800601b201dc0030032016496640338e8e07ca00cc0190a2602d400192e3008e000c00c801b0a2600ec97180b51cf239ec019804f00064b9492c947d114e2274039921f00d20442039c0b5000601d404292910d4e476a027c01900061c7c971403380fe14b409d86a90a4e100401984e0807700ec00c8062807701cc027889b26420064289801b016a00ec04d80478126201c2bb851d03c100ee2898073009e226c990801b28fa011c01d816a80e7013c44d93210032144c00d86190f1a05ac00180cd28fa4b92027c0670032144c00d800327a2448ca75916d23b64b84168878d24b10066289801b0006187c039804f018e05f49c188a7113a006407d91268033006c00c851300e6013c063817d270622b447888a7113a187c00192ab0b621d040b1819701aa28549fe87d504f253ac2c480f3252e086c1fb91bf05f61c0416896b681e7056c35393d11be20b4c06b940f155a46c206ac0030a2601cc02792ed018e187c00d817d2706229c44e9257088e49748ef82fb05a209c4353958b023a1c0432e92ee809f187c001852d02d63a1c0279126818f0064039861f0a26006c020800301aa03cc89380fb11364c849a280c721ed03ee6dc8db500ce4f4416080fb220e05bc3f3837081f71a9ca7590dc81e7187c955874102c627fcaf594d50f76004c058869509ca03cc741940f25d103ce3dd8bdb02b603cc50a96b3089a3a1c9118c7d05ca042a079c11d1c82503a06ad12925da4bac50a816313fe57ac94b94d50d2a03ca00cc0730a26000c00c91270a56187cadb40198a56187c2d58a81253a003403f874102c6569caf193e52d2e1e042b093e3002600641be863309c901ce30f85130036000c8b6814f00e64f4406a852b253a0cf42d5800d01262a0407d925d058e0c24911816f09a503ee470859b0315035697480d505a253ac8ee407380e6226a06ad25b25d2031e393816080e7006c020932122da04b430f85130006) (q (ReplayFast.packedGroup 6 0x17403181b1037601949e195af1a262f042ea87f91a0901966418ba308f61fe464985d51915018e685847b2786133c4f980ac80bb000c0de81af037232445e88a89034603a4035405b80063ee2029c7df0612302411a82f28097000c022803b0dfe1c0494e804900961514094851b00a617342e594b11f7240cc81590070fbe04740ac8373203a180c06e40538076011437f804b0252012494e94b1009f000c7dc901d2056401c55582350c0615cc7c68fc70bbe04047d2800b08dd012e00187010c3a52c48194045800600ec36b80450dfe4a740248aab02563fa2024c61f011e1532022c0490089005629586110c5a1f3c23e8561002a5122024c0030a56184405e8fe8808b000c7f38045034a3f8c03b94370a523eb47ef86030ae6157c023c37308f901160018fe30aea000c7f386011fbe011c0228f9700923eb430f808f04663fa2024c0031fce15cc2ef93911efd011e0018fe71fbe15cc3fb881d0dae58c4a658d291a4a187c2a1828727221f3c462868d00f5011600185b100fe3f9c7ef85730c021fdc40e86d70dd63dfc02284ef02b6011c3c8823f1032535429d83bb075605144ff8125285d011e023861f02c6317a023c0031fce3f7c2b98fad09ae04043118bc301da3422022c0030dd63dfc2d88fdf0ae61fdc40e86d702d225ac9b3849101e2349462a861f02aa3eb2020c0031fc900ee0198035800600dc8078431204900ce0018ebc80430084293402fac6227fa010c10d092d00563ab85b5002a12b42f940158b6a2ec2004c701094633c2002c71f0a56144c05b867a800700140018009213a00bcacd92c6800b00140108257005d001600280150c22001400a852b086600be00180632596002437a90ac805b1e8464d946680570f7c09888e905d1001600294b10012000c8568aab25c50016a588004803700bc1ad401982de1f9c1a095b6802b000c00a8f5f0006002476a86f51ea5005600a8019000a006c37a80630033005400d82572b36006200dc0090006006c854402180060024854401b8012000c8568003001242ac00d907b213a3654393832720c201a4a72906c80370024001909d004e51f417d88a7115a42b444e89632152006c81f93b9210e0c5c858872301ce0d8c830806920d9006ea3e88ad12c6000c00490ad213a16c400d9087052a197483682b72161006ea3e88ad12c6229c44e80030012009c85682fb05a603940419051028e4ff418b90b08033000c9634015802a000c9768003259a002412b90ae802b00540048003003201848544019802a095c02340158006002485692e30dea011a004c033002a006c001803b01fe0084022800908924774034802b2442496ca7292e8801300cc00a803b01fe0104004801b0a0e055401a8529003200b40c484a7069e1d6c45488ab0bfe216c46d85470a8a016c0e0809506561c9c0244045804200ec004801b0a0e00cc00a8019016a0114095804f00a501260228009003600cc01d80410a0e005429480032d3e4bbc971862f24b9011601980f68043006c0048507006a006405980090036141c01a80190a52008402480950a8e17fc33d80448093006c00485290a0e0084396845f0a8a17fc02293950ca6003c27d857905420c8c10540458036112400192230066005401d80ff0082055400484eb005a000c08593d11136227c450932110b622d446d94cd1c62016c1b781c323c23a2c282826b04e6060c0c383a6804300cc00a803b01fe055401a80090036006405a8045063a01540104045809a0a7c28381230a5213ac00180950152117c2a38abb02ea05ec30b812d083e01d42038ab92b761414b198931158650ac3d883fc80430024019801b002a00ec294850706f20554001802111364f44160872d25c61dfc0d940218066005401d800326424b940109348807700d4001803b1ec500f6294850706bd00ee0198003006a3d946a7801b001214a42838379002a53ac783803b1ec2062471d8f19040600f42d885af0b5a3b9ca0788cd0c722ab40c8403d806a036a01dc003006a006c00c80651ebd00ce00c801b001202d401980031d0a033c04e4035803600d43168008806b002400d80b5000639e40f540298c0a074a00ac0190006464c01491472322006c00485290032000ca5886530cf63bdc556806922ad00260048019016a000c00a91910067018404540158032002400a80032325005600a80090032000c8c640158032005402b8033012a002400d80030cb24642019c015001200640018029228e4644034917a8053112400d40158012005400c80031ded005600a864d0035005600480190006194c8c840098036006405a8003001200f436b804b002a01243158f46802b002418e803b0006086c00a807f009600a4019803d0dae006c00c80b5006a18ac7b0403580360064001969f0eb60b54022805d1ec6477c0488515006a11f202ec4cd044a478a022c2cd01ae488c02e8f18807700cc00a804b007a002400d80030cba00ecb4f875b25de3d9c16087e70ce500ee00d8033002a00f4014804b00120c7402a801901de000c910803b1ec24ba402e91dc802b01140148003224a006401481a3008a012c00481550036000c0c4875b05823b9c0488ac70066002400d8003012214542c580152221012e00d85130012012c0148033009f53ac07f8041063a000c49694e50436) (ReplayFast.packedGroup 6 0xc540498699011a0024278841903325ad2046c52b0b56024c29388e10c2a1e9427783f70e020b1c17c808d0e3e32e2046c0a50b5614ac54086bf0d861b141b2400983f6020429586150f4a1b5c18a800903b206941f9815305f2026c0468c1080130b340fd80810a5616ac30a87a50dae0c54049852700120fcc0a980b90176292c3628bfc817714ac2d581e3039a571cb5a848b079d02e62d58615010214ac05c8cc9198e211441e8ccb0d7a333205cc0810a561a6430a85ab0a4e2a0435f86c30d8a0e3c48f83d103965ad440a83b32b250026166852b0b56149c36b86150f4a067c17c84a30172002435f8cb2817314ac2d585270c2a02e435e847b0d8a043c21040b9832216ac30a852b15020286ac98a108127238429586150f4a16ac03f809301420b3406f80b9033e1c0417c84a30176293c5158a47277e079c1e88a530a9e109c52140b9859a1e941f980bb112628b452d80e514b202e40f186cb2b8d0396422883d14ba4efc53040df83b64f74b5a40bb85f2128c52293a9148d0286277870105f21c7c527409380fe07641fb81a502a60be404d89e1011b05b40de408181de01a4026c8e11c72062c03e81c527de050c04081930136013403640818c2a01fc34195a72b261742026d3ef11c238e401ec3f30286028c166804f00ee01f40e280af0002040c06d96b129d202ea010c08d004202b407780af00ea013c03b803d0a3a14bc03d80430a0601a447089611c72036ca71806d0e02470c2518109112d00f61d08068804302842cd81e50102186429585ab153200840268a810b36134c0b7803d0126160410a83bb1029028619d81c8811b037c30c808d06720722046c04d0c3214ac04085ab0b362a642938021055e02340da8495014215442638092814312f429596b503964f9c2868214812710a414d408d8a5616ac54c804d063a0c1c0498055102a14ac30c85ab1502166ca2184d3014208540b7808c81bf0bd405680df29ca01a206fc04f00ee009c03a806d0132039406f8e3903264ee445188f103a21c04077c1f300d10396470806881971b444b74097809e025a05bc6770425011e294852b008e14a404780b70bfe08cc02940b781d2027429580ef0ae6023c5b2861f029102d605b81d301ea00a407240638302018a015c02b067603d204dc3f302b60b12015c5d30056026c28d852d0a52074c0c380330c3e058c3a095a7016a4ff49fb83730ae6349405b409b8056026c2d88032813705dc04d802b00fe149c019861f098100ae10085d3013605dc0bd84e7040a00cc30f871f28ce144c1eb844904ae194c065802b2b2605d405a80e5267a0ffc0c3837329c20e043ea83e9078d0816019820381261962100c2010bb600ea100c71f02ee148404d80330fce0d320ffc723154507f6224831304fa0bb20fac257028907ce02c811e82fb22d42c141418a5a33d404a932481931cb4289865307ae032434e82972749027e027807680630b240ff8031083e06ac19988a3113e228444188b511b60aac2c1852507da027c0be8585028107c616a82091181000e00184b483df000c20840d9800603620f4c0031a5907960018d7e83c3000c6bd41d980063ea20ebc0031d81074e0018ec28393000c81241c5800635ba0e1c003200d07060018fe8837f000c7f141bd80063e420ddc0031f1906e60018f88836f000c7c541b380063de20d8c0031efd06be0019008835b000c7fd41a780063e520d0c0031f4d067e0018f96832f000c756419580063e6a0c9c0031f3906460018d5c831f000c7fa418d80063f3a0c5c0031fa106260018f82830f000c75b4185800640020c1c003200505fe0018d6a82f7000c75a4177800634da0bac0031d6105960018fc082c3000c7bd415f80063aba0abc0031f65053e0018fa4829b000c80c4149800640a20a2c0031f1d050e0018f84827f000c7c3413d800640b209cc0031fd504d600190348267000c7ec413180063eea097c003203d04a60019026823f000c80a411b80063fca08cc0031fdd045e0018fb4822b000c7d8411180063f32086c0031ef9042e001901a820f000c80240fd80063f9a07dc0031f6d03de001901081eb000c75f40f38006408a078c003205503be001902e81db000c7d740e98006402a073c003206103960018eaa81c7000c7ed40dd80063f4a06dc0031f7d035e0018fc881ab000c7e340d180063eaa067c0031f9503360018fbc818f000c7e140bf8006407205ec0031fad02de0018ec4816b000c75d40b380063f12057c003201902b6001900e814b000c6b3409d8006408204dc0031a69022e0018d788113000c6c14085800635f2041c0031aed01f60018d6c80f7000c7ff407780063ae203ac003202d01ce0018d6280e3000c6af406d80063f82035c7db2ce501a6001901280cb000c0b4900d1f623f847c2810102aa2abc7278dd7024a38fc1d583dd07ce2b4c56484a9064a405c56687df283e0c42031c8af08ed013e001804e80bb000c0aa814b1f0a0a0c7ce404fa962404a024c003253a015c2a6812901220114025804f0092017480590210ae6180c0238d2080931534048804f2962012202ec6d709521fdc302822880a7000c819404980ae012c022861d0091013e001929d296240aa024c5450a364a7402480530252012494e804e80a717342e587d30fbe04a436b805300b6)))) (q (q (ReplayFast.packedGroup 6 0x174a72818a80bb036c02c8143013e040c020811f01ee00f403a87f7009a01a401880ad05960174261816f05ce1f9c23682a701d62ee202ec0db01ee00f403a860100b2050c04f8103009a157401880ad1c7211740ad83810dba054445c81931106058c0d48b8718520fb40ea89fe807b016402680ad00d200c403e81c50fb618843a0819300ba13340c5803d0ac20d2471c405d815a01a43ed80310c421d04057801b80da01640a181930146019c026855d01ee027c1489405116e01ec450801b2532036a02cc04d0ad202b2026c069006202b403e81c5009a188403586d8809b010408f80af00d203dc04f807502420fc403d403180d201640c980311c72013403680ad00fa071450a87390ac20d243144059806238e404b811501ee02b409681810296068c563817100b100c6026806d012e045407b80ad083e0564018819303460604563817300d254f406d82d5026e2ba416d818a806301a4056811502b2025c04f803104ba059c4c28aaf020a02ba018c0ad0b6204540ac804d00da013c04b80f7013e050c07f80af0246180c5578abd0b8618a4a6f84cd01b600c40c5404d822a03dc04f804d1c720b4c46084a102b2228446d8e23015d0136034831d012e045407b80ad00fa071402e804d0326068c0c0899d0dda01660a18063015d0136056829505fe0192020c05900d1009e0138727000e0f5c49694e50ca60dcc12b85130cb2048c020851d0a72529472294e106ae4fdc11d85c7034603645ed808701f501061eb85610ace194c18e80550e4e151431780c90b821b343cb951e804f1c9c18e8055066e194c1a340078012008402080ad038a045401380690e4202bc082892d2b360c9c71c814301b61a9c10e889f000e05f2013c04100da00cc0048097022a02b401080692b3602bc4e4814302460554054802701b613240694027804e002408a88c30036062c44f94af10b61d0c03d4041809a017c02081c880bf0134004851301c101360108643004b0c7402a852b00120724396808b022e053412686530862095c1eb84490a2607bc007802503721574063815503e24f440c7889f1ae2216c2a8874309f6060a020c52b001200cc010871f012a15240ff85bf0a9614040a48041022e05342ff87010952041416f8b4f2c9612e2021c7290e5a069201cc0b300120342019c0e7025e008401c8131020a047c094803302720224393832701ae01340a28043125a06b2021c11f043a002c0218507035d00e609480330272039c101811e8067039c097805f026200e40108129025e04f408f861f0e3e00ca02fc039027a008418e81ab012a039c08f802725161eac0d74039807206b4010831d023e00242958131012a0414039889511b6017c073814503fe0554b3a813480e700240988027023e1d0c0d787ab01cd017e08f80e727b604a201cc0390042017c098815905a6230445088db0942071c082812e80bf017c026814480bf002409e8021023e04bca028103035e141c224800b01ad00e618e8039012a17fc08f805f027a14ac465405f8262180c09740398bfe047c004813d007204d4300812e809b047c12b80e68073002409e802101ce04bc3918033866e06bca0281f4804300840eb402b8c1205a472d85890162532c9b340238ae604045d94021813e0016002831d07ae01540bb80212b2600ca010c021000a5394015815f0ca6095c289871f11fa529c1738033253a0dd411d80b5032d008602c813b0d521a8c002802108620f5c03088fd2b2e00443db81268043008402c861d00650086a338058800b00140158094800b00ac12b87a1000a04aa004c02100d200e40368023001207cc266804c807300241228069063a008c2d580092b1a4ff4470855d028e058c0b68039009e01dc0c98e390286009c9dc80a3113e22d414880ae8073008c00485ab27fa1f6c470958d0c3614ac44580a70e462a040f188790d361374a7082e91c96564a011c0ad00430914004c009015a14ac30c80210f4a0012010c1c900130084004808100a602f412181c10046039c9448701011e075c124844901a9008e30a94668013020429586150b561e94470805f03f6002407181a702220634251815300e60234099819b0276008c01c89f513de279c1a2940c811b01cc4708009031a020429586150f4a0444169805f03f6069c0a980e3094616ac36b8701011a024c38f8a6e812718540e681e32d6a11ec1a28438811b292c4fa86cb13bd01ce4708009031a020429586150f4a044416980e3094601cc2d58a810a4e4e6c34c84970d5604cc380808d01762a942a88c96811b14ac2d5852700e62a0405086bd09fd002604088e100be07ec29586150f4a0024046809327361a6409a8139035a03e40d0881507e6122c05c40938012020447086150126519c0d640238c2a05ac09d815d003e004447080810a561e940f193872a561a6c34793d50045024e04086150a561e94470805f03f600240469467059a04d409c81a10946224c1f98a59145a1ffc245835102264f5cae3408d80120204470805f03f614ac30a87a52d6a06740468039012606b201cc13b0071024e09a81390342128c44983f3039a2962046c0090102238402f81fb0a5618543d285ab273604d409c81ad01f206841f98153017202ec1f282b880bf14ac278805f091e5ad2004c8e1010214ac30a87a50dae) (q (ReplayFast.packedGroup 5 0x4c2ba8005002e016a009c0050012005400981b301f603b4010940502ad004e00a80210012004c00b80190c9603c200cc0bf002f00140048001004e04aa009c015000a048c0108003006200240c481550002112406681070a26008400b821309c2004c2ae88c703e2065408c825302d219742c8955f01d1005e32981c2802b0054a5881c2802b0024000847d06e6005c00a94b1017d005e000864d0ca606ea00ac005001201042b980150c06005a00ac005002a005ea58805a802b000428a864d08fa00c400281010032170c2e38bcd0092348c22480c3002e1a2434680eb002a08f46588cf719e605e4192845719b900660aa80010a2a00c4627801901222b5a00cc0570002012c628854315ad00160008037000a00cc2e781ae800b001401b8001003211240664019805e000430f81ab00120314294850700421514add84490d2200f40b28161007201140674005806e000430f80050a52141c2a295bb0002187c0178037000a141c2948545001a1bfc0628021001215842b3801903620924306810c8033000430f85070a5215140628021003203f40df80430e5200f4022c1030c021fdc3c8936317a500662b385610002187c28385290a8a003437f80c50042092400c81030c1a037200cc0c5004209c416885610002187c28385290a8a003401e93630afe006434095fe807b141c29484fb09f2003c05b40198ace1584294850706f2270c5d5838303f90016000861f0312061428981c32962006400281190206002a01bc0010a2600c4275802f0002187c0048037027e06fc0858449017e194c38f854507ae0064a5282e906e6046c3ea87db27ee10540ad809d0e0211c201bc009006e06dc01e8041a96203c201ec001089202cc30f80210206002c028801901e100de01780010ae600dc01094050a06032c0d882710892058201bc03109d600bc000800908fa023c1b986590002187c0478391015600542b980370612023c2248a2305e617f40234037811e187c0b7851f03ee35a40234031806652c4073402f86aa000200dc1691725005e00085190c3a1ca4024401580ae000402281388013000430894670012000429586110b562a04003847d0a2a08842b0929d001a12240f58315042a0054037852b0c2216ac5408515253a0034244847d0ac24fac11080370c9a4e1422484330d1a512400a82ed101e005c18f83bf00f1002600080090a561844219805a8003013c0008041000d0006056809f009e03dc020811f006201a40268059028600f403a87f70002026405781030036180402e84f1005d01765b98ac50b82073c0f683d8800302bc0348031015a01f40e2804f0002) (ReplayFast.packedGroup 3 0x652009c0010c3e14b42b0856706e616f454c85270d661ac40f48013280a00841ae81dd07820bb4116802300e1004e0f080850ec1004600680010006519c30f852d0a261a4400480c10022007c03f942d0426138c033865706e6170c01f89db13da07e42ca801d09b626fa006c00300c206ea002c61f0a5a048c23e8a7d045a0edc1d481248007000400480130aea14a40028003004e19ea001c0010012004c2ba80050246005401080030a0e14a4018800d0c5e014c07881bb0fee11240aa802901aa053c005807f023a08fc00d400d800215d4294850706f202542a48269001a112433b81df03fa194200ac0010012))) (q (ReplayFast.packedGroup 2 0x60c2838449018e002c0c781c90a0e14a438f83f10ca610c4007826909f619c415094c90aa20ebc6b8829c800b0534001c0010012000ca338061001a004400280bf0002144ca33861f0e2a018422480c1002611f427081410c8e0c7402a80f1000211f40108103280a05fc07680cd02aa002c03181190056) (q (ReplayFast.packedGroup 1 0x1412b8002800b000c00086f50391000e0028009000e00840018001004a00b2004c003006900160028003000206e4041808b01e600ec02b8103280a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38385 : (runProg 6 (evenMask 217) (s38385,get4 s38385 0) p38385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h71 h98 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u6 Z1909 6) 37) 38)
  have u46 := (R u38 (R u37 (R u6 Z1914 6) 37) 38)
  have u54 := (R u38 (R u37 (R u6 Z1915 6) 37) 38)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,(R (R Z7138 u71 71) u108 108),(R u1 Z3 1)⟩,⟨(R u1 Z842 1),Z4198,(R Z7580 u40 40),(R u1 Z842 1)⟩,⟨Z1475,Z5093,Z1475,Z1475⟩,⟨Z2441,(R Z6418 u40 40),Z2441,Z2441⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3321,(R Z7235 u54 54),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u116 Z1019 116),Z4582,Z7703,(R u116 Z1019 116)⟩,⟨(R u27 Z1571 27),Z5261,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2680 116),(R Z6635 u108 108),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z578,Z3572,Z7342,Z578⟩,⟨Z1164,(R Z4786 u8 8),Z1164,Z1164⟩,⟨Z1818,Z5714,Z1818,Z1818⟩,⟨Z2868,Z6795,Z2868,Z2868⟩⟩,⟨⟨Z728,Z3868,Z7459,Z728⟩,⟨Z1324,(R Z4903 u8 8),Z1324,Z1324⟩,⟨(R Z2220 u108 108),(R Z6162 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2978 121),(R Z7042 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3266,(R (R Z7157 u71 71) u108 108),(R u65 Z31 65)⟩,⟨Z904,Z4274,(R Z7613 u108 108),Z904⟩,⟨Z1501,Z5113,Z1501,Z1501⟩,⟨Z2477,(R Z6470 u46 46),Z2477,Z2477⟩⟩,⟨⟨(R u1 Z408 1),Z3376,(R Z7267 u40 40),(R u1 Z408 1)⟩,⟨Z1044,Z4702,(R Z7722 u46 46),Z1044⟩,⟨Z1620,Z5338,Z1620,Z1620⟩,⟨(R u116 Z2696 116),(R Z6702 u54 54),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z612,Z3616,(R Z7376 u40 40),Z612⟩,⟨Z1203,(R Z4811 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1901 101),Z5819,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2898 116),Z6816,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z771 u71 71),(R Z3990 u8 8),Z7489,(R Z771 u71 71)⟩,⟨(R u27 Z1365 27),Z4932,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2238,Z6236,Z2238,Z2238⟩,⟨(R Z3074 u52 52),(R (R Z7062 u46 46) u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3282,(R Z7182 u46 46),(R u1 Z89 1)⟩,⟨Z932,Z4366,Z7642,Z932⟩,⟨Z1528,Z5145,Z1528,Z1528⟩,⟨(R (R (R Z2564 u34 34) u52 52) u54 54),(R Z6508 u108 108),(R (R (R Z2564 u34 34) u52 52) u54 54),(R (R (R Z2564 u34 34) u52 52) u54 54)⟩⟩,⟨⟨Z484,Z3436,Z7293,Z484⟩,⟨Z1095,(R Z4747 u8 8),(R Z7785 u46 46),Z1095⟩,⟨Z1644,Z5433,Z1644,Z1644⟩,⟨Z2784,(R (R Z6745 u54 54) u71 71),Z2784,Z2784⟩⟩,⟨⟨Z668,Z3752,Z7400,Z668⟩,⟨Z1230,(R Z4838 u8 8),Z1230,Z1230⟩,⟨Z2056,Z5974,Z2056,Z2056⟩,⟨(R u57 Z2928 57),Z6837,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4054,(R Z7516 u46 46),(R Z798 u8 8)⟩,⟨(R u91 Z1391 91),Z5008,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z6276,Z2367,Z2367⟩,⟨(R u121 Z3144 121),(R (R Z7088 u71 71) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z172,Z3304,(R Z7208 u108 108),Z172⟩,⟨(R u91 Z979 91),Z4506,(R Z7672 u108 108),(R u91 Z979 91)⟩,⟨Z1545,Z5178,Z1545,Z1545⟩,⟨(R u98 Z2586 98),(R (R Z6604 u40 40) u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u27 Z522 27),Z3508,(R Z7317 u54 54),(R u27 Z522 27)⟩,⟨Z1130,(R Z4765 u8 8),(R (R Z7818 u46 46) u108 108),Z1130⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5489,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R Z2827 u39 39) u53 53),Z6764,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z700,Z3823,(R Z7426 u40 40),Z700⟩,⟨Z1246,(R Z4874 u8 8),Z1246,Z1246⟩,⟨(R u98 Z2148 98),(R Z6114 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2945 121),(R Z6864 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z816,Z4134,(R Z7550 u108 108),Z816⟩,⟨(R u91 Z1425 91),Z5069,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6340 u54 54),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3201,(R (R Z7110 u40 40) u71 71),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3247,(R Z7143 u71 71),(R u1 Z10 1)⟩,⟨(R u65 Z866 65),Z4214,(R Z7585 u54 54),(R u65 Z866 65)⟩,⟨Z1482,Z5098,Z1482,Z1482⟩,⟨(R (R Z2457 u40 40) u46 46),Z6432,(R (R Z2457 u40 40) u46 46),(R (R Z2457 u40 40) u46 46)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3337,(R Z7242 u46 46),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1026,Z4614,(R Z7707 u40 40),Z1026⟩,⟨(R u91 Z1585 91),Z5287,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2684 116),(R Z6645 u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z587,Z3578,(R Z7347 u46 46),Z587⟩,⟨Z1178,(R Z4795 u8 8),Z1178,Z1178⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5731,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z6800 u46 46),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z733,Z3876,(R (R Z7465 u40 40) u54 54),Z733⟩,⟨Z1345,Z4910,Z1345,Z1345⟩,⟨Z2225,Z6178,Z2225,Z2225⟩,⟨(R u121 Z2982 121),(R (R Z7047 u46 46) u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3270,(R (R Z7162 u46 46) u71 71),(R u1 Z37 1)⟩,⟨Z909,Z4306,(R Z7618 u46 46),Z909⟩,⟨Z1508,Z5120,Z1508,Z1508⟩,⟨(R Z2486 u108 108),Z6476,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3385,(R (R Z7272 u46 46) u108 108),(R u65 Z434 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4722,(R Z7730 u54 54),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1626,Z5354,Z1626,Z1626⟩,⟨(R u101 Z2729 101),Z6712,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3642,(R Z7381 u108 108),(R Z616 u108 108)⟩,⟨Z1210,(R Z4815 u8 8),Z1210,Z1210⟩,⟨(R u101 Z1985 101),Z5834,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u116 Z2902 116),(R Z6822 u108 108),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4006 u8 8),Z7496,(R Z776 u71 71)⟩,⟨(R u91 Z1378 91),Z4936,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2243,Z6248,Z2243,Z2243⟩,⟨(R u116 Z3096 116),(R Z7067 u71 71),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3292,Z7188,(R u1 Z101 1)⟩,⟨Z936,Z4382,(R Z7657 u54 54),Z936⟩,⟨Z1532,Z5159,Z1532,Z1532⟩,⟨(R u116 Z2571 116),(R Z6522 u54 54),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z497,Z3443,(R Z7299 u40 40),Z497⟩,⟨Z1100,(R Z4752 u8 8),(R (R Z7798 u40 40) u108 108),Z1100⟩,⟨Z1649,Z5447,Z1649,Z1649⟩,⟨Z2792,Z6749,Z2792,Z2792⟩⟩,⟨⟨Z672,Z3758,(R Z7405 u46 46),Z672⟩,⟨Z1234,(R Z4846 u8 8),Z1234,Z1234⟩,⟨(R Z2060 u102 102),Z5995,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u121 Z2932 121),(R Z6850 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z804,Z4074,(R Z7533 u46 46),Z804⟩,⟨(R u27 Z1395 27),Z5018,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),Z6300,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3158,(R Z7093 u71 71),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z182,Z3308,Z7215,Z182⟩,⟨Z989,Z4526,(R Z7677 u46 46),Z989⟩,⟨Z1550,Z5182,Z1550,Z1550⟩,⟨Z2620,(R (R Z6608 u40 40) u46 46),Z2620,Z2620⟩⟩,⟨⟨(R u91 Z544 91),Z3515,(R Z7325 u108 108),(R u91 Z544 91)⟩,⟨Z1139,(R Z4769 u8 8),(R (R Z7824 u54 54) u108 108),Z1139⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5503,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2840,(R Z6773 u46 46),Z2840,Z2840⟩⟩,⟨⟨Z707,Z3829,(R Z7431 u54 54),Z707⟩,⟨Z1252,(R Z4883 u8 8),Z1252,Z1252⟩,⟨(R u98 Z2161 98),(R Z6134 u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2949 57),(R Z6869 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z820,Z4150,(R Z7555 u46 46),Z820⟩,⟨(R u91 Z1429 91),Z5073,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,(R Z6370 u40 40),Z2414,Z2414⟩,⟨Z3205,(R (R Z7115 u54 54) u71 71),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3257,(R (R Z7147 u40 40) u71 71),(R u65 Z20 65)⟩,⟨Z883,Z4238,(R Z7602 u54 54),Z883⟩,⟨Z1489,Z5103,Z1489,Z1489⟩,⟨Z2463,Z6452,Z2463,Z2463⟩⟩,⟨⟨Z398,Z3352,Z7247,Z398⟩,⟨(R u116 Z1030 116),Z4642,(R (R Z7712 u46 46) u108 108),(R u116 Z1030 116)⟩,⟨(R u91 Z1592 91),Z5294,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2688 116),(R Z6654 u46 46),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z591,Z3593,(R Z7363 u108 108),Z591⟩,⟨(R Z1195 u71 71),(R Z4800 u8 8),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u116 Z1854 116),Z5748,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2889,Z6805,Z2889,Z2889⟩⟩,⟨⟨Z739,Z3882,(R (R Z7471 u54 54) u108 108),Z739⟩,⟨Z1352,Z4917,Z1352,Z1352⟩,⟨Z2230,(R Z6204 u40 40),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7052 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3274,(R (R Z7170 u54 54) u71 71),(R u1 Z43 1)⟩,⟨Z920,Z4330,(R Z7630 u54 54),Z920⟩,⟨Z1515,Z5134,Z1515,Z1515⟩,⟨(R u121 Z2519 121),Z6489,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3412,(R Z7277 u108 108),(R u65 Z450 65)⟩,⟨Z1075,(R Z4734 u8 8),(R (R Z7773 u40 40) u54 54),Z1075⟩,⟨Z1630,Z5390,Z1630,Z1630⟩,⟨(R u101 Z2738 101),(R Z6734 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z624,Z3652,(R Z7386 u46 46),Z624⟩,⟨Z1219,(R Z4821 u8 8),Z1219,Z1219⟩,⟨(R u101 Z1996 101),Z5871,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2909,Z6827,Z2909,Z2909⟩⟩,⟨⟨Z781,(R Z4022 u8 8),(R Z7505 u108 108),Z781⟩,⟨(R u91 Z1382 91),Z4956,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),(R Z6264 u40 40),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),(R (R Z7074 u40 40) u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3296,(R Z7195 u108 108),(R u65 Z129 65)⟩,⟨(R u27 Z947 27),Z4410,(R Z7662 u40 40),(R u27 Z947 27)⟩,⟨Z1537,Z5168,Z1537,Z1537⟩,⟨(R u116 Z2578 116),(R Z6570 u40 40),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z501,Z3449,(R Z7304 u54 54),Z501⟩,⟨(R u6 Z1107 6),(R Z4756 u8 8),(R (R Z7803 u40 40) u46 46),(R u6 Z1107 6)⟩,⟨Z1653,Z5455,Z1653,Z1653⟩,⟨(R Z2803 u102 102),Z6755,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z677,Z3764,Z7411,Z677⟩,⟨Z1238,(R Z4852 u8 8),Z1238,Z1238⟩,⟨(R u121 Z2093 121),(R Z6004 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),Z6855,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z808,Z4094,(R (R Z7540 u40 40) u46 46),Z808⟩,⟨(R u27 Z1401 27),Z5038,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),(R Z6318 u40 40),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3186,(R (R Z7099 u40 40) u71 71),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z187,Z3312,Z7222,Z187⟩,⟨Z1001,Z4542,(R Z7685 u54 54),Z1001⟩,⟨(R u27 Z1554 27),Z5190,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2630 116),(R Z6622 u40 40),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3524,Z7332,(R u91 Z554 91)⟩,⟨(R Z1146 u70 70),(R Z4776 u8 8),(R Z7832 u108 108),(R Z1146 u70 70)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5538,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2852,Z6781,Z2852,Z2852⟩⟩,⟨⟨Z716,Z3854,(R Z7437 u108 108),Z716⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4887 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R Z6141 u71 71) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2953 57),Z6876,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z824,Z4166,(R Z7564 u54 54),Z824⟩,⟨Z1450,Z5084,Z1450,Z1450⟩,⟨Z2427,(R Z6376 u108 108),Z2427,Z2427⟩,⟨Z3209,(R (R Z7120 u40 40) u71 71),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3262,(R (R (R Z7152 u46 46) u71 71) u108 108),(R u65 Z25 65)⟩,⟨Z894,Z4254,(R Z7607 u40 40),Z894⟩,⟨Z1496,Z5109,Z1496,Z1496⟩,⟨Z2470,(R Z6465 u108 108),Z2470,Z2470⟩⟩,⟨⟨(R (R Z402 u70 70) u71 71),Z3359,Z7263,(R (R Z402 u70 70) u71 71)⟩,⟨(R u116 Z1034 116),Z4666,(R Z7717 u108 108),(R u116 Z1034 116)⟩,⟨Z1606,Z5320,Z1606,Z1606⟩,⟨(R u116 Z2692 116),(R Z6666 u46 46),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z602,Z3603,(R (R Z7371 u40 40) u46 46),Z602⟩,⟨(R Z1199 u71 71),(R Z4805 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u116 Z1863 116),Z5752,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2893,(R Z6811 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z754,(R Z3974 u8 8),(R Z7477 u46 46),Z754⟩,⟨Z1356,Z4927,Z1356,Z1356⟩,⟨Z2234,Z6214,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7057 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3278,Z7175,(R u65 Z69 65)⟩,⟨Z927,Z4350,(R Z7636 u108 108),Z927⟩,⟨Z1521,Z5138,Z1521,Z1521⟩,⟨(R u121 Z2532 121),(R Z6502 u40 40),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z475,Z3418,(R Z7284 u54 54),Z475⟩,⟨Z1091,(R Z4739 u8 8),(R (R Z7779 u54 54) u108 108),Z1091⟩,⟨Z1636,Z5427,Z1636,Z1636⟩,⟨(R u101 Z2746 101),(R (R Z6740 u40 40) u71 71),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3719,(R Z7395 u54 54),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1225 u8 8),(R Z4825 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2046,Z5962,Z2046,Z2046⟩,⟨(R u57 Z2918 57),(R Z6832 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z789,(R Z4038 u8 8),Z7511,Z789⟩,⟨(R u91 Z1387 91),Z4965,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),(R Z6268 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),(R (R Z7079 u54 54) u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z161,Z3300,Z7200,Z161⟩,⟨(R u91 Z970 91),Z4470,(R (R Z7667 u46 46) u108 108),(R u91 Z970 91)⟩,⟨Z1541,Z5174,Z1541,Z1541⟩,⟨(R u116 Z2582 116),Z6596,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z509,Z3471,Z7311,Z509⟩,⟨Z1123,(R Z4761 u8 8),(R (R Z7809 u40 40) u54 54),Z1123⟩,⟨Z1657,Z5461,Z1657,Z1657⟩,⟨Z2811,Z6759,Z2811,Z2811⟩⟩,⟨⟨(R u6 Z685 6),Z3783,(R Z7417 u46 46),(R u6 Z685 6)⟩,⟨Z1242,(R Z4858 u8 8),Z1242,Z1242⟩,⟨(R u121 Z2106 121),(R Z6020 u54 54),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R (R Z6860 u40 40) u54 54),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z812,Z4118,(R Z7545 u40 40),Z812⟩,⟨(R u91 Z1421 91),Z5062,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,(R Z6326 u46 46),Z2392,Z2392⟩,⟨Z3194,(R Z7105 u71 71),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z191,Z3316,(R Z7230 u40 40),Z191⟩,⟨(R Z1014 u52 52),Z4566,(R Z7698 u108 108),(R Z1014 u52 52)⟩,⟨(R u27 Z1564 27),Z5201,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2675 116),(R (R Z6630 u46 46) u108 108),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z560,Z3546,(R Z7337 u46 46),Z560⟩,⟨Z1152,(R Z4782 u8 8),(R (R Z7841 u46 46) u54 54),Z1152⟩,⟨(R Z1812 u97 97),Z5677,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2856,(R Z6787 u46 46),Z2856,Z2856⟩⟩,⟨⟨(R Z722 u70 70),Z3861,Z7442,(R Z722 u70 70)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4899 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,(R (R Z6148 u46 46) u71 71),Z2207,Z2207⟩,⟨(R u121 Z2974 121),(R Z7038 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z828,Z4182,Z7573,Z828⟩,⟨Z1469,Z5088,Z1469,Z1469⟩,⟨Z2432,(R Z6390 u54 54),Z2432,Z2432⟩,⟨Z3232,(R (R Z7125 u54 54) u71 71),Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3241,(R (R Z7139 u46 46) u71 71),(R u1 Z5 1)⟩,⟨(R u1 Z849 1),Z4202,(R Z7581 u108 108),(R u1 Z849 1)⟩,⟨Z1476,Z5095,Z1476,Z1476⟩,⟨Z2442,(R Z6421 u108 108),Z2442,Z2442⟩⟩,⟨⟨(R (R u6 (R Z268 u5 5) 6) u8 8),Z3326,Z7237,(R (R u6 (R Z268 u5 5) 6) u8 8)⟩,⟨Z1021,Z4586,Z7704,Z1021⟩,⟨(R u27 Z1572 27),Z5264,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2681 116),(R Z6636 u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z580,Z3574,Z7344,Z580⟩,⟨Z1170,(R Z4787 u8 8),Z1170,Z1170⟩,⟨Z1827,Z5725,Z1827,Z1827⟩,⟨(R (R (R Z2880 u40 40) u52 52) u54 54),Z6797,(R (R (R Z2880 u40 40) u52 52) u54 54),(R (R (R Z2880 u40 40) u52 52) u54 54)⟩⟩,⟨⟨Z729,Z3873,(R (R Z7461 u40 40) u108 108),Z729⟩,⟨Z1329,Z4904,Z1329,Z1329⟩,⟨(R Z2221 u108 108),(R Z6164 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2979 121),(R Z7044 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3267,(R (R Z7158 u46 46) u71 71),(R (R u65 Z34 65) u97 97)⟩,⟨Z905,Z4286,(R (R Z7615 u54 54) u108 108),Z905⟩,⟨Z1502,Z5114,Z1502,Z1502⟩,⟨Z2481,(R Z6471 u46 46),Z2481,Z2481⟩⟩,⟨⟨(R u1 Z411 1),Z3378,(R (R Z7269 u40 40) u54 54),(R u1 Z411 1)⟩,⟨Z1053,Z4710,(R Z7724 u54 54),Z1053⟩,⟨Z1621,Z5339,Z1621,Z1621⟩,⟨(R u116 Z2697 116),(R Z6704 u54 54),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z613 u108 108),Z3618,(R (R Z7377 u46 46) u108 108),(R Z613 u108 108)⟩,⟨Z1205,(R Z4812 u8 8),Z1205,Z1205⟩,⟨(R u101 Z1902 101),Z5821,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2899,Z6818,Z2899,Z2899⟩⟩,⟨⟨(R Z772 u71 71),(R Z3994 u8 8),(R Z7493 u40 40),(R Z772 u71 71)⟩,⟨(R u27 Z1371 27),Z4933,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨Z3075,(R Z7063 u71 71),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3283,Z7183,(R u1 Z92 1)⟩,⟨Z933,Z4370,(R Z7652 u40 40),Z933⟩,⟨Z1529,Z5151,Z1529,Z1529⟩,⟨(R (R (R Z2567 u34 34) u52 52) u54 54),(R Z6512 u46 46),(R (R (R Z2567 u34 34) u52 52) u54 54),(R (R (R Z2567 u34 34) u52 52) u54 54)⟩⟩,⟨⟨Z485,Z3437,Z7294,Z485⟩,⟨Z1096,(R Z4749 u8 8),(R Z7788 u54 54),Z1096⟩,⟨Z1646,Z5435,Z1646,Z1646⟩,⟨Z2786,(R Z6746 u71 71),Z2786,Z2786⟩⟩,⟨⟨Z669,Z3754,Z7402,Z669⟩,⟨Z1231,(R Z4840 u8 8),Z1231,Z1231⟩,⟨Z2057,Z5982,Z2057,Z2057⟩,⟨(R u57 Z2929 57),Z6838,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4058,Z7517,(R Z799 u8 8)⟩,⟨(R u91 Z1392 91),Z5011,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,Z6294,Z2368,Z2368⟩,⟨(R u121 Z3149 121),(R (R Z7089 u46 46) u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨Z176,Z3305,(R Z7209 u46 46),Z176⟩,⟨(R u91 Z980 91),Z4514,(R Z7673 u46 46),(R u91 Z980 91)⟩,⟨Z1546,Z5179,Z1546,Z1546⟩,⟨(R u98 Z2587 98),(R (R Z6605 u40 40) u46 46),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u27 Z528 27),Z3509,Z7320,(R u27 Z528 27)⟩,⟨Z1132,(R Z4766 u8 8),(R (R (R Z7820 u46 46) u54 54) u108 108),Z1132⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5490,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2830 u39 39) u53 53),Z6768,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z701,Z3824,(R Z7427 u108 108),Z701⟩,⟨Z1247,(R Z4875 u8 8),Z1247,Z1247⟩,⟨Z2150,(R Z6118 u71 71),Z2150,Z2150⟩,⟨Z2946,(R (R Z6866 u54 54) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z817,Z4138,(R Z7551 u108 108),Z817⟩,⟨(R u91 Z1426 91),Z5070,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2407 u39 39),Z6350,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3202,(R (R Z7111 u71 71) u108 108),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3251,(R Z7144 u71 71),(R u1 Z15 1)⟩,⟨(R u65 Z868 65),Z4218,Z7586,(R u65 Z868 65)⟩,⟨Z1483,Z5099,Z1483,Z1483⟩,⟨(R Z2458 u46 46),(R Z6438 u54 54),(R Z2458 u46 46),(R Z2458 u46 46)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3339,Z7243,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1027,Z4622,(R (R Z7709 u40 40) u54 54),Z1027⟩,⟨(R u91 Z1586 91),Z5288,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2685 116),(R Z6647 u108 108),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z588,Z3579,Z7348,Z588⟩,⟨Z1183,(R Z4797 u8 8),Z1183,Z1183⟩,⟨(R u98 Z1848 98),Z5734,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2886 116),Z6801,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z735,Z3879,(R Z7466 u40 40),Z735⟩,⟨Z1347,Z4911,Z1347,Z1347⟩,⟨Z2226,(R Z6201 u40 40),Z2226,Z2226⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7048 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3271,(R (R Z7164 u54 54) u71 71),(R u1 Z38 1)⟩,⟨Z911,Z4314,(R (R Z7620 u46 46) u54 54),Z911⟩,⟨Z1509,Z5129,Z1509,Z1509⟩,⟨(R Z2487 u108 108),(R Z6482 u54 54),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3386,(R Z7273 u108 108),(R u65 Z437 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4726,(R Z7731 u54 54),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1627,Z5366,Z1627,Z1627⟩,⟨(R u101 Z2732 101),(R Z6731 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z617 u108 108),Z3645,(R Z7382 u108 108),(R Z617 u108 108)⟩,⟨Z1212,(R Z4818 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1986 101),Z5849,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u116 Z2903 116),(R Z6823 u46 46),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z777,(R Z4010 u8 8),(R Z7498 u54 54),Z777⟩,⟨(R u91 Z1379 91),Z4937,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z6258,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),(R Z7068 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3293,Z7189,(R u65 Z116 65)⟩,⟨(R u27 Z938 27),Z4390,Z7659,(R u27 Z938 27)⟩,⟨Z1533,Z5162,Z1533,Z1533⟩,⟨(R u98 Z2573 98),(R Z6524 u54 54),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z498,Z3445,(R Z7300 u108 108),Z498⟩,⟨(R u6 Z1101 6),(R Z4753 u8 8),(R (R (R Z7800 u40 40) u54 54) u108 108),(R u6 Z1101 6)⟩,⟨Z1650,Z5450,Z1650,Z1650⟩,⟨Z2794,Z6750,Z2794,Z2794⟩⟩,⟨⟨(R u6 Z673 6),Z3760,Z7406,(R u6 Z673 6)⟩,⟨Z1235,(R Z4847 u8 8),Z1235,Z1235⟩,⟨(R Z2061 u102 102),(R Z5998 u40 40),(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u121 Z2933 121),Z6851,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z805,Z4078,(R Z7536 u54 54),Z805⟩,⟨(R u27 Z1396 27),Z5019,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2377 u102 102),Z6302,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3180 u54 54),(R Z7094 u71 71),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z184,Z3309,(R Z7219 u40 40),Z184⟩,⟨Z992,Z4530,(R Z7679 u54 54),Z992⟩,⟨Z1551,Z5187,Z1551,Z1551⟩,⟨(R u116 Z2621 116),(R Z6610 u40 40),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3517,(R Z7326 u46 46),(R u91 Z546 91)⟩,⟨(R Z1142 u70 70),(R Z4770 u8 8),(R Z7825 u108 108),(R Z1142 u70 70)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨Z2841,(R Z6776 u54 54),Z2841,Z2841⟩⟩,⟨⟨Z709,Z3830,Z7432,Z709⟩,⟨Z1253,(R Z4884 u8 8),Z1253,Z1253⟩,⟨Z2162,(R Z6136 u71 71),Z2162,Z2162⟩,⟨(R u57 Z2950 57),(R (R Z6871 u46 46) u54 54),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z821,Z4154,(R Z7556 u46 46),Z821⟩,⟨(R u91 Z1430 91),Z5074,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,(R Z6372 u40 40),Z2415,Z2415⟩,⟨Z3206,(R Z7116 u71 71),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,(R (R (R Z7149 u40 40) u54 54) u71 71),(R u65 Z21 65)⟩,⟨Z885,Z4242,Z7603,Z885⟩,⟨Z1493,Z5104,Z1493,Z1493⟩,⟨Z2464,Z6458,Z2464,Z2464⟩⟩,⟨⟨Z399,Z3353,(R Z7257 u40 40),Z399⟩,⟨(R u116 Z1031 116),Z4654,(R Z7713 u108 108),(R u116 Z1031 116)⟩,⟨(R u91 Z1596 91),Z5309,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2689 116),(R Z6656 u46 46),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z592,Z3596,(R Z7364 u46 46),Z592⟩,⟨Z1196,(R Z4801 u8 8),Z1196,Z1196⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5749,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2890 116),Z6806,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z742,Z3883,(R Z7472 u108 108),Z742⟩,⟨Z1353,Z4920,Z1353,Z1353⟩,⟨Z2231,(R Z6206 u108 108),Z2231,Z2231⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7053 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3275,(R (R Z7171 u54 54) u71 71),(R u65 Z63 65)⟩,⟨Z923,Z4334,Z7632,Z923⟩,⟨Z1516,Z5135,Z1516,Z1516⟩,⟨(R u121 Z2523 121),Z6490,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z455,Z3413,(R Z7278 u46 46),Z455⟩,⟨Z1077,(R Z4736 u8 8),(R Z7775 u40 40),Z1077⟩,⟨Z1631,Z5420,Z1631,Z1631⟩,⟨(R u101 Z2740 101),(R Z6736 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z630,Z3658,(R Z7387 u46 46),Z630⟩,⟨(R Z1222 u8 8),(R Z4822 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1998 101),Z5872,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2914 57),Z6828,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z783,(R Z4026 u8 8),(R Z7506 u46 46),Z783⟩,⟨(R u91 Z1383 91),Z4958,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),(R Z6265 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R (R Z7075 u71 71) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3297,(R Z7196 u46 46),(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z4414,(R (R Z7664 u40 40) u54 54),(R u27 Z954 27)⟩,⟨Z1538,Z5169,Z1538,Z1538⟩,⟨(R u116 (R u98 Z2579 98) 116),(R Z6578 u46 46),(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩⟩,⟨⟨Z504,Z3458,Z7305,Z504⟩,⟨(R u6 Z1109 6),(R Z4757 u8 8),(R (R (R Z7805 u40 40) u46 46) u54 54),(R u6 Z1109 6)⟩,⟨Z1654,Z5456,Z1654,Z1654⟩,⟨(R Z2804 u102 102),(R Z6756 u40 40),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u6 Z679 6),Z3775,Z7412,(R u6 Z679 6)⟩,⟨Z1239,(R Z4855 u8 8),Z1239,Z1239⟩,⟨(R u121 Z2096 121),(R Z6006 u46 46),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),(R (R Z6856 u40 40) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z809,Z4106,(R Z7541 u40 40),Z809⟩,⟨(R u27 Z1402 27),Z5041,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R Z6321 u108 108),Z2382,Z2382⟩,⟨Z3187,(R (R Z7100 u71 71) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z188,Z3313,(R Z7224 u54 54),Z188⟩,⟨Z1003,Z4546,(R Z7686 u54 54),Z1003⟩,⟨(R u27 Z1558 27),Z5191,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,(R Z6624 u40 40),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z555 91),Z3525,Z7334,(R u91 Z555 91)⟩,⟨(R Z1147 u70 70),(R Z4777 u8 8),(R (R Z7834 u46 46) u54 54),(R Z1147 u70 70)⟩,⟨(R Z1789 u33 33),Z5559,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2853,Z6782,Z2853,Z2853⟩⟩,⟨⟨(R Z718 u70 70),Z3858,(R Z7438 u46 46),(R Z718 u70 70)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2175,(R (R Z6142 u71 71) u108 108),Z2175,Z2175⟩,⟨(R u57 Z2954 57),(R Z6881 u54 54),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z825,Z4170,(R Z7570 u40 40),Z825⟩,⟨Z1455,Z5085,Z1455,Z1455⟩,⟨Z2429,(R Z6378 u46 46),Z2429,Z2429⟩,⟨Z3210,(R (R Z7121 u71 71) u108 108),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,(R (R Z7153 u71 71) u108 108),(R u65 Z26 65)⟩,⟨Z896,Z4258,(R (R Z7609 u40 40) u54 54),Z896⟩,⟨Z1498,Z5110,Z1498,Z1498⟩,⟨Z2471,(R Z6466 u108 108),Z2471,Z2471⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z3372,Z7264,(R (R Z403 u70 70) u71 71)⟩,⟨(R u116 Z1035 116),Z4670,(R Z7718 u46 46),(R u116 Z1035 116)⟩,⟨Z1608,Z5324,Z1608,Z1608⟩,⟨(R u116 Z2693 116),(R Z6670 u46 46),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z603,Z3613,(R Z7372 u40 40),Z603⟩,⟨(R Z1200 u71 71),(R Z4806 u8 8),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u101 Z1895 101),Z5761,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2895,(R Z6812 u46 46),Z2895,Z2895⟩⟩,⟨⟨Z757,(R Z3978 u8 8),(R Z7480 u54 54),Z757⟩,⟨Z1357,Z4928,Z1357,Z1357⟩,⟨Z2235,(R Z6222 u54 54),Z2235,Z2235⟩,⟨Z3052,(R Z7059 u71 71),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3279,Z7177,(R u98 (R u65 Z70 65) 98)⟩,⟨Z929,Z4354,(R Z7637 u46 46),Z929⟩,⟨Z1525,Z5140,Z1525,Z1525⟩,⟨(R Z2537 u97 97),(R Z6504 u40 40),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z480,Z3432,Z7285,Z480⟩,⟨Z1092,(R Z4741 u8 8),(R Z7780 u108 108),Z1092⟩,⟨Z1640,Z5428,Z1640,Z1640⟩,⟨Z2748,(R (R Z6741 u71 71) u108 108),Z2748,Z2748⟩⟩,⟨⟨Z660,Z3722,(R Z7396 u54 54),Z660⟩,⟨(R Z1227 u8 8),(R Z4826 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2047,Z5966,Z2047,Z2047⟩,⟨(R u57 Z2921 57),(R Z6833 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z790,(R Z4042 u8 8),Z7513,Z790⟩,⟨(R u91 Z1388 91),Z4981,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R Z6270 u46 46),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R Z7080 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3301,Z7203,(R Z162 u8 8)⟩,⟨(R u91 Z971 91),Z4486,(R Z7668 u108 108),(R u91 Z971 91)⟩,⟨Z1542,Z5175,Z1542,Z1542⟩,⟨(R u116 (R u98 Z2583 98) 116),(R (R Z6601 u40 40) u108 108),(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨Z510,Z3472,(R Z7312 u40 40),Z510⟩,⟨Z1125,(R Z4762 u8 8),(R Z7810 u40 40),Z1125⟩,⟨Z1658,Z5466,Z1658,Z1658⟩,⟨Z2813,(R Z6761 u54 54),Z2813,Z2813⟩⟩,⟨⟨(R u6 Z688 6),Z3784,(R Z7420 u54 54),(R u6 Z688 6)⟩,⟨Z1243,(R Z4860 u8 8),Z1243,Z1243⟩,⟨(R Z2112 u97 97),(R Z6102 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2942 121),(R Z6861 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z813,Z4122,(R (R Z7546 u46 46) u108 108),Z813⟩,⟨(R u91 Z1422 91),Z5065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z6328 u46 46),Z2401,Z2401⟩,⟨Z3198,(R Z7106 u71 71),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z192,Z3317,(R Z7231 u108 108),Z192⟩,⟨(R Z1015 u52 52),Z4570,(R Z7699 u46 46),(R Z1015 u52 52)⟩,⟨(R u27 Z1565 27),Z5214,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2677 116),(R (R Z6632 u46 46) u108 108),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z565,Z3550,Z7338,Z565⟩,⟨Z1158,(R Z4783 u8 8),(R Z7846 u54 54),Z1158⟩,⟨(R Z1813 u97 97),Z5709,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2857,(R Z6790 u54 54),Z2857,Z2857⟩⟩,⟨⟨(R Z723 u70 70),Z3862,Z7443,(R Z723 u70 70)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4900 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,(R Z6150 u71 71),Z2214,Z2214⟩,⟨(R u121 Z2975 121),(R Z7039 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z829,Z4186,(R Z7575 u54 54),Z829⟩,⟨Z1470,Z5089,Z1470,Z1470⟩,⟨Z2433,(R Z6392 u54 54),Z2433,Z2433⟩,⟨Z3233,(R Z7126 u71 71),Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3245,(R Z7140 u71 71),(R u1 Z6 1)⟩,⟨(R u65 Z859 65),Z4206,(R Z7582 u46 46),(R u65 Z859 65)⟩,⟨Z1477,Z5096,Z1477,Z1477⟩,⟨Z2445,(R Z6423 u108 108),Z2445,Z2445⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3327,(R Z7240 u40 40),(R (R Z321 u5 5) u8 8)⟩,⟨(R u116 Z1022 116),Z4594,(R (R Z7705 u40 40) u108 108),(R u116 Z1022 116)⟩,⟨(R u91 Z1580 91),Z5269,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2682 116),(R (R Z6642 u54 54) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z583,Z3575,(R Z7345 u40 40),Z583⟩,⟨Z1175,(R Z4788 u8 8),Z1175,Z1175⟩,⟨(R (R (R Z1839 u34 34) u40 40) u52 52),Z5728,(R (R (R Z1839 u34 34) u40 40) u52 52),(R (R (R Z1839 u34 34) u40 40) u52 52)⟩,⟨(R (R Z2881 u52 52) u54 54),(R Z6798 u40 40),(R (R Z2881 u52 52) u54 54),(R (R Z2881 u52 52) u54 54)⟩⟩,⟨⟨Z731,Z3874,(R (R Z7462 u40 40) u46 46),Z731⟩,⟨Z1330,Z4906,Z1330,Z1330⟩,⟨Z2222,Z6170,Z2222,Z2222⟩,⟨(R u121 Z2980 121),(R (R Z7045 u40 40) u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨Z35,Z3268,(R (R (R Z7160 u46 46) u54 54) u71 71),Z35⟩,⟨Z906,Z4298,(R Z7616 u108 108),Z906⟩,⟨Z1504,Z5117,Z1504,Z1504⟩,⟨(R Z2482 u108 108),(R Z6472 u46 46),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u1 Z417 1),Z3382,(R Z7270 u40 40),(R u1 Z417 1)⟩,⟨(R Z1063 u5 5),Z4714,Z7725,(R Z1063 u5 5)⟩,⟨Z1622,Z5341,Z1622,Z1622⟩,⟨(R u116 Z2698 116),(R Z6706 u54 54),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z614 u108 108),Z3619,(R Z7378 u108 108),(R Z614 u108 108)⟩,⟨Z1206,(R Z4813 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1903 101),Z5822,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2900,Z6820,Z2900,Z2900⟩⟩,⟨⟨(R Z774 u71 71),(R Z3998 u8 8),(R Z7494 u108 108),(R Z774 u71 71)⟩,⟨(R u27 Z1372 27),Z4934,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R Z3076 u52 52),(R (R Z7065 u54 54) u71 71),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3284,(R Z7185 u54 54),(R u1 Z99 1)⟩,⟨Z934,Z4374,(R Z7653 u108 108),Z934⟩,⟨Z1530,Z5153,Z1530,Z1530⟩,⟨(R u116 Z2568 116),Z6514,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z488,Z3439,Z7295,Z488⟩,⟨Z1097,(R Z4750 u8 8),(R Z7794 u54 54),Z1097⟩,⟨Z1647,Z5436,Z1647,Z1647⟩,⟨Z2788,(R Z6747 u71 71),Z2788,Z2788⟩⟩,⟨⟨Z670,Z3756,(R Z7403 u40 40),Z670⟩,⟨Z1232,(R Z4842 u8 8),Z1232,Z1232⟩,⟨(R Z2058 u102 102),Z5993,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2930 121),(R Z6848 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4062,(R Z7519 u54 54),(R Z801 u8 8)⟩,⟨(R u91 Z1393 91),Z5014,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,Z6296,Z2371,Z2371⟩,⟨(R u121 Z3150 121),(R Z7090 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z178,Z3306,Z7210,Z178⟩,⟨(R u91 Z982 91),Z4518,(R (R Z7675 u46 46) u54 54),(R u91 Z982 91)⟩,⟨Z1548,Z5180,Z1548,Z1548⟩,⟨Z2594,(R (R Z6606 u40 40) u46 46),Z2594,Z2594⟩⟩,⟨⟨(R u27 Z531 27),Z3510,Z7321,(R u27 Z531 27)⟩,⟨Z1134,(R Z4767 u8 8),(R (R Z7821 u46 46) u108 108),Z1134⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5491,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2834,(R Z6771 u40 40),Z2834,Z2834⟩⟩,⟨⟨Z703,Z3825,(R Z7428 u46 46),Z703⟩,⟨Z1249,(R Z4876 u8 8),Z1249,Z1249⟩,⟨(R u98 Z2152 98),(R Z6122 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2947 57),(R Z6867 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z818,Z4142,(R Z7552 u46 46),Z818⟩,⟨(R u91 Z1427 91),Z5071,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,Z6354,Z2409,Z2409⟩,⟨Z3203,(R (R Z7112 u46 46) u71 71),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3252,(R (R (R Z7145 u40 40) u71 71) u108 108),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z875 65),Z4222,(R Z7597 u40 40),(R u65 Z875 65)⟩,⟨Z1487,Z5100,Z1487,Z1487⟩,⟨(R Z2460 u40 40),Z6442,(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨Z396,Z3341,(R Z7245 u54 54),Z396⟩,⟨(R u116 Z1028 116),Z4634,(R Z7710 u40 40),(R u116 Z1028 116)⟩,⟨(R u91 Z1590 91),Z5291,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2686 116),(R Z6649 u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z589,Z3589,(R Z7350 u54 54),Z589⟩,⟨Z1187,(R Z4798 u8 8),Z1187,Z1187⟩,⟨(R u116 Z1850 116),Z5735,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2887,(R Z6803 u54 54),Z2887,Z2887⟩⟩,⟨⟨Z737,Z3880,(R (R Z7468 u46 46) u108 108),Z737⟩,⟨Z1350,Z4914,Z1350,Z1350⟩,⟨Z2228,(R Z6202 u40 40),Z2228,Z2228⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7050 u54 54) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3272,(R Z7165 u71 71),(R u6 (R u1 Z40 1) 6)⟩,⟨Z914,Z4322,(R Z7621 u46 46),Z914⟩,⟨Z1510,Z5131,Z1510,Z1510⟩,⟨(R u57 Z2490 57),(R Z6484 u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3388,(R (R Z7275 u54 54) u108 108),(R u65 Z441 65)⟩,⟨Z1070,Z4730,(R (R Z7769 u40 40) u108 108),Z1070⟩,⟨Z1628,Z5371,Z1628,Z1628⟩,⟨(R u101 Z2734 101),(R Z6732 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z618,Z3647,(R Z7383 u46 46),Z618⟩,⟨Z1214,(R Z4819 u8 8),Z1214,Z1214⟩,⟨(R u101 Z1987 101),Z5869,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u116 Z2904 116),Z6824,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z778,(R Z4014 u8 8),Z7503,Z778⟩,⟨(R u91 Z1380 91),Z4952,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z6260,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R Z7070 u71 71),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3294,Z7190,(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z4394,(R (R Z7660 u40 40) u108 108),(R u27 Z941 27)⟩,⟨Z1535,Z5163,Z1535,Z1535⟩,⟨Z2574,Z6530,Z2574,Z2574⟩⟩,⟨⟨Z499,Z3446,(R Z7301 u46 46),Z499⟩,⟨(R u6 Z1103 6),(R Z4754 u8 8),(R (R Z7801 u40 40) u108 108),(R u6 Z1103 6)⟩,⟨Z1651,Z5452,Z1651,Z1651⟩,⟨(R Z2800 u102 102),Z6751,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z674,Z3762,(R Z7408 u54 54),Z674⟩,⟨Z1236,(R Z4848 u8 8),Z1236,Z1236⟩,⟨(R Z2063 u102 102),(R Z6000 u40 40),(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R u121 Z2934 121),(R Z6853 u54 54),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z806,Z4082,Z7537,Z806⟩,⟨(R u27 Z1399 27),Z5029,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2379 u102 102),Z6304,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3181 u46 46),(R Z7095 u71 71),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨Z185,Z3310,(R Z7220 u108 108),Z185⟩,⟨Z995,Z4534,Z7680,Z995⟩,⟨Z1552,Z5188,Z1552,Z1552⟩,⟨(R u116 Z2623 116),(R (R Z6618 u40 40) u54 54),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3519,(R Z7329 u54 54),(R u91 Z548 91)⟩,⟨(R Z1144 u70 70),(R Z4773 u8 8),(R (R Z7830 u54 54) u108 108),(R Z1144 u70 70)⟩,⟨Z1773,Z5507,Z1773,Z1773⟩,⟨Z2847,Z6779,Z2847,Z2847⟩⟩,⟨⟨Z710,Z3832,Z7433,Z710⟩,⟨Z1254,(R Z4885 u8 8),Z1254,Z1254⟩,⟨(R u98 Z2163 98),(R (R Z6138 u40 40) u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2951 57),(R Z6872 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z822,Z4158,(R Z7558 u54 54),Z822⟩,⟨Z1447,Z5077,Z1447,Z1447⟩,⟨Z2418,(R Z6374 u108 108),Z2418,Z2418⟩,⟨Z3207,(R Z7117 u71 71),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3259,(R (R Z7150 u40 40) u71 71),(R u65 Z22 65)⟩,⟨Z887,Z4246,(R (R Z7605 u40 40) u108 108),Z887⟩,⟨Z1494,Z5106,Z1494,Z1494⟩,⟨Z2465,Z6460,Z2465,Z2465⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z3355,(R Z7259 u46 46),(R (R Z400 u70 70) u71 71)⟩,⟨Z1032,Z4658,(R (R Z7715 u54 54) u108 108),Z1032⟩,⟨(R u91 Z1597 91),Z5313,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2690 116),(R (R Z6662 u46 46) u54 54),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z593,Z3601,(R Z7367 u54 54),Z593⟩,⟨(R Z1197 u71 71),(R Z4802 u8 8),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u98 Z1857 98),Z5750,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2891 116),Z6807,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z744,Z3884,(R Z7473 u108 108),Z744⟩,⟨Z1354,Z4922,Z1354,Z1354⟩,⟨Z2232,(R Z6208 u108 108),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7055 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3276,(R Z7172 u71 71),(R u65 Z64 65)⟩,⟨Z924,Z4338,Z7634,Z924⟩,⟨Z1518,Z5136,Z1518,Z1518⟩,⟨(R u121 Z2525 121),Z6491,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z459,Z3415,(R (R Z7280 u46 46) u54 54),Z459⟩,⟨Z1086,(R Z4737 u8 8),(R (R Z7776 u46 46) u108 108),Z1086⟩,⟨Z1632,Z5421,Z1632,Z1632⟩,⟨(R u101 Z2742 101),(R Z6737 u71 71),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3708,(R Z7389 u54 54),(R (R Z640 u5 5) u45 45)⟩,⟨Z1223,(R Z4823 u8 8),Z1223,Z1223⟩,⟨(R Z2009 u71 71),(R Z5958 u71 71),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨(R u57 Z2915 57),Z6830,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z784,(R Z4030 u8 8),Z7507,Z784⟩,⟨(R u91 Z1384 91),Z4963,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),(R Z6266 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),(R (R Z7076 u46 46) u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3298,Z7197,(R Z139 u71 71)⟩,⟨(R u91 Z964 91),Z4418,(R Z7665 u40 40),(R u91 Z964 91)⟩,⟨Z1539,Z5171,Z1539,Z1539⟩,⟨(R u116 Z2580 116),(R Z6590 u54 54),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z506,Z3469,Z7306,Z506⟩,⟨(R u6 Z1112 6),(R Z4759 u8 8),(R (R Z7806 u40 40) u46 46),(R u6 Z1112 6)⟩,⟨Z1655,Z5457,Z1655,Z1655⟩,⟨(R Z2805 u102 102),(R Z6757 u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u6 Z682 6),Z3776,(R Z7415 u40 40),(R u6 Z682 6)⟩,⟨Z1240,(R Z4856 u8 8),Z1240,Z1240⟩,⟨(R u121 Z2100 121),Z6010,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),(R (R Z6857 u40 40) u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z810,Z4110,(R (R Z7543 u40 40) u54 54),Z810⟩,⟨(R u27 Z1403 27),Z5058,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R Z6322 u108 108),Z2388,Z2388⟩,⟨Z3192,(R (R Z7101 u46 46) u71 71),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z189,Z3314,Z7227,Z189⟩,⟨(R Z1011 u52 52),Z4550,Z7687,(R Z1011 u52 52)⟩,⟨(R u27 Z1559 27),Z5192,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,(R Z6626 u40 40),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z557 91),Z3539,(R Z7335 u40 40),(R u91 Z557 91)⟩,⟨Z1148,(R Z4780 u8 8),(R Z7835 u46 46),Z1148⟩,⟨(R (R Z1791 u33 33) u39 39),Z5609,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2854,(R Z6785 u40 40),Z2854,Z2854⟩⟩,⟨⟨(R Z719 u70 70),Z3859,Z7439,(R Z719 u70 70)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4892 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2193,(R (R Z6143 u71 71) u108 108),Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R Z6882 u54 54),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z826,Z4174,(R Z7571 u108 108),Z826⟩,⟨Z1461,Z5086,Z1461,Z1461⟩,⟨Z2430,(R Z6380 u46 46),Z2430,Z2430⟩,⟨Z3211,(R (R Z7122 u46 46) u71 71),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3264,(R (R (R Z7155 u54 54) u71 71) u108 108),(R u65 Z28 65)⟩,⟨Z897,Z4266,(R Z7610 u40 40),Z897⟩,⟨Z1499,Z5111,Z1499,Z1499⟩,⟨Z2475,(R Z6467 u108 108),Z2475,Z2475⟩⟩,⟨⟨(R Z404 u71 71),Z3373,(R (R Z7265 u40 40) u108 108),(R Z404 u71 71)⟩,⟨Z1036,Z4674,(R (R Z7720 u46 46) u54 54),Z1036⟩,⟨Z1614,Z5329,Z1614,Z1614⟩,⟨(R u116 Z2694 116),Z6684,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z605,Z3614,(R (R Z7374 u40 40) u54 54),Z605⟩,⟨Z1201,(R Z4809 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1896 101),Z5762,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2896 116),Z6813,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z760,(R Z3982 u8 8),Z7481,Z760⟩,⟨Z1358,Z4929,Z1358,Z1358⟩,⟨Z2236,(R Z6224 u54 54),Z2236,Z2236⟩,⟨Z3064,(R (R Z7060 u40 40) u71 71),Z3064,Z3064⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3280,(R Z7180 u40 40),(R u98 (R u65 Z71 65) 98)⟩,⟨Z930,Z4358,Z7638,Z930⟩,⟨Z1526,Z5141,Z1526,Z1526⟩,⟨Z2541,(R Z6505 u108 108),Z2541,Z2541⟩⟩,⟨⟨Z481,Z3433,(R Z7290 u54 54),Z481⟩,⟨Z1093,(R Z4744 u8 8),(R Z7782 u46 46),Z1093⟩,⟨Z1641,Z5430,Z1641,Z1641⟩,⟨Z2781,(R (R Z6742 u46 46) u71 71),Z2781,Z2781⟩⟩,⟨⟨Z665,Z3724,Z7398,Z665⟩,⟨Z1228,(R Z4827 u8 8),Z1228,Z1228⟩,⟨Z2054,Z5968,Z2054,Z2054⟩,⟨(R u57 Z2924 57),Z6834,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z793,(R Z4046 u8 8),(R Z7514 u40 40),Z793⟩,⟨(R u91 Z1389 91),Z5002,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2356,(R Z6272 u46 46),Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R Z7086 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3302,Z7206,(R Z163 u8 8)⟩,⟨(R u91 Z973 91),Z4498,(R (R Z7670 u54 54) u108 108),(R u91 Z973 91)⟩,⟨Z1543,Z5176,Z1543,Z1543⟩,⟨(R u98 Z2584 98),(R (R Z6602 u40 40) u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z512,Z3491,(R Z7313 u108 108),Z512⟩,⟨Z1126,(R Z4763 u8 8),(R (R Z7815 u40 40) u54 54),Z1126⟩,⟨(R u98 Z1752 98),Z5481,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2815,Z6762,Z2815,Z2815⟩⟩,⟨⟨(R Z694 u46 46),Z3786,Z7423,(R Z694 u46 46)⟩,⟨Z1244,(R Z4861 u8 8),Z1244,Z1244⟩,⟨Z2117,(R Z6106 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R Z6862 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z814,Z4126,(R Z7547 u108 108),Z814⟩,⟨(R u91 Z1423 91),Z5066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6330,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3199,(R Z7107 u71 71),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z193,Z3319,(R Z7232 u46 46),Z193⟩,⟨Z1016,Z4574,Z7700,Z1016⟩,⟨(R u27 Z1566 27),Z5215,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2678 116),(R Z6633 u108 108),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z574,Z3564,(R Z7340 u54 54),Z574⟩,⟨Z1160,(R Z4784 u8 8),(R Z7852 u54 54),Z1160⟩,⟨(R Z1814 u97 97),Z5710,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2858,Z6791,Z2858,Z2858⟩⟩,⟨⟨Z724,Z3863,(R Z7453 u40 40),Z724⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),(R Z6152 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7040 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z830,Z4190,Z7576,Z830⟩,⟨Z1472,Z5090,Z1472,Z1472⟩,⟨Z2434,Z6402,Z2434,Z2434⟩,⟨Z3234,(R Z7127 u71 71),Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3246,(R (R Z7142 u54 54) u71 71),(R u1 Z9 1)⟩,⟨(R u65 Z862 65),Z4210,Z7583,(R u65 Z862 65)⟩,⟨Z1481,Z5097,Z1481,Z1481⟩,⟨Z2454,(R Z6428 u46 46),Z2454,Z2454⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3331,(R Z7241 u108 108),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u116 Z1025 116),Z4610,(R (R Z7706 u40 40) u46 46),(R u116 Z1025 116)⟩,⟨(R u91 Z1584 91),Z5282,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2683 116),(R (R Z6644 u54 54) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z585,Z3577,(R Z7346 u108 108),Z585⟩,⟨Z1176,(R Z4792 u8 8),Z1176,Z1176⟩,⟨(R u98 Z1845 98),Z5729,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R Z2882 u40 40) u52 52) u54 54),(R Z6799 u108 108),(R (R (R Z2882 u40 40) u52 52) u54 54),(R (R (R Z2882 u40 40) u52 52) u54 54)⟩⟩,⟨⟨Z732,Z3875,(R Z7463 u40 40),Z732⟩,⟨Z1344,Z4908,Z1344,Z1344⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R u121 Z2981 121),(R (R Z7046 u71 71) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3269,(R (R Z7161 u46 46) u71 71),(R u6 (R u1 Z36 1) 6)⟩,⟨Z908,Z4302,(R Z7617 u108 108),Z908⟩,⟨Z1507,Z5119,Z1507,Z1507⟩,⟨(R Z2484 u108 108),Z6474,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),Z3384,(R Z7271 u40 40),(R u1 Z424 1)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4718,Z7726,(R (R Z1065 u5 5) u53 53)⟩,⟨Z1625,Z5352,Z1625,Z1625⟩,⟨(R u116 Z2699 116),(R Z6708 u54 54),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z615 u108 108),Z3620,(R (R Z7380 u54 54) u108 108),(R Z615 u108 108)⟩,⟨Z1208,(R Z4814 u8 8),Z1208,Z1208⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5832,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2901,(R Z6821 u40 40),Z2901,Z2901⟩⟩,⟨⟨(R Z775 u71 71),(R Z4002 u8 8),(R Z7495 u46 46),(R Z775 u71 71)⟩,⟨(R u27 Z1377 27),Z4935,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨(R Z3077 u52 52),(R Z7066 u71 71),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3291,Z7186,(R u1 Z100 1)⟩,⟨Z935,Z4378,(R Z7654 u46 46),Z935⟩,⟨Z1531,Z5155,Z1531,Z1531⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6516,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨Z489,Z3441,Z7298,Z489⟩,⟨(R u6 Z1098 6),(R Z4751 u8 8),(R (R (R Z7797 u40 40) u46 46) u108 108),(R u6 Z1098 6)⟩,⟨Z1648,Z5443,Z1648,Z1648⟩,⟨Z2790,Z6748,Z2790,Z2790⟩⟩,⟨⟨Z671,Z3757,(R Z7404 u108 108),Z671⟩,⟨Z1233,(R Z4845 u8 8),Z1233,Z1233⟩,⟨(R Z2059 u102 102),Z5994,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u121 Z2931 121),(R Z6849 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4066,(R Z7531 u40 40),(R Z803 u8 8)⟩,⟨Z1394,Z5017,Z1394,Z1394⟩,⟨Z2374,Z6298,Z2374,Z2374⟩,⟨Z3155,(R (R Z7092 u54 54) u71 71),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z181,Z3307,(R Z7212 u54 54),Z181⟩,⟨Z985,Z4522,(R Z7676 u46 46),Z985⟩,⟨Z1549,Z5181,Z1549,Z1549⟩,⟨(R Z2616 u52 52),(R (R Z6607 u40 40) u46 46),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3512,(R Z7324 u40 40),(R u91 Z541 91)⟩,⟨Z1136,(R Z4768 u8 8),(R (R Z7822 u46 46) u108 108),Z1136⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5493,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2837,(R Z6772 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z704,Z3828,Z7429,Z704⟩,⟨Z1250,(R Z4882 u8 8),Z1250,Z1250⟩,⟨(R u98 Z2160 98),(R Z6126 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2948 57),(R Z6868 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z819,Z4146,(R (R Z7554 u46 46) u54 54),Z819⟩,⟨(R u91 Z1428 91),Z5072,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,Z6358,Z2411,Z2411⟩,⟨Z3204,(R Z7113 u71 71),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3253,(R (R (R Z7146 u40 40) u46 46) u71 71),(R u65 Z19 65)⟩,⟨Z878,Z4226,(R Z7598 u108 108),Z878⟩,⟨Z1488,Z5101,Z1488,Z1488⟩,⟨(R (R Z2461 u40 40) u46 46),Z6450,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩⟩,⟨⟨Z397,Z3351,Z7246,Z397⟩,⟨Z1029,Z4638,(R Z7711 u40 40),Z1029⟩,⟨(R u91 Z1591 91),Z5292,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2687 116),(R Z6651 u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z590,Z3591,(R Z7362 u40 40),Z590⟩,⟨Z1189,(R Z4799 u8 8),Z1189,Z1189⟩,⟨Z1851,Z5747,Z1851,Z1851⟩,⟨Z2888,Z6804,Z2888,Z2888⟩⟩,⟨⟨Z738,Z3881,(R Z7469 u108 108),Z738⟩,⟨Z1351,Z4915,Z1351,Z1351⟩,⟨Z2229,(R Z6203 u40 40),Z2229,Z2229⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7051 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3273,(R Z7166 u71 71),(R u6 (R u1 Z41 1) 6)⟩,⟨Z918,Z4326,(R Z7624 u54 54),Z918⟩,⟨Z1513,Z5132,Z1513,Z1513⟩,⟨(R u121 Z2516 121),Z6486,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3390,(R Z7276 u108 108),(R u65 Z443 65)⟩,⟨Z1072,(R Z4733 u8 8),(R (R Z7770 u40 40) u46 46),Z1072⟩,⟨Z1629,Z5374,Z1629,Z1629⟩,⟨(R u101 Z2736 101),(R Z6733 u71 71),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z621,Z3651,(R (R Z7385 u46 46) u54 54),Z621⟩,⟨Z1216,(R Z4820 u8 8),Z1216,Z1216⟩,⟨(R u101 Z1995 101),Z5870,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2905,(R Z6826 u54 54),Z2905,Z2905⟩⟩,⟨⟨Z780,(R Z4018 u8 8),(R Z7504 u40 40),Z780⟩,⟨(R u91 Z1381 91),Z4955,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),(R Z6262 u40 40),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R Z7073 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3295,(R Z7194 u40 40),(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z4406,(R (R Z7661 u40 40) u46 46),(R u27 Z945 27)⟩,⟨Z1536,Z5165,Z1536,Z1536⟩,⟨(R u98 Z2577 98),Z6532,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z500,Z3447,Z7302,Z500⟩,⟨Z1106,(R Z4755 u8 8),(R (R Z7802 u40 40) u108 108),Z1106⟩,⟨Z1652,Z5454,Z1652,Z1652⟩,⟨(R Z2802 u102 102),Z6753,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u6 Z676 6),Z3763,Z7409,(R u6 Z676 6)⟩,⟨Z1237,(R Z4849 u8 8),Z1237,Z1237⟩,⟨(R u57 Z2067 57),(R Z6002 u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),Z6854,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z807,Z4090,(R (R Z7539 u40 40) u108 108),Z807⟩,⟨(R u27 Z1400 27),Z5032,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u102 102),Z6314,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R (R Z3184 u46 46) u54 54),(R Z7096 u71 71),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨Z186,Z3311,(R Z7221 u46 46),Z186⟩,⟨Z1000,Z4538,Z7681,Z1000⟩,⟨Z1553,Z5189,Z1553,Z1553⟩,⟨(R u116 Z2626 116),(R (R Z6620 u40 40) u54 54),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3521,Z7330,(R u91 Z550 91)⟩,⟨(R Z1145 u70 70),(R Z4775 u8 8),(R (R Z7831 u54 54) u108 108),(R Z1145 u70 70)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5535,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2850,Z6780,Z2850,Z2850⟩⟩,⟨⟨Z713,Z3835,(R Z7436 u40 40),Z713⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4886 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2166 u108 108),(R (R Z6140 u40 40) u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2952 57),(R Z6875 u54 54),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z823,Z4162,Z7559,Z823⟩,⟨Z1449,Z5082,Z1449,Z1449⟩,⟨Z2421,(R Z6375 u108 108),Z2421,Z2421⟩,⟨Z3208,(R Z7119 u71 71),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3260,(R (R Z7151 u40 40) u71 71),(R u65 Z24 65)⟩,⟨Z890,Z4250,(R (R Z7606 u40 40) u46 46),Z890⟩,⟨Z1495,Z5107,Z1495,Z1495⟩,⟨Z2469,(R Z6462 u40 40),Z2469,Z2469⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z3357,(R Z7262 u54 54),(R (R Z401 u70 70) u71 71)⟩,⟨(R u116 Z1033 116),Z4662,(R Z7716 u108 108),(R u116 Z1033 116)⟩,⟨(R u91 Z1598 91),Z5317,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2691 116),(R (R Z6664 u46 46) u54 54),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z596,Z3602,(R (R Z7370 u40 40) u108 108),Z596⟩,⟨(R Z1198 u71 71),(R Z4804 u8 8),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5751,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2892 116),(R Z6810 u40 40),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z751,Z3886,(R (R Z7476 u46 46) u54 54),Z751⟩,⟨Z1355,Z4925,Z1355,Z1355⟩,⟨Z2233,(R Z6210 u46 46),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7056 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3277,Z7173,(R u98 (R u65 Z65 65) 98)⟩,⟨Z926,Z4342,(R Z7635 u40 40),Z926⟩,⟨Z1520,Z5137,Z1520,Z1520⟩,⟨(R u121 Z2529 121),Z6492,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z462,Z3417,(R Z7281 u46 46),Z462⟩,⟨Z1089,(R Z4738 u8 8),(R Z7777 u108 108),Z1089⟩,⟨Z1635,Z5424,Z1635,Z1635⟩,⟨(R u101 Z2745 101),(R Z6739 u71 71),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3718,Z7390,(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1224 u8 8),(R Z4824 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2044,(R Z5960 u71 71),Z2044,Z2044⟩,⟨(R u57 Z2916 57),(R Z6831 u40 40),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z787,(R Z4034 u8 8),(R Z7509 u54 54),Z787⟩,⟨(R u91 Z1385 91),Z4964,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),(R Z6267 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),(R Z7077 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z141,Z3299,(R Z7199 u54 54),Z141⟩,⟨(R u91 Z967 91),Z4442,(R Z7666 u40 40),(R u91 Z967 91)⟩,⟨Z1540,Z5172,Z1540,Z1540⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z6592 u54 54),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨Z507,Z3470,Z7309,Z507⟩,⟨Z1122,(R Z4760 u8 8),(R (R Z7807 u40 40) u46 46),Z1122⟩,⟨Z1656,Z5460,Z1656,Z1656⟩,⟨Z2806,(R Z6758 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z683,Z3778,(R Z7416 u108 108),Z683⟩,⟨Z1241,(R Z4857 u8 8),Z1241,Z1241⟩,⟨(R u121 Z2102 121),(R Z6018 u54 54),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R Z6858 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z811,Z4114,(R Z7544 u40 40),Z811⟩,⟨(R u27 Z1404 27),Z5059,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,(R Z6323 u108 108),Z2389,Z2389⟩,⟨Z3193,(R (R Z7104 u54 54) u71 71),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z190,Z3315,Z7229,Z190⟩,⟨(R Z1013 u52 52),Z4562,(R Z7697 u40 40),(R Z1013 u52 52)⟩,⟨(R u27 Z1560 27),Z5199,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2674 116),(R Z6628 u40 40),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3545,(R Z7336 u108 108),(R u91 Z558 91)⟩,⟨Z1151,(R Z4781 u8 8),(R (R Z7840 u46 46) u54 54),Z1151⟩,⟨Z1799,Z5625,Z1799,Z1799⟩,⟨Z2855,(R Z6786 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z721 u70 70),Z3860,(R Z7441 u54 54),(R Z721 u70 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4898 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2195,(R (R Z6146 u46 46) u71 71),Z2195,Z2195⟩,⟨(R u121 Z2973 121),(R Z7037 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z827,Z4178,(R Z7572 u46 46),Z827⟩,⟨Z1467,Z5087,Z1467,Z1467⟩,⟨Z2431,Z6382,Z2431,Z2431⟩,⟨Z3219,(R Z7123 u71 71),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3265,(R (R Z7156 u71 71) u108 108),(R u65 Z29 65)⟩,⟨Z898,Z4270,(R (R Z7612 u46 46) u108 108),Z898⟩,⟨Z1500,Z5112,Z1500,Z1500⟩,⟨Z2476,(R Z6469 u46 46),Z2476,Z2476⟩⟩,⟨⟨Z406,Z3375,(R (R Z7266 u40 40) u46 46),Z406⟩,⟨Z1042,Z4694,(R Z7721 u46 46),Z1042⟩,⟨Z1617,Z5333,Z1617,Z1617⟩,⟨(R u116 Z2695 116),Z6688,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z608,Z3615,(R Z7375 u40 40),Z608⟩,⟨Z1202,(R Z4810 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1897 101),Z5764,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u116 Z2897 116),(R Z6815 u54 54),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z763,(R Z3986 u8 8),(R Z7486 u54 54),Z763⟩,⟨(R u27 Z1363 27),Z4930,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2237,Z6234,Z2237,Z2237⟩,⟨(R Z3073 u52 52),(R (R Z7061 u71 71) u108 108),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩⟩,⟨⟨⟨Z88,Z3281,(R Z7181 u108 108),Z88⟩,⟨Z931,Z4362,(R Z7640 u54 54),Z931⟩,⟨Z1527,Z5144,Z1527,Z1527⟩,⟨(R (R Z2563 u52 52) u54 54),(R Z6507 u108 108),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z482,Z3434,Z7292,Z482⟩,⟨Z1094,(R Z4745 u8 8),(R (R Z7784 u46 46) u54 54),Z1094⟩,⟨Z1642,Z5432,Z1642,Z1642⟩,⟨Z2783,(R Z6743 u71 71),Z2783,Z2783⟩⟩,⟨⟨Z666,Z3750,Z7399,Z666⟩,⟨Z1229,(R Z4836 u8 8),Z1229,Z1229⟩,⟨Z2055,Z5970,Z2055,Z2055⟩,⟨(R u57 Z2926 57),(R Z6836 u54 54),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z796,Z4050,(R Z7515 u108 108),Z796⟩,⟨(R u91 Z1390 91),Z5005,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2358,Z6274,Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R (R Z7087 u40 40) u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3303,(R Z7207 u40 40),(R Z164 u8 8)⟩,⟨(R u91 Z977 91),Z4502,(R Z7671 u108 108),(R u91 Z977 91)⟩,⟨Z1544,Z5177,Z1544,Z1544⟩,⟨Z2585,(R (R Z6603 u40 40) u108 108),Z2585,Z2585⟩⟩,⟨⟨(R u27 Z518 27),Z3495,(R Z7314 u46 46),(R u27 Z518 27)⟩,⟨Z1128,(R Z4764 u8 8),(R (R Z7816 u40 40) u54 54),Z1128⟩,⟨(R u98 Z1753 98),Z5487,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2824,Z6763,Z2824,Z2824⟩⟩,⟨⟨Z698,Z3789,Z7425,Z698⟩,⟨Z1245,(R Z4869 u8 8),Z1245,Z1245⟩,⟨(R Z2140 u46 46),(R Z6110 u71 71),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z6863 u46 46) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z815,Z4130,(R (R Z7549 u54 54) u108 108),Z815⟩,⟨(R u91 Z1424 91),Z5067,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6338 u54 54),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3200,(R Z7109 u71 71),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3320,Z7233,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1018,Z4578,(R Z7702 u54 54),Z1018⟩,⟨(R u27 Z1570 27),Z5221,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2679 116),(R Z6634 u108 108),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z576,Z3568,Z7341,Z576⟩,⟨Z1162,(R Z4785 u8 8),Z1162,Z1162⟩,⟨(R Z1815 u97 97),Z5713,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2859,Z6793,Z2859,Z2859⟩⟩,⟨⟨Z726,Z3866,(R Z7458 u54 54),Z726⟩,⟨Z1307,(R Z4902 u8 8),Z1307,Z1307⟩,⟨(R Z2219 u108 108),(R (R Z6158 u54 54) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7041 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4194,Z7577,(R u1 Z836 1)⟩,⟨Z1473,Z5091,Z1473,Z1473⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,⟨Z3236,(R (R Z7137 u40 40) u71 71),Z3236,Z3236⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38385 ok38385)
