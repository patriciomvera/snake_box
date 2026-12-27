import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s26967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1143993478645252112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026781) (lf 9371783753541599313964) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709622460577) (lf 6125057700878335901710) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110512261177481) (lf 3539291) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 6715389545532692463640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1441187619047702576) (lf 9372062982216054931510) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004680) (lf 855780696961564720) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44531361898505) (lf 878304192119652376) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015240155279) (lf 1116987273641295900) (lf 105015240155279) (lf 105015240155279)) (node (lf 13960298692) (lf 122607358967856) (lf 13960298692) (lf 13960298692)) (node (lf 16577880243) (lf 8560136018197622521894) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929289) (lf 1116999922186387510) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548453) (lf 9150449838557864919070) (lf 1548453) (lf 1548453)) (node (lf 974871) (lf 7231970428395444469768) (lf 974871) (lf 974871)) (lf 1148553160883421374))) (node (node (node (lf 1597575) (lf 3227955) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 7822194185559232315408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356211759) (lf 9150539918246993887276) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876163) (lf 747685509006147604) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 9150404799263056248856) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115941660810297348) (lf 9150593969139103825978) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 1044938478381236284) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817679) (lf 113260637044764) (lf 114909770817679) (lf 114909770817679)) (node (lf 8781505959783715651726) (lf 1116994970222805020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 1004406082137194534) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007253) (lf 855777394937020458) (lf 2007253) (lf 2007253))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 12550627475) (lf 12550627475)) (node (lf 12819292339) (lf 7379472340983537303592) (lf 12819292339) (lf 12819292339)) (node (lf 8120901717) (lf 6051198665889813790732) (lf 8120901717) (lf 8120901717)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929608) (lf 7822284257551779889168) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 96114251527134608856891438) (lf 8265006131814288850990) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7315693637) (lf 792723705108496420) (lf 7315693637) (lf 7315693637))) (node (node (lf 774698310208405636) (lf 3342709) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580123788) (lf 9371846792941266337816) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933703852101) (lf 9372062987713613070400) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324303) (lf 134151156957292) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422773267) (lf 1116999920575774750) (lf 3422773267) (lf 3422773267)) (node (lf 11215908654132681342992) (lf 1117015860944044060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448465) (lf 6936615357632695353352) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 855787290541670460) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 1008919579315667022) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581225) (lf 9150422822457658785832) (lf 1581225) (lf 1581225)) (node (lf 14564270233) (lf 7010501415318493364236) (lf 14564270233) (lf 14564270233)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 15637749897) (lf 864774695634042904) (lf 15637749897) (lf 15637749897)) (node (lf 140200551866527) (lf 9150422830154240180278) (lf 140200551866527) (lf 140200551866527)) (node (lf 7986864231) (lf 936839992696242214) (lf 7986864231) (lf 7986864231))) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770743823) (lf 1144001175226662940) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668971721) (lf 9372063005305799114848) (lf 128107668971721) (lf 128107668971721)) (node (lf 9372022478413690945710) (lf 7674692301558441803812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080563207) (lf 1008900885470511148) (lf 2080563207) (lf 2080563207)) (node (lf 7084346957107568115856) (lf 6862972508620426952734) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1990867) (lf 1071944681372106760) (lf 1990867) (lf 1990867)) (lf 17114816755)) (node (node (lf 864779649745617040) (lf 1144050657881211000) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 94905178124558541550600218) (lf 7379481350381815316524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 846753703007846412) (lf 1663131) (lf 1663131)) (lf 3359007)))) (node (node (node (node (lf 90119) (lf 3244331) (lf 90119) (lf 90119)) (node (lf 11611185285) (lf 7822131135164449013776) (lf 11611185285) (lf 11611185285)) (node (lf 12953559227) (lf 8265006130714777223212) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976446263456) (lf 8781397854696597929998) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350187) (lf 7600833261072361553944) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691323553) (lf 8265006138411358617658) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016103) (lf 1071953479075741744) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035244958226898321416) (lf 1008895936929988632) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 96218744414351) (lf 864786790262095900) (lf 96218744414351) (lf 96218744414351)) (node (lf 13960249484) (lf 116011228725310) (lf 13960249484) (lf 13960249484)) (node (lf 1675405039932162148) (lf 8560145025396877279270) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10805780617) (lf 900827140340645946) (lf 10805780617) (lf 10805780617)) (node (lf 2007205) (lf 9150512888952648220702) (lf 2007205) (lf 2007205)) (node (lf 1777863) (lf 8781496930589865377800) (lf 1777863) (lf 1777863)) (lf 8523620417))) (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 7084333429808762830864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956079) (lf 9372062976718496792620) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892515) (lf 846764700808478740) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3260781) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723173) (lf 8264979098121896673304) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490495621) (lf 8265042170506912530496) (lf 13490495621) (lf 13490495621)) (node (lf 16846282987) (lf 882809991307231294) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773261) (lf 123158389325852) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941189365801) (lf 954868679756480540) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297806) (lf 1004406082808283184) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800679) (lf 7674692308155511570480) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164980977407000588) (lf 1116998268757737507) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292311) (lf 9150359772062875484200) (lf 12819292311) (lf 12819292311)) (node (lf 6510288921) (lf 765699906978791436) (lf 6510288921) (lf 6510288921)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 7822320286348798918672) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691405487) (lf 9371846805035894243374) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778560549) (lf 882795697656070180) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3424633) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349415) (lf 9371873814539030609944) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 9371900862525073948744) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538449985582) (lf 7010510435711887654948) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46731190509573) (lf 878296496611885096) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318524493969) (lf 8264898036627138740254) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027448465) (lf 720657313366704136) (lf 14027448465) (lf 14027448465)) (node (lf 16712130793) (lf 936852083834486844) (lf 16712130793) (lf 16712130793))) (node (node (lf 8191210140627843072142) (lf 1144027568137027662) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2039977) (lf 9371810772940340330536) (lf 2039977) (lf 2039977)) (node (lf 1007709) (lf 6936723446222775697420) (lf 1007709) (lf 1007709)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 32438747488267) (lf 6346391613663047041048) (lf 32438747488267) (lf 32438747488267)) (node (lf 140200551768223) (lf 8265006136212335362102) (lf 140200551768223) (lf 140200551768223)) (node (lf 16040927463) (lf 792727003643379754) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 878294295977984016) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585063) (lf 864783491727163420) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 950373879711924232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638077617) (lf 8560145024297365651492) (lf 15638077617) (lf 15638077617))) (node (node (lf 10268893319) (lf 1144021519279570988) (lf 10268893319) (lf 10268893319)) (node (lf 11289920813158002606098) (lf 9371729702649489375262) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632900) (lf 7674584199774221926408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16779215036)) (node (node (lf 1008911880453030032) (lf 7822104113566684741648) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911276715) (lf 9150368781461153497132) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 720657313769357326) (lf 6510321693) (lf 6510321693)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 6346436645261274316816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581245) (lf 7822320301741961707564) (lf 1581245) (lf 1581245)) (node (lf 876647) (lf 6936768483318561112078) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 9371720692151699734552) (lf 24741897609229) (lf 24741897609229)) (node (lf 869299194305052832) (lf 9150485882748046737466) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638241481) (lf 882803394237464626) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605734408) (lf 1144003925751349272) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 131403384971407) (lf 1144009971319816220) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523106831) (lf 130856850292846) (lf 44535523106831) (lf 44535523106831)) (node (lf 1675405039932047444) (lf 792727000153718826) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 7969714099905612644488) (lf 1008908582051905594) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16443220117) (lf 9371900839435329765406) (lf 16443220117) (lf 16443220117)) (node (lf 1728663) (lf 7674728314962298044424) (lf 1728663) (lf 1728663)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 8264961079325340647440) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705591) (lf 8264961095818015064110) (lf 69823216705591) (lf 69823216705591)) (node (lf 1597603) (lf 87970863218708) (lf 1597603) (lf 1597603))) (node (node (lf 9887652997286160605188) (lf 3211631) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 97318390292621) (lf 7600923333064909127704) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 8265069192104676802624) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 1071964474192019524) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 864780749256523806) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941189333009) (lf 1008916274136809500) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412361) (lf 103361341546556) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 9002857881465015205936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 1144019869408149568) (lf 1302559) (lf 1302559)) (node (lf 105015642841255) (lf 7379481348182792060968) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 882793497290637324) (lf 15101272277) (lf 15101272277)) (lf 3326221))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 9150539902853831098384) (lf 11879653541) (lf 11879653541)) (node (lf 140200686117047) (lf 9150539919346505515054) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443547845) (lf 1071946882005975076) (lf 16443547845) (lf 16443547845))) (node (node (lf 81604190059559036492267526) (lf 3539321) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 9150593950447406153752) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 8265096221399022469198) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 7010528450110397169700) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876947) (lf 837764099630121004) (lf 10268876947) (lf 10268876947)) (node (lf 11879702673) (lf 6715389548831227346974) (lf 11879702673) (lf 11879702673)) (node (lf 1712273) (lf 747685508200841224) (lf 1712273) (lf 1712273)) (lf 1121531563521933528)) (node (node (lf 123705863954585) (lf 1117009268907638868) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 9150539916047970631720) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 7010528436916257636364) (lf 614427) (lf 614427)) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 9150296712871999160344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9371810785588751483038) (lf 7822347328837284118582) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16577847527) (lf 882798996190953514) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842263877932630150) (lf 954870333050617872) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 783720896249823260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181295691) (lf 122606285127700) (lf 7181295691) (lf 7181295691)) (node (lf 15973613744) (lf 6936741474914936373286) (lf 15973613744) (lf 15973613744))) (node (node (lf 12282224791) (lf 1008913530592428078) (lf 12282224791) (lf 12282224791)) (node (lf 16308953267) (lf 9371765731446508404766) (lf 16308953267) (lf 16308953267)) (node (lf 972894631594852500) (lf 6936741458422261956616) (lf 972894631594852500) (lf 972894631594852500)) (lf 2089087)) (node (node (lf 417827) (lf 756683904920027152) (lf 417827) (lf 417827)) (node (lf 7010609527555859234970) (lf 7822239236948668891180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1040479) (lf 792721504877281294) (lf 1040479) (lf 1040479)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 9150341744470226436112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356244535) (lf 7822347323339725979692) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 8560136005003482988558) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 9150368770466037219352) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630403) (lf 9371873833230728282170) (lf 1630403) (lf 1630403)) (node (lf 15638012073) (lf 1071954578587369522) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520417992841) (lf 107214866432028) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458745999) (lf 1116992771199516700) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 950362886474530852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712114389) (lf 7674692304856976687146) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959676955) (lf 1144016570873266234) (lf 3959676955) (lf 3959676955)) (node (lf 65425170161703) (lf 6420241649148895789096) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002143725928598) (lf 9002947931467330224136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3277119) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 7822257235954015617040) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638307647519) (lf 9150422825756193669166) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 6936768486617095995412) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 9371810764144247308312) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503843527) (lf 9150539929242110165056) (lf 15503843527) (lf 15503843527)) (node (lf 1639370194860933164) (lf 1071971071261786192) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7674638256168252850312) (lf 1008913529518686238) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35737416605713) (lf 1144027563506122780) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513254010252492816) (lf 6936606350433440595976) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114783975) (lf 846774593728774194) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399822) (lf 1008916280780783688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1499289) (lf 8264961092519480180776) (lf 1499289) (lf 1499289)) (node (lf 15101272265) (lf 6272631652368769122316) (lf 15101272265) (lf 15101272265)) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 9372062961325334003728) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015911309471) (lf 9372062977818008420398) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 801732003874881574) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 864777994168942620) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 9372062995410194464846) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718415) (lf 792723701618835492) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080579607) (lf 900814494413422636) (lf 2080579607) (lf 2080579607)) (node (lf 11879686289) (lf 8264916051025648255006) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 846764700003172360) (lf 15101206673) (lf 15101206673)) (lf 2089211)) (node (node (lf 106113677861009) (lf 1117015865977405536) (lf 106113677861009) (lf 106113677861009)) (node (lf 33539064487979) (lf 9372062974519473537064) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 801717706734059532) (lf 1728715) (lf 1728715)) (lf 3440925))) (node (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167038635) (lf 8264898033328603856920) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356260913) (lf 9150539923744552026166) (lf 35738356260913) (lf 35738356260913)) (node (lf 15503777959) (lf 1071950180540858410) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 1144021517400522768) (lf 1187857) (lf 1187857)) (node (lf 131403519221931) (lf 900814488306286620) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663115) (lf 122606553661476) (lf 1663115) (lf 1663115)) (node (lf 7852679219) (lf 6936777503711955402790) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 954863187500105782) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466533) (lf 9371783745845017919518) (lf 1466533) (lf 1466533)) (node (lf 729111) (lf 6936768480020026228744) (lf 729111) (lf 729111)) (lf 140204310388927)) (node (node (lf 1466531) (lf 864770297587531792) (lf 1466531) (lf 1466531)) (node (lf 9224218816401005428890) (lf 7084387488397454164012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089183) (lf 882793497424855054) (lf 2089183) (lf 2089183)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3457321) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 6346391609265000529936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 33539064438813) (lf 7379562415175108132908) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958062288) (lf 6272631653468280750094) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913991695749628042) (lf 6862963498122637312024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12953575613) (lf 7379562422871689527354) (lf 12953575613) (lf 12953575613)) (node (lf 13282196222757368004648) (lf 882802294725836848) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44533509398543) (lf 864780748853870616) (lf 44533509398543) (lf 44533509398543)) (node (lf 131404458762415) (lf 1144008871808172060) (lf 131404458762415) (lf 131404458762415)) (node (lf 114362766885004) (lf 116010423418930) (lf 114362766885004) (lf 114362766885004)) (node (lf 9224480056519836713138) (lf 846767996659007526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805780631) (lf 1144014371850010678) (lf 10805780631) (lf 10805780631)) (node (lf 1548437) (lf 9371810767442782191646) (lf 1548437) (lf 1548437)) (node (lf 103367511432038938879508502) (lf 7674692286165279014920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9408965512754617893054))) (node (node (node (lf 1204363) (lf 3277107) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 8264916043329066860560) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356211743) (lf 9371900847131911159852) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 765699907515662356) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 9371765728147973521432) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953940565910645915652) (lf 9371954898024021098554) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 103364831313980) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520417976457) (lf 113262784528412) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781505959783715618958) (lf 1144016568389681180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 1004406082405629994) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 7010564485504485965872) (lf 2023543) (lf 2023543))) (node (node (lf 837756402512576650) (lf 954868685058244672) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282388647) (lf 7600833269868454576168) (lf 12282388647) (lf 12282388647)) (node (lf 5973385241) (lf 7231790286609372577804) (lf 5973385241) (lf 5973385241)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 8265006115321614434320) (lf 97318121824421) (lf 97318121824421)) (node (lf 96114251527134608856825886) (lf 9150449847353957941294) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7315693605) (lf 801730904363253796) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 846771849111306380) (lf 7822347312344609701912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874309) (lf 9371873840927309676616) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438094895) (lf 1099009161700474990) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 1144003926154002462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132547092496) (lf 1144037459110920220) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448521) (lf 7010402333927667777544) (lf 14027448521) (lf 14027448521)) (node (lf 8121131113) (lf 8781505966376422457404) (lf 8121131113) (lf 8121131113))) (node (node (lf 8191075032088930599054) (lf 1117005968225271886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581209) (lf 9371783751342576058408) (lf 1581209) (lf 1581209)) (node (lf 16711884953) (lf 7231862344203410636812) (lf 16711884953) (lf 16711884953)) (lf 3522833))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 1008889885857382424) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015642808479) (lf 9371783759039157452854) (lf 105015642808479) (lf 105015642808479)) (node (lf 7449927751) (lf 91270203408422) (lf 7449927751) (lf 7449927751))) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585067) (lf 774711497837576220) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013001) (lf 846751502306869256) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927441) (lf 8560136017098110894116) (lf 16040927441) (lf 16040927441))) (node (node (lf 3691241495) (lf 1008913530458210348) (lf 3691241495) (lf 3691241495)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1098966279136378888) (lf 1728659) (lf 1728659)) (lf 17114816747)) (node (node (lf 1008894837821472912) (lf 5829855753602429288464) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105016045559979) (lf 7600842279266732589100) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056347) (lf 8781496932788888633356) (lf 2056347) (lf 2056347)) (lf 3408159)))) (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 8264852992934283558928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548475) (lf 9150449846254446313516) (lf 1548475) (lf 1548475)) (node (lf 843877) (lf 6936741461720796839950) (lf 843877) (lf 843877))) (node (node (lf 7379454317793767399558) (lf 3473761) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 12953559217) (lf 9150449853951027707962) (lf 12953559217) (lf 12953559217)) (node (lf 15638257865) (lf 1098975076840013872) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 1008913529116033048) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971431) (lf 954858784151683100) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 122608298491966) (lf 1695823) (lf 1695823)) (node (lf 1675405039932162132) (lf 8781532975879558823974) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 119307817394313) (lf 927848738104918074) (lf 119307817394313) (lf 119307817394313)) (node (lf 2007189) (lf 9371873817837565493278) (lf 2007189) (lf 2007189)) (node (lf 2023641) (lf 7674701293364533772296) (lf 2023641) (lf 2023641)) (lf 8120967233))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 7822203192758487072784) (lf 1384489) (lf 1384489)) (node (lf 69823350956063) (lf 6863008546213539004462) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 855771900063236116) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 9150422813661565763608) (lf 59926403915789) (lf 59926403915789)) (node (lf 15369674949) (lf 9150485886046581620800) (lf 15369674949) (lf 15369674949)) (node (lf 16040943819) (lf 104464342941758) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817677) (lf 136350381572124) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416622125) (lf 1008911876090232860) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125265038) (lf 122607358541872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800631) (lf 8560136023695180660784) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038606868) (lf 1116998271643877440) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16577454263) (lf 9371720700947792756776) (lf 16577454263) (lf 16577454263)) (node (lf 8120901705) (lf 792721504743063564) (lf 8120901705) (lf 8120901705)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 9371846788543219826704) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691405471) (lf 7822347324439237607470) (lf 106115691405471) (lf 106115691405471)) (node (lf 16443580645) (lf 936838893184614436) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189349391) (lf 8265096191712208519192) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874249) (lf 9150593976835685220424) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538181550126) (lf 6494019616045590200356) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182728842672787832836) (lf 878307491728326696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702697) (lf 9150341752166807830558) (lf 11879702697) (lf 11879702697)) (node (lf 1712329) (lf 7674512142180183867400) (lf 1712329) (lf 1712329)) (node (lf 16712114409) (lf 1044938474891575356) (lf 16712114409) (lf 16712114409))) (node (node (lf 8191210140077751713934) (lf 1008922875703066708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2039961) (lf 7600959370658021179432) (lf 2039961) (lf 2039961)) (node (lf 761883) (lf 6494019602851450667020) (lf 761883) (lf 761883)) (lf 3408153))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 90067113590792198824411146) (lf 7084261376612771282968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7084410014100092207262) (lf 9150449851752004452406) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16577798375) (lf 801734202898137130) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198828687) (lf 878304191582781456) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049777679) (lf 1008898681950502940) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 1004417075240370184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15973810384) (lf 855774096402137124) (lf 15973810384) (lf 15973810384))) (node (node (lf 12282175639) (lf 878301994572759086) (lf 12282175639) (lf 12282175639)) (node (lf 11289920815357025861650) (lf 6863008537417445982238) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762089264516544363790356) (lf 6936723444023752441864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2048188)) (node (node (lf 303139) (lf 8264825971336519286800) (lf 303139) (lf 303139)) (node (lf 105015911276699) (lf 9371729710346070769708) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 6124985643284297842702) (lf 6241820701) (lf 6241820701)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 6420223621556246741008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 7010609502809062080526) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 7084333434206809341976) (lf 59926403964965) (lf 59926403964965)) (node (lf 565315) (lf 9371846811632964010042) (lf 565315) (lf 565315)) (node (lf 15638241449) (lf 936846589766008882) (lf 15638241449) (lf 15638241449))) (node (node (lf 79724190736521) (lf 1144021517937393688) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015105872015) (lf 837769590141796380) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 134154579869812) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712114419) (lf 801734199408476202) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 1098981675118133396) (lf 9150593953745941037086) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 2023623) (lf 8560226073697495678984) (lf 2023623) (lf 2023623)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3244349) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 9371765723749927010320) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576082975) (lf 7084387489496965791790) (lf 34638576082975) (lf 34638576082975)) (node (lf 8929278100447367282850) (lf 1071944682177413140) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3244399) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059277) (lf 7822284261949826400280) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302198343) (lf 9150512907644345892928) (lf 5302198343) (lf 5302198343)) (node (lf 1126030764498567338) (lf 1098986071956291652) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 6493974569610265067656) (lf 878307491057238046) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416622097) (lf 1117002666804314140) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523123217) (lf 122608163848252) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130743) (lf 7674701315354766327856) (lf 16712130743) (lf 16712130743))) (node (node (lf 34636696838159) (lf 1144021520621748288) (lf 34636696838159) (lf 34636696838159)) (node (lf 9076653868811560468630) (lf 7822203205952626606120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 87970326347788) (lf 14564368585) (lf 14564368585)) (lf 3162383))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 9371900831738748370960) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691307167) (lf 9371900848231422787630) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443547813) (lf 1098968479770247204) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370651179753903570950) (lf 3187075) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 61026184060967) (lf 9371954879332323426328) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 9150539936938691559502) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 765702103854563364) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295441557) (lf 878304193461829676) (lf 14295441557) (lf 14295441557)) (node (lf 97318390276241) (lf 7084324430306089467934) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206729) (lf 765699906710355976) (lf 15101206729) (lf 15101206729)) (lf 2056315)) (node (node (lf 106113677910161) (lf 1144030864524427348) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638710399027) (lf 9371900844932887904296) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007643) (lf 765688909715030028) (lf 1007643) (lf 1007643)) (lf 3522841))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 9371657641756916432920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9371810785588483047582) (lf 9150512902146787754038) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911047) (lf 936842191719497770) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581174410) (lf 1008895936393117712) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524510375) (lf 819749693805658140) (lf 97318524510375) (lf 97318524510375)) (node (lf 12175328513094792527882) (lf 90170691575844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130857454665904) (lf 7010528451209908797478) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1253401) (lf 1116999921649516590) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 7084387480700872769566) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109332) (lf 7010528434717234380808) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8523735103)) (node (node (lf 1351843) (lf 774698303697944592) (lf 1351843) (lf 1351843)) (node (lf 9224227824150620029098) (lf 8264961094718503436332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778271) (lf 801728704132038670) (lf 778271) (lf 778271)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 9371702673355143708688) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356244527) (lf 8265069181109560524844) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892581) (lf 846754802519474190) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350181) (lf 9371729699350954491928) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 8265096210403906191418) (lf 1663171) (lf 1663171)) (node (lf 9150634525732254580904) (lf 855787294031331388) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316511015049) (lf 105564055535644) (lf 97316511015049) (lf 97316511015049)) (node (lf 7010555477762724118670) (lf 1144014369366392860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 1004406082002976804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2040053) (lf 8560136020396645777450) (lf 2040053) (lf 2040053))) (node (node (lf 10671579283) (lf 1144021520219095098) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503578646) (lf 6715389554328785485864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 720654015100207116) (lf 1777753) (lf 1777753)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 9150422809263519252496) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672815) (lf 9371783754641110941742) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258181) (lf 7010555462912068419604) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940485) (lf 3178869) (lf 9731940485) (lf 9731940485)) (node (lf 6936768500368374268044) (lf 7822320290746845429784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486430125394151096454) (lf 9371900858127027437632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639370194860933164) (lf 1098992669026058320) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7674638256168252833928) (lf 1116979577059827742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416572945) (lf 1008922871206674460) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448521) (lf 7674476113383164837896) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 855781792983531570) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777367054) (lf 1117002671837872200) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2039991) (lf 9371765736944066543656) (lf 2039991) (lf 2039991)) (node (lf 16711950553) (lf 6493992581253686394892) (lf 16711950553) (lf 16711950553)) (lf 3375377))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 11879653513) (lf 756688302966538264) (lf 11879653513) (lf 11879653513)) (node (lf 140200551866551) (lf 7084387493895012302902) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449944167) (lf 846768000148668454) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770743847) (lf 900806791724777500) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906181) (lf 9150593983432754987092) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718383) (lf 801730900873592868) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691192343) (lf 900827139401121836) (lf 3691192343) (lf 3691192343)) (node (lf 12953460905) (lf 9150359766565317345310) (lf 12953460905) (lf 12953460905)) (node (lf 696403) (lf 855771899257929736) (lf 696403) (lf 696403)) (lf 2056435)) (node (node (lf 123705863905425) (lf 1144037461594194016) (lf 123705863905425) (lf 123705863905425)) (node (lf 34638576115755) (lf 6715398563727063498796) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 7010609501709550452748) (lf 2056403) (lf 2056403)) (lf 3473693))) (node (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 6862972516324592599178) (lf 9150341748868272947224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362592317) (lf 9371900852629469298742) (lf 4362592317) (lf 4362592317)) (node (lf 1908841) (lf 1098971778305130538) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 89620398440472) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015240155303) (lf 927836086473162780) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772278987) (lf 116009886548010) (lf 15772278987) (lf 15772278987)) (node (lf 16577896691) (lf 7010609516003201613862) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275853262868) (lf 954870335600754742) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1466517) (lf 7379562407478526738462) (lf 1466517) (lf 1466517)) (node (lf 680007) (lf 7674638242969750470664) (lf 680007) (lf 680007)) (lf 1148555360443678942)) (node (node (lf 1351717) (lf 954842291477118992) (lf 1351717) (lf 1351717)) (node (lf 9224227823600260169882) (lf 7822257251347178405932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826975) (lf 936836692953399310) (lf 1826975) (lf 1826975)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 6715326490739862650896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738221912093) (lf 7600923344060025405484) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709958062240) (lf 6936714440123032567822) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7084324427007554584600) (lf 1417261) (lf 1417261)) (node (lf 12953575601) (lf 7600923351756606799930) (lf 12953575601) (lf 12953575601)) (node (lf 13282128667113555558440) (lf 936845490254381104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 927848735823216664) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221903) (lf 819750793317302300) (lf 131403519221903) (lf 131403519221903)) (node (lf 13960298636) (lf 122607493185586) (lf 13960298636) (lf 13960298636)) (node (lf 2007157) (lf 8781496947082539794470) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 864793393975787578) (lf 10268893321) (lf 10268893321)) (node (lf 2007229) (lf 9150485867354883948574) (lf 2007229) (lf 2007229)) (node (lf 1777875) (lf 8560136001704948105224) (lf 1777875) (lf 1777875)) (lf 8523817057))) (node (node (node (lf 1335435) (lf 3309875) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 9150359758868735950864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956087) (lf 9150593961442522431532) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 792721505279934484) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 7084387477402337886232) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295834821) (lf 9372062984415078187066) (lf 14295834821) (lf 14295834821)) (node (lf 7449960491) (lf 1071960076145508412) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316510998665) (lf 116559171977244) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 900825483422728220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297862) (lf 122606955888682) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 7010609521500759752752) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537050976269) (lf 1008911880586788928) (lf 33537050976269) (lf 33537050976269)) (node (lf 16577388723) (lf 7822194198753371848744) (lf 16577388723) (lf 16577388723)) (node (lf 6510288969) (lf 738678309214519308) (lf 6510288969) (lf 6510288969)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 9150449830861283524624) (lf 11342766245) (lf 11342766245)) (node (lf 96114251527134608588390430) (lf 9371810776238875213870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7852564549) (lf 846766900637040676) (lf 7852564549) (lf 7852564549))) (node (node (lf 43431850270731) (lf 3375481) (lf 43431850270731) (lf 43431850270731)) (node (lf 846773498580074636) (lf 8265069170114444247064) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538450182190) (lf 6272640672762163413028) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 1144050653250650140) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206735) (lf 7674485120582419595272) (lf 15101206735) (lf 15101206735)) (node (lf 13872496543863466164312) (lf 882808888305942588) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140627843104918) (lf 1117005970372755534) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2040001) (lf 8265006128515753967656) (lf 2040001) (lf 2040001)) (node (lf 761939) (lf 8560027917512914272268) (lf 761939) (lf 761939)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1116976278524887064) (lf 1400875) (lf 1400875)) (node (lf 140200551833775) (lf 7600923349557583544374) (lf 140200551833775) (lf 140200551833775)) (node (lf 7449927719) (lf 1071947981517602854) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3539327) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810447) (lf 783718697226534940) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 950362884595482632) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927409) (lf 846766897147379748) (lf 16040927409) (lf 16040927409))) (node (node (lf 10268893331) (lf 1116987276527599660) (lf 10268893331) (lf 10268893331)) (node (lf 11289668611578869858322) (lf 8264925058224903012382) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1744981) (lf 6936714436824497684488) (lf 1744981) (lf 1744981)) (lf 17114816699)) (node (node (lf 1008911880453079192) (lf 6346364587667236257808) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399648939) (lf 7822203208151649861676) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021966727823514) (lf 855760902262603788) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3440927)))) (node (node (node (node (lf 548875) (lf 3309867) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 9150296708473952649232) (lf 1368103) (lf 1368103)) (node (lf 12685107373) (lf 9371810775139363586092) (lf 12685107373) (lf 12685107373)) (node (lf 876645) (lf 7010528438015769264142) (lf 876645) (lf 876645))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 8264916047727113371672) (lf 59926672416811) (lf 59926672416811)) (node (lf 12953559201) (lf 9371810782835944980538) (lf 12953559201) (lf 12953559201)) (node (lf 15638257833) (lf 846774597218435122) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750796) (lf 1116982327987077144) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015105904783) (lf 1008901980485435420) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806795) (lf 14161281132) (lf 61028331806795) (lf 61028331806795)) (node (lf 13724918087124272316500) (lf 6936768498711723900970) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14563942553) (lf 954865386523361338) (lf 14563942553) (lf 14563942553)) (node (lf 12684927125) (lf 8265096195010743402526) (lf 12684927125) (lf 12684927125)) (node (lf 1777815) (lf 8560145008904202862600) (lf 1777815) (lf 1777815)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 9371729694952907980816) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148527) (lf 7084369475098456277038) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925283) (lf 882793497827508244) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3342701) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 9371783742546483036184) (lf 59927477723149) (lf 59927477723149)) (node (lf 15369543813) (lf 9371846814931498893376) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 1098982773421408318) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 136352529055772) (lf 114910844559501) (lf 114910844559501)) (node (lf 26941189365777) (lf 1116998268757737500) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092016033906830) (lf 103361341448252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 846773494217146416) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478164998020038606860) (lf 1116998268757762112) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12282290327) (lf 6715398561528040243240) (lf 12282290327) (lf 12282290327)) (node (lf 5973286937) (lf 801728703997820940) (lf 5973286937) (lf 5973286937)) (lf 3260685))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 15637749927) (lf 7822347307946563190800) (lf 15637749927) (lf 15637749927)) (node (lf 140200686117051) (lf 9371873826633658515502) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241477) (lf 1044925284241702948) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863553039) (lf 3473785) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060971) (lf 9150539907251877609496) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135164195684672269221896) (lf 9371954905720602493000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718443) (lf 6567806592340562624548) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981044251920580612) (lf 927848736896958504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751783057) (lf 9371702681051725103134) (lf 106114751783057) (lf 106114751783057)) (node (lf 1843409) (lf 8559955857719852957704) (lf 1843409) (lf 1843409)) (node (lf 16712114393) (lf 8781695117560772362300) (lf 16712114393) (lf 16712114393))) (node (node (lf 88521357598865) (lf 1008922877850550356) (lf 88521357598865) (lf 88521357598865)) (node (lf 16711688345) (lf 9371846801737359360040) (lf 16711688345) (lf 16711688345)) (node (lf 680011) (lf 6567806579146423091212) (lf 680011) (lf 680011)) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532267570048622626) (lf 7822131139562495524888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 9371810785588751548590) (lf 9371810780636921724982) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15638257863) (lf 846770199171924010) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 878307490117713936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123585039) (lf 1116985074618007580) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769480) (lf 122606285078542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15973810352) (lf 1044925280752042020) (lf 15973810352) (lf 15973810352))) (node (node (lf 10671546515) (lf 864786796906020910) (lf 10671546515) (lf 10671546515)) (node (lf 92487031319406406267060242) (lf 7084369466302363254814) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726248130400632852) (lf 7010510420318724866056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16779215036)) (node (node (lf 319523) (lf 9150269686876188377104) (lf 319523) (lf 319523)) (node (lf 105015911211163) (lf 6863008545114027376684) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 738678309348737038) (lf 794719) (lf 794719)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 7379454313390888255504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548461) (lf 9150485875051465343020) (lf 1548461) (lf 1548461)) (node (lf 942187) (lf 7231970431693979353102) (lf 942187) (lf 942187))) (node (node (lf 2885804043) (lf 3228003) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 7822203197156533583896) (lf 33538124898317) (lf 33538124898317)) (node (lf 614467) (lf 7822347331036307374138) (lf 614467) (lf 614467)) (node (lf 16712016073) (lf 1044932980823097394) (lf 16712016073) (lf 16712016073))) (node (node (lf 97316511015053) (lf 94568939094044) (lf 97316511015053) (lf 97316511015053)) (node (lf 131404458746023) (lf 864791188308672540) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 134155385176180) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007283) (lf 7010609518202224869418) (lf 2007283) (lf 2007283))) (node (node (lf 2080612379) (lf 1116994973108994106) (lf 2080612379) (lf 2080612379)) (node (lf 1499191) (lf 9371954882630858309662) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 936823496532164616) (lf 1630359) (lf 1630359)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 7084387473004291375120) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705583) (lf 7822257252446690033710) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 7231862348601457147924) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 3285391) (lf 9731940491) (lf 9731940491)) (node (lf 103915728511141) (lf 8265006119719660945432) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893181639) (lf 9371873836529263165504) (lf 13893181639) (lf 13893181639)) (node (lf 200118431989860) (lf 1044949473497514064) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 7674638247921714299016) (lf 927848736225869854) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416605737) (lf 1144024264971190300) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412305) (lf 1071972722408276028) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783987) (lf 855780693471903792) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960965571011592206) (lf 927851487487967304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581239) (lf 8264925063722461151272) (lf 1581239) (lf 1581239)) (node (lf 16711885013) (lf 1071944681640542220) (lf 16711885013) (lf 16711885013)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 11342749833) (lf 9150593946049359642640) (lf 11342749833) (lf 11342749833)) (node (lf 140200686117039) (lf 9150593962542034059310) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369543845) (lf 765703206855852070) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 9372062965723380514840) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107132035271) (lf 9371900865823608832078) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911055) (lf 6936768495413189017636) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 864785697394393132) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879686313) (lf 7379472335485979164702) (lf 11879686313) (lf 11879686313)) (node (lf 123709085524113) (lf 792721504474628104) (lf 123709085524113) (lf 123709085524113)) (lf 8523833451)) (node (node (lf 123705863954577) (lf 1144030866671910996) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638710399019) (lf 9150593959243499175976) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608356753915930) (lf 6936768482219049484300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375389))) (node (node (node (lf 79791760533807327459983364) (lf 3473751) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 6346436649659320827928) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371806279240076607646) (lf 9371873831031705026614) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040911015) (lf 1044928582776586282) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581174406) (lf 1008913528579162128) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 837764092583575580) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695947) (lf 116009483894820) (lf 1695947) (lf 1695947)) (node (lf 15570960560) (lf 6936768496512700645414) (lf 15570960560) (lf 15570960560))) (node (node (lf 13745439023113) (lf 878304194132918326) (lf 13745439023113) (lf 13745439023113)) (node (lf 8929061901273685835922) (lf 8264979101420431556638) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098995421161226388) (lf 7674611221371986198536) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 115457101795695841518534718)) (node (node (lf 1368227) (lf 783705503086903312) (lf 1368227) (lf 1368227)) (node (lf 9224227824150620029082) (lf 9150404810258172526636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 846764700405825550) (lf 1843423) (lf 1843423)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 6715389541134645952528) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244511) (lf 9150512896649229615148) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 8781496933888400261134) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 7084369463003828371480) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 9150539925943575281722) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 882808891795603516) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 107215269134364) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781505959783715651750) (lf 864793387331960860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 122606553235492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443547861) (lf 846770195682263082) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579275) (lf 900825489529700416) (lf 10671579275) (lf 10671579275)) (node (lf 11437512780695877238806) (lf 6862963506918730334248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288981) (lf 6936615359831718608908) (lf 6510288981) (lf 6510288981)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 9371783738148436525072) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672799) (lf 7379562416274619760686) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258149) (lf 747687708834709540) (lf 7047258149) (lf 7047258149))) (node (node (lf 11611021453) (lf 3277173) (lf 11611021453) (lf 11611021453)) (node (lf 846773498580123812) (lf 8265042148516679974936) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1646665) (lf 9150593972437638709312) (lf 1646665) (lf 1646665)) (node (lf 200118431940652) (lf 127554087125096) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 1204243) (lf 1116982328389730334) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 1117009263874179100) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206735) (lf 720654014831771656) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 7674701321951836094524) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014166282395) (lf 954876381639639118) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711606441) (lf 7084387486198430908456) (lf 16711606441) (lf 16711606441)) (node (lf 15101272217) (lf 6567779557548658819084) (lf 15101272217) (lf 15101272217)) (lf 3408145))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 15637815465) (lf 774702701744455704) (lf 15637815465) (lf 15637815465)) (node (lf 105015911243935) (lf 7822257256844736544822) (lf 105015911243935) (lf 105015911243935)) (node (lf 7986815079) (lf 855775199403425830) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 1008893184392282140) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502109321) (lf 9371954912317672259668) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040714415) (lf 7010609514903689986084) (lf 16040714415) (lf 16040714415))) (node (node (lf 2080563219) (lf 954857689941966892) (lf 2080563219) (lf 2080563219)) (node (lf 11879653521) (lf 9371720695450234617886) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 936836692550746120) (lf 1745107) (lf 1745107)) (lf 2056427)) (node (node (lf 123708011454617) (lf 1144037463741677664) (lf 123708011454617) (lf 123708011454617)) (node (lf 67624193450035) (lf 6862972516317008347180) (lf 67624193450035) (lf 67624193450035)) (node (lf 1728667) (lf 7674692288364302270476) (lf 1728667) (lf 1728667)) (lf 3490077))) (node (node (node (lf 84122371432581) (lf 3440987) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913991695816810658) (lf 9371702677753190219800) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4362592305) (lf 9150593966940080570422) (lf 4362592305) (lf 4362592305)) (node (lf 66527500738633) (lf 801737501433020464) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 26939175854093) (lf 774708756306296856) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524477583) (lf 954857684640038940) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415693) (lf 122606956314666) (lf 14027415693) (lf 14027415693)) (node (lf 16846332147) (lf 7231970444888118886438) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056275853262856) (lf 1008906383028650038) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 2007219) (lf 7822284265248361283614) (lf 2007219) (lf 2007219)) (node (lf 778311) (lf 7674647250169005228040) (lf 778311) (lf 778311)) (lf 1148555360443547838)) (node (node (lf 10773096719422698307588) (lf 1008885487810871312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1548349) (lf 8264979109117012951084) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 87970460565518) (lf 1843297) (lf 1843297)) (lf 3227943))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 11611218085) (lf 7084261372214724771856) (lf 11611218085) (lf 11611218085)) (node (lf 1423172670715281452) (lf 7822284272944942678060) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 123709957996704) (lf 6936723447322287325198) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 7379472332187444281368) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953575585) (lf 7822284280641524072506) (lf 12953575585) (lf 12953575585)) (node (lf 108807751456828358694338600) (lf 96767761547312) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44533509398537) (lf 954852741401444376) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015105904807) (lf 837765192095219740) (lf 105015105904807) (lf 105015105904807)) (node (lf 13557596300) (lf 116011094507580) (lf 13557596300) (lf 13557596300)) (node (lf 66528306159701) (lf 9002857875967457067046) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876937) (lf 878307492936286266) (lf 10268876937) (lf 10268876937)) (node (lf 1351829) (lf 9371846796239801221150) (lf 1351829) (lf 1351829)) (node (lf 1827033) (lf 846751503984590856) (lf 1827033) (lf 1827033)) (lf 8523817025))) (node (node (node (lf 1597579) (lf 3326259) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 9371720687753653223440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356146207) (lf 9371954890327439704108) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892547) (lf 801728704534691860) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888523) (lf 3244397) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538124849165) (lf 7822257240352062128152) (lf 33538124849165) (lf 33538124849165)) (node (lf 15369576645) (lf 7822320312737077985344) (lf 15369576645) (lf 15369576645)) (node (lf 7181262891) (lf 1098981673909780540) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697043081) (lf 123156241842204) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450033) (lf 927847081589604380) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 950362887279837232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 7231970450385677025328) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020865789331144716) (lf 1008913531800387648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292327) (lf 8264916056523206393896) (lf 12819292327) (lf 12819292327)) (node (lf 8120967257) (lf 747685508469276684) (lf 8120967257) (lf 8120967257)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 11879653543) (lf 9371810759746200797200) (lf 11879653543) (lf 11879653543)) (node (lf 106115691405495) (lf 7822320302841473335342) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564517) (lf 855774099891798052) (lf 7852564517) (lf 7852564517))) (node (node (lf 43431850270727) (lf 3408249) (lf 43431850270727) (lf 43431850270727)) (node (lf 1433647) (lf 9150512885654113337368) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 9150539933640156676168) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 6936723459416915230756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190542357) (lf 774711505823563816) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 6346436652957855711262) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573265) (lf 8781289765007005958152) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130805) (lf 8781532987974186729532) (lf 16712130805) (lf 16712130805))) (node (node (lf 8191210140627843104910) (lf 1144027565989544014) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1384601) (lf 9150449844055423057960) (lf 1384601) (lf 1384601)) (node (lf 761931) (lf 738667311950757900) (lf 761931) (lf 761931)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 32438747504683) (lf 1143997876691763224) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551833759) (lf 7822284278442500816950) (lf 140200551833759) (lf 140200551833759)) (node (lf 6912794663) (lf 1098969579281874982) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124955787) (lf 89619861569552) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 837761893560287260) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906121) (lf 1004406080123928584) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040730801) (lf 8781496945983028166692) (lf 16040730801) (lf 16040730801))) (node (node (lf 10671562903) (lf 1116999921515298860) (lf 10671562903) (lf 10671562903)) (node (lf 11289920815357227327522) (lf 9150368773764572102686) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135043605) (lf 7010501413119470108680) (lf 64327135043605) (lf 64327135043605)) (lf 2048244)) (node (node (lf 1008911880453079184) (lf 7084234350616960499728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 103916399583387) (lf 8264925065921484406828) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 1044912086612508684) (lf 6510321749) (lf 6510321749)) (lf 3473695)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 9371657637358869921808) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 7600959372857044434988) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 765690009226657806) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 9150359763266782461976) (lf 33538124898341) (lf 33538124898341)) (node (lf 12953460897) (lf 7822320309438543102010) (lf 12953460897) (lf 12953460897)) (node (lf 16712016101) (lf 855781796473192498) (lf 16712016101) (lf 16712016101))) (node (node (lf 10035389090457605750792) (lf 1116999920173121560) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131404458746027) (lf 1116988373152940060) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523139599) (lf 14966587500) (lf 44535523139599) (lf 44535523139599)) (node (lf 1675403390463279188) (lf 7010555475006696325162) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14563877001) (lf 954870335869190202) (lf 14563877001) (lf 14563877001)) (node (lf 16443220133) (lf 9150539910550412492830) (lf 16443220133) (lf 16443220133)) (node (lf 2023635) (lf 8781505937789120135176) (lf 2023635) (lf 2023635)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 7822239221555506102288) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148511) (lf 7822239238048180518958) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 936836693356052500) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3162479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390292645) (lf 7379562404179991855128) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 7822347334334842257472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846250155) (lf 107762877825092) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817673) (lf 139651063988252) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737416622121) (lf 1144019866924613660) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 116011094081596) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 8781496952580097933360) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164998020038557708) (lf 1116999922857476160) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16577388711) (lf 7084333443002902364200) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 846764700271607820) (lf 8120901657) (lf 8120901657)) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 8265096187314162008080) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691372703) (lf 8265096203806836424750) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241445) (lf 90170691780644) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3506553) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 9371900836136794882072) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485877768) (lf 9372062992111659581512) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943823) (lf 6936741473815424745508) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046450943836164) (lf 1116999921246863400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460911) (lf 6420241643651337650206) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 738678308946083848) (lf 15101206673) (lf 15101206673)) (node (lf 16712016089) (lf 1071960072790048828) (lf 16712016089) (lf 16712016089))) (node (node (lf 106113677910169) (lf 1117009266760155220) (lf 106113677910169) (lf 106113677910169)) (node (lf 1116998272919339160) (lf 8265096200508301541416) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1007699) (lf 6936741460621285212172) (lf 1007699) (lf 1007699)) (lf 3473689))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 8264852997332330070040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9371810785588751548574) (lf 9371846809433940754486) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638257831) (lf 855777398426681386) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 954852740864573456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122169894) (lf 1144006672784883740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 116009215361044) (lf 1663051) (lf 1663051)) (node (lf 130857454665904) (lf 1071946878650515492) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10671546503) (lf 1008901984982138926) (lf 10671546503) (lf 10671546503)) (node (lf 12550856883) (lf 8264961087021922041886) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109380) (lf 7674593206973476683784) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1999036)) (node (node (lf 352291) (lf 9371630615761105649680) (lf 352291) (lf 352291)) (node (lf 138001528610987) (lf 7084369473998944649260) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 765699907113009166) (lf 778319) (lf 778319)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8264898028930557345808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 9371846803936382615596) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 7674692289463813898254) (lf 942147) (lf 942147))) (node (node (lf 5033287691) (lf 3309923) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723179) (lf 8264925054926368129048) (lf 59927477723179) (lf 59927477723179)) (node (lf 1614019) (lf 9150512904345811009594) (lf 1614019) (lf 1614019)) (node (lf 16712016041) (lf 97867273175090) (lf 16712016041) (lf 16712016041))) (node (node (lf 114908697059469) (lf 107213926793244) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384938639) (lf 1008906378532012060) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 1004399484933111844) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712114405) (lf 7231970447087142141994) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 1116999922454822970) (lf 3959660571) (lf 3959660571)) (node (lf 34638307680295) (lf 9372062969021915398174) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 8781587002582412951560) (lf 2023575) (lf 2023575)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3162431) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 7600896307069098344464) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705567) (lf 8264979110216524578862) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315726437) (lf 6936723450620822208532) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 3342703) (lf 11610988683) (lf 11610988683)) (node (lf 97318390243469) (lf 9150449835259330035736) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503794375) (lf 8265096213702441074752) (lf 15503794375) (lf 15503794375)) (node (lf 1639370194860933164) (lf 114359947591760) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7674638256168252850316) (lf 1008895937332641822) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941055115281) (lf 1117005965339246620) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 1071979319478042684) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 9002866888664269963312) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399830) (lf 954873083104755784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1499305) (lf 9371729708147047514152) (lf 1499305) (lf 1499305)) (node (lf 14564368537) (lf 1098966279404814348) (lf 14564368537) (lf 14564368537)) (lf 3293455))) (node (node (node (lf 2617368583) (lf 3408201) (lf 2617368583) (lf 2617368583)) (node (lf 15637749925) (lf 9371954874934276915216) (lf 15637749925) (lf 15637749925)) (node (lf 140200686117023) (lf 9371954891426951331886) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099005867796758692) (lf 792724804620124198) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123601455) (lf 774706000279355420) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912455614601) (lf 9371954909019137376334) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 7010555471708161441828) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910035) (lf 878307491996762156) (lf 1677910035) (lf 1677910035)) (node (lf 12953460909) (lf 7822194193255813709854) (lf 12953460909) (lf 12953460909)) (node (lf 14027399313) (lf 801728703729385480) (lf 14027399313) (lf 14027399313)) (lf 8523833403)) (node (node (lf 123708011454623) (lf 1117015863829921888) (lf 123708011454623) (lf 123708011454623)) (node (lf 67624193466427) (lf 9371954888128416448552) (lf 67624193466427) (lf 67624193466427)) (node (lf 2056415) (lf 792710507479302156) (lf 2056415) (lf 2056415)) (lf 3391773))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 7084306412609045069848) (lf 129204361732267) (lf 129204361732267)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 93469226663978) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574514024582) (lf 1116999919636250640) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 864785690750451740) (lf 97318524510351) (lf 97318524510351)) (node (lf 1925323) (lf 90170691674148) (lf 1925323) (lf 1925323)) (node (lf 1990771) (lf 7010555472807673069606) (lf 1990771) (lf 1990771))) (node (node (lf 1261021641035644936) (lf 927848737836482614) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548467) (lf 9150422816960100646942) (lf 1548467) (lf 1548467)) (node (lf 729159) (lf 8781415865796572561416) (lf 729159) (lf 729159)) (lf 140204578889919)) (node (node (lf 1400995) (lf 837748699420655632) (lf 1400995) (lf 1400995)) (node (lf 9224227824150619963546) (lf 9371765739143089799212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 855771899660582926) (lf 1827023) (lf 1827023)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 1335431) (lf 1335431)) (node (lf 127005875298439) (lf 7084324422609508073488) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956091) (lf 8265096202707324796972) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 738678309751390228) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 8264961083723387158552) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940559313576148996) (lf 9371900854828492554298) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 936852087324147772) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773263) (lf 109962102112284) (lf 97317584773263) (lf 97317584773263)) (node (lf 8781442908838841073806) (lf 1008908577555300380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 950362886608748582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007269) (lf 8781496949281563050026) (lf 2007269) (lf 2007269))) (node (node (lf 12550660251) (lf 927847087293972544) (lf 12550660251) (lf 12550660251)) (node (lf 11437512784544503480342) (lf 7084324435803647606824) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973385289) (lf 720657313635139596) (lf 5973385289) (lf 5973385289)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 7600923328666862616592) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216607263) (lf 7822284274044454305838) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852630117) (lf 765702107344224292) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988677) (lf 3309941) (lf 11610988677) (lf 11610988677)) (node (lf 792728653582860428) (lf 9150485864056349065240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 40136939708425) (lf 9371954901322555981888) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 130852622024812) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 1116979577060089886) (lf 3422724115) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 1144030862041055260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712335) (lf 6272532570977943535624) (lf 1712335) (lf 1712335)) (node (lf 9372063017957968363702) (lf 8560145037491505184828) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 105014166282383) (lf 954876383787122766) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711606425) (lf 8264979106917989695528) (lf 16711606425) (lf 16711606425)) (node (lf 16711885001) (lf 6936714439023520940044) (lf 16711885001) (lf 16711885001)) (lf 3440913))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289417) (lf 837753097467166744) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551866543) (lf 8264979114614571089974) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274535) (lf 882796797167697958) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049810471) (lf 1116979577059786780) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 9372062998708729348180) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773255855) (lf 7231970443788607258660) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691175955) (lf 954870334929666092) (lf 3691175955) (lf 3691175955)) (node (lf 12953460881) (lf 6715398556030482104350) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 87970057912328) (lf 1728707) (lf 1728707)) (lf 2056379)) (node (node (lf 123708011454609) (lf 1144050655733727352) (lf 123708011454609) (lf 123708011454609)) (node (lf 94905178124558541550665754) (lf 7084333445201925619756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 8560136003903971360780) (lf 2056395) (lf 2056395)) (lf 3522845))) (node (node (node (lf 110511187435657) (lf 3490139) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362575921) (lf 9371954895824997842998) (lf 4362575921) (lf 4362575921)) (node (lf 66527500509225) (lf 846773497706807344) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854089) (lf 878296495538143256) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403519221927) (lf 1008900880973791260) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027366541) (lf 116010289201200) (lf 14027366541) (lf 14027366541)) (node (lf 16443662515) (lf 7674692302657953431590) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056275853246472) (lf 1008913531129298998) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16443220147) (lf 8265006123018195828766) (lf 16443220147) (lf 16443220147)) (node (lf 581655) (lf 7010609499510527197192) (lf 581655) (lf 581655)) (lf 1148555359906676926)) (node (node (lf 10773348923201055662114) (lf 1116971880478375952) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738222026797) (lf 9150422824656682041388) (lf 35738222026797) (lf 35738222026797)) (node (lf 12986944728738600517712) (lf 1098966279539032078) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p26967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x366401e8647053608143f687f111a6230c40288330c4907f66bd81fd08fe0f4416a82c705ae35d41658f5f1fb235a433a866f1b2e364c31e82cc85af35ec0fe847f05aa0b1c7ec8d69060e0f947fc8d8a85ab0f441d181f91fb235a416582210452093433a8d931b2e18f41668d7507ca0fa46c18d8b05360b5c7f942cd9fb235a40f58287059a1a94136880911861fc40ff42cb87a23f646b480611a8a0ddc6c18fe30fda1fc446988c3100a20cc16a8d75059602547fa42d59fb235a414d83e91b160b54312cfe51b2911fe0fe83a31af607e47ec8d6903d63e443128ffd20063fec32c86ff1b32191c1bb81ff1b061fbc46a881708fd196631281f90746400c1418d751ff63e441ba8377003a360c11082291fc60f0432c86750fda365c46986a5115e3fcc3628d8b0ee211b2801c1f90c4618ac114801d06e93ff66bd81fd0c4a0e8c7c881f91ffa400c00e806106ea35141bb862b1b063fec7f187ed11a620148028d75060e3fcc6c54ffd9af607f431283a31f2207e47ec8d6903d6188c3378ffb1b263ff41bb863d1aea07fc6c18ff30fda362c4698313100a3514802c0951f99400e6bd81fd07463e447fe8d751ebf400c7ec8d69050e0e8c0fc8fe30fda234c4028fcd012a35147af83131b2e362c7a9c6a51ea53ff66bd81fd07463e447ec8d69060e362c1bb8ff99b060a6c7f9cfe308f23fe2312c3a31f2207e47ec8d690036008c047837506f60ddc3128d4b1b0608a401e829b1fc61fb43f888d3118620143d58fcd1aea0c2404d8d451a7606947fe4fcd9fb235a414d81eb04de3fd435283d51f9a365a7c8c1f9058e3e4400d8023045218941ba4f91858e07e47c88229003a01841ba8d450c560b2c7f94f91858e188c33a82831b2e0b346ba41fd9af607e46b781fd058e0b447c882d3059e35146cb8d8b013e1ab41f4828283fb35ec0fe88d30fda3f8c801c3771b053f8e7ec8d6905363f8c1be8d989fc707ac32381fe83fb35bc6bd81f91fb235a40f587f906f60ddc1be8d4b1b06366401e829b03fa1fc446188a71fc6400c6ba8fd91ad2191c6bd829b1fe1400e7ec8d6903d635ec6c1829b007a07f43f888c3114e191c80186ad2001400e7ec8d6903d635ec6c1829b007a07f43f888c30f56400c69d81a51ffa351404f82c50501400e7ec8d6903d635ec14d803d03fa1fc446188a70c8e026c1418d9520020c446a28057042a1aee30886baa00336546cb8fff8d3e1ada7fec09101fa02aa7f1cfd91ad207ac6bd829b1a9600f40fe87f1118620cc6b783d11ffa3f8c6ba4ffd900a1fe4136826b0c22002410a4fe387a20fa47f18d8a9fcb0f447ec8d6903d63ecc6ba83e907ca3f946c54ffb9fb235a41428287050235d27fcc7ef11aa205c19e4ff78fe2230c41984069feb07ac143826a9fe70a0c6ba4ff19eca3652460c067044d1e763ce88c0913b230c44e4fef83de1fe44028215001209ba7f6c6bb1b293fae3528d968f1b1e340074fe985ae0cf27f3c6150d6d3f966c18fe388f2101a7f0c1ed058e084c10a839700ae362c1868d448f1f20743c788bb0e1d3f7e35785e49fbb124c322856709453f6e2d985728fa7234c40e479f8f3e1f4a7ecc3811faf0e243b74fd58bbe14127e9c70f029e3f463cc88be9f9f208446188089f9b0c546c54fcb8926128c3878fc990a23f1e45a88bc9f8b3efc4524fc38d4207bc0498fae9f83018411247a98f523efe46a88169f7b0884111801b0c460a0a7d7cfaf04dd3eee35e8fb98f3a22b27dbc8d30ff13ed610a80571a891e4e3c987fc9f333e646ba4fb38d4209b27d8c33d102b1fe446988149f5f20143c788a31ec911fe23f833c9f4f090c0f982f31f5e082c30d861d1f4d3ebe0088013044a188c13f4fad85e609f26c7c13f06c91f1e16d87c71ae91e563ca88228f8f0b1c17482e71b1d195632a834b069e2e7a32acbdf06b62e62027c497009e195425747998f321f1a7d5c8d310093ea63fd88d5103d3e9e112801b04fd3e9627c85048f5f220c3d747a7806e069404981ef07b209c4402878f0f4e02ba427c8c3109d3e8e0f9804f0caa082a7d0c8a71f3f230c3f84f9d8c8600f41024f9b8d62028c1404f9987ca360a6c7cd451b2e027c356827e9aef201446988a29ae707bc02b82dd0429351e46d87e081eb160c3f288cb10e503ce079801b01e9350e02a865f042934fe6a18d3f1a8e0b846bb4d3f85da0b8c69f4d439ae6350c1728d8e9f2f17d4300877b0bbe14927cac8cd1f2722e442d4f919ade35ec1648d749f1f19442574f8d8bea16ec3024f8b8bea14f427a85269f1317dc7ba4ec583da07ac0f78ec49f0f026c15880c089a3136c26885989f0b1abc13f4f619ec2072c7c1c19d00551aae35586a90bc93e0646b886a9eff21b446587d89efb17a40d485ff1ef71f5c46b88869ef317dc25a84f50a76149a7bbc75f04ea10341fb4f75896a14aa7b9c7650efd3dc627a85009edf35e46b582cf1afd3db635682829ed717cc2d7815903763da60be8f678fc2236c3e448e38e7611c21f9c7e9111e238a1f3c3e701420a021f8c3f30bc60fc27b2c6a10d6d3d8e32d86a50d8d3d860b6819b03953d7e18b82289ebb3d7458f83ff15fd3d76200840517f93d6e2f981951ead3d660cf81c49eaf108c7aac163036d3d4e0f782e307aa09b27a8c1eb04013bbe32086491ddd) (q (ReplayFast.packedGroup 6 0x246bd8fd91ad235bc116800d1afa001c6c5839707b635d41e882c703d6030c02b832304221ab43fc88d30fda085c0ff42b383ee026c1598280842f07dc7ec8d69053a3fec04d8d3a8013001c6c582c7001a35f47ec8d6903d611fc6cc86f900120f6c1e98d751b060bdc17982f91a8a35bc6cb8057072e199410c87fb11aa207c1b4813f0706352a004c00d1afa11fc6cc86f91fb235a432382c703d61eac6ba80091ade0bf43838d45012a09cc40488c30fe220841b5800506260812004c7ab1aea00346be847f1b321be47ec8d69000e362c16381eb072e0d9c41188b50ffe202c10b8d45060a365c35286650011085e04a8057042e09ca3d5c00d1afa11fc6cc86f91fb235a40038d8b058e07ac17b82f305f235146b78d97072e015c33283671f52086223fc47f0c221f1c6cb87ab1b291f1e34f8d948e0f0bcc17f8feb1ae911fe0038d8b058e00346be8fd91ad207ac23f87c7072e35bc17982fd1aea35141ed809504e620244618d950fe20a4c38347c78f8e365c17f8d6f0cbe1b946c947c78c26001c6c582c7001a35f47ec8d6903d619946b782f305fa35d46a283db012a09cc40488c310420d9a23fcd950f5611fc6cb47ab800e362c163800d1afa3f646b481eb05f20bfc1828d751ade351432c839700ae20243c9821888ff36540038d8b058e00346be8fd91ad207ac23f88d5100e19646ba82f705e635146b78057072e0b2c10c465983d60f6c1498fb288ff001c6c582c7116202aa1d8c11501810b2e3fe8773118622cc36240098432002413940079fb235a41658d75000e0c4e1498d9485970b2c7ec8d6905ea0c1c6bd822d1add001e1658fd91ad207ac00388c310120ec46bd822d1ade0c541898658800f00346be8fd91ad21fc444a847f0f560bec1818d6f1b2e1a9433280071b321c1c6ca400783d61be400382048e0f3f646b481eb0e0d1eae23f82cb1fb235a40f58d7b045a35bc18a83131b2e3514315880f107622b4800470787163e746a5447f904200346be8fd91ad207ac30786471b3211fc6a5813f06d60f641c28d8288ff3f646b4864707163662165cfd91ad207ac1658d6f05f60c1c18a83131af635d46cb8d45050e18ac404831991861fc40ff42cb9fb235a43838d751b2a0a4c3838d751fb235a40ff847f0fda351446983190596365a003c0070c311c1e0068d7d1fb235a417a830f1af6365c3328fe10dff1fe446987ed03fe1bde14f8d9483ff3f646b481eb03fe190c6ca46879f7e1fba1d8c3031fd63f646b481eb058e0c0413780951a89092e0fc83b10cde092c17d822285971a9416546599b2e3514315c6a505ca0254137462585fa19bc1258fc088ff015c16e81eb08fe0854305861103fe09b416a447f83d61fe43fd88d311aa1fb440381ff0c1a0b521f4c5890b163e5a1f2c8b510690b5e3ac876885ab025416e826e85970b7c3328fee842f184410c400d801a3f646b48d95042e0aa41498f98842f3f646b482cb007a085a165cfd91ad20df46cc8647001a0f440f582050fe2230c41982cb1aea0f941f48d831b1611ec20342cb8fe2230c4538d951fb235a41be8d990c8e3d92136cfab0fd909ae4418852842f0dec6a541fd9f6e1fb209ec63d015f07ac10240ab8ee61b12006cfd91ad20ddc6c1800d05523652006cfd91ad20df46cc864706f6352c01e83771b0607f40fc81eb040a1fb446987f9100a0b5400680ab06ea0e541d083a31b1635bc0578d750562026c16b827b0f8e1ab417b8d971a8a199402b8218815f0b6c1ea826d04d61844004821881573f646b481eb0c8e00f410287f11186229c00a8d5d02523e1c7f88d74801b0b547ec8d6903d60df46cc864706f6352c01e82050fe2230c45387ed11a620141bb8d8303fa34ec00680af1ade02ac1188216815f07f40fc83a306ea007411082ff05f60bcc6cb8d8b1ea635d2055cd3b001a0dec6a583771b06069416a8fd91ad207ac1be8d990c8e00f410287f111861eac45387ed11a61fe40fe80af015604f432f82178596364a09ec1f91fb235a40f5813d0506008c04f83751a8a0e5402b8216827b3f646b481eb058e0bdc7da40ab9a7620147ec8d6903d635d404980ab01f204f413786a11b2904f66ba8fd9058e0b6c6c5848505860d82057c37b1a963f646b481eb06fa3664323803d040a1fc446188a70d3a3f646b486471fd900361bd8d4b06ee360c0d282d51fb235a40f5837d1b32191c01e82050fe622d43e287f111861eac3f788d511361fb4469889303fa07e4115825d048e0edc6c98d6f06ea197c00a8029027a053c2b285671b2211fc30e869d095e12f40578687001a1c1c30c447f8cbe06947ec8d6903d6191c01e82050fe2230c3d587ed11a61fe40578fd91ad207ac0478009012608546ba82c705050b5e158828085ab07f41bd8d4b06fa366416a8fd91ad207ac323803d040a1fc446188a705961d0c6c942d58dee3f646b481eb0c8e00f410287f3116a22f438442cb9fb235a432386e5200107f60fc8fd91ad207ac6748ceb1af607f4115822d047635bc6c983a30cde089c00d801d00ce0194165837506f60df430f862b0e02352c6cc8ffb0b3200f432382050e9e1fd434d8883097a13444298d91059b124c2b384a0859735ec7ec8d6903fa08b46b7822b074607e411d8d930cde088c16381eb06f60ddc1be8d4b1b06) (ReplayFast.packedGroup 6 0x7645d38a750b4e1e145d587590bf2405c7c8817b173a1f2422688db0efe1f8436d8f5508722e6280bc147174a104480ac7210ed140461bd8ba90bf6074c0eb81cf14222e9c53a85ed0b4e17a43c2815b17561d6422b877d0efe163c35f86db0db22e645d18535019a17fc442888911b6232c42f87cd0a3e05ec2598145028e2e841098ba4a00b40141bd8ba9173e1e2c5d385bd079d40161bd8ba9173e1e2c5d389478bea3e6232acae31736251c5a385f3032a058c32a859b200a2e7c8088ba70b7a16c453a8ba5028e17ac0bd880720271f2438288db0fc23d547d4842f173940468028b9f201f0dec5d48785175640363ac84110ed540162cd816306f62ea47ad87e111b61f243c58ba70b7a16c453a8ba52007051c0bd46558caa2e9c6ccc5f50c09195657185e906f62ea42d39003173e06542f98785175617e46cc835f0caa284421c8f550fc2236c44285ff1fde14bc29a8ba117461b6425a84f50a4936661bd8ba90f0a2eac8018b9f02c640145ce842f078629d46cc900b828a051c5d290098aba1c842b95005889a1024248500386f62ea48008bab0bf21e2c801500186f61e1c5d4494795c62e6c4a3858d0b3640045d385bd0b6229d45d2815b0bd6051c4038705200a401e208876ea00b2e6c53a815b06f62ea40bd87cb11ae1f5c5cf8f5f173a3fec3c38baaa00316342c5837b175240143c28f97175525262ac8606928f401c8008bab08ae17ec4a389490eb21df43bf873519d21c7c3b350078bf6400c802c37b17521e2c5cf50018bf64004801c605174d40061bd878517513ff61bd8ba90f0e2e7a7fdc5fb08c23d620a9c1530ae53fe6052810c9feb15242954ff38d1e3fc43194fa988123ea27f8c75d0ecd3fb62fd8fec9fdf169429b85fe9fdb112c7ac44798aba11e23f5c8490fd53fae22c8f589fcb178c3b44fe38fca0e6c415c8cb10553f864448fcd91961f321bdc3c506f51cb6398872d0c650dee5cf837b17561e245d38fbf8bea16ec7cc4fb58bf63e627d9c3fd1f531d7c3b44f998a9a180a7cbc5f908ae07142f1877c9f23056c2178d9886f70dec1e28b9e917b17b40cc85ff110a236c0ac84331179230646087e09b3316a42f681991b2206da3e3c5f90eca11843c147638aba15ca2b7c4a50add1d860b188228def21143e381b887d702940d64133814a04ca1d0c55d0add0dee3ac83eb1292251c38d872f1b321d44571837b168e1d8437b8ba50ec6157423b85f90ef619a439786cd0db61a3c319846b07421c0a1f5c949128e1c6c3978d990ea22b8c1bd8b470ec21bdc5d287630aba06542f985f90eca116c22f877b17362e6435f86691eae1f9c45c88630d2a1b3436c868f174218cc5d187030966033c29083eb09de17923b0c3fd0edd1bde3b085eb032a1bdc0d58b9b0fae0efc46b8a750f961fe60ac85a302f51d860a3876086f70dec3b0c3cb14e90dee5718f91174a1d844a489470e361cbc6cc87510aba15cc2b7837b0c9a1c0c3fc47619292251c38d872f1b321d442ae87610ade19343fc47638aba17e43be87810ec61d84334856f0c9a18ca7c8c72f0bf2168c0a38f910fae235c3e5817b02b62e6c69dc4671a753e460a385eb0bf21d643be8461173a3d7e0cb84010355366639785f90e36166c2e185b50b7629d45d28ba70bce17b43ac87690efa0ff420b8ae3028e18b45a3846708c22e6c5ce815b032e05ec6cbc1ab1b271eac3e5462d832a056431681b69b233d9c0bd4d7d82b2208a046c5f908d21b6c3c0408b811600440464d7b90922242675c0c3021d1c4e39785f90e261c5c3ac8cea8dbf2e6436f8ba29aeb051c3fec55b0ff935be3978d4b8bf234ea6a2c4571a771d643be436f86de0fd2675c77b19d31b3436986329183236c44248bd8fc206da459c19d01ae070a403c5a30ab6201a456c88d1153223c422489591b62362436c6950de9215e07d81a890a71d7c3b5483588b205c47ac48339756003622d800c904717cc20e8199036d207e43588d710ad2076465886c900f15b40bd880590d6235c3e547fd8ada21b446587d903551fe639785f90d1218cc3b186cd0ef51fc638987170c651f1e44787e88f57235c3eb47078fc2236c41e46f7832a3d6c316c1ab09a31f8446d87d488f316d42b943678b5217fa100c0410401084e2528570842316bc0be42058cf219dc2cc400d8eca002e39d877c801307d433c88c0800f18b4311805d0449000e0048d7b1fb235a437b80091af613440038d8b0422360c23c8213001a35f47ec8d690006002c2038835116a22a4383400b83d6183430a8366800700246bd84d10422360c0058d6f058e3f646b481eb104622d4454880b0e0e183410280031f9a35d418587c71b2d1c1e7ec8d691b2a1bfe32186b889a3001c6c580091af608446c1847904263fda1cbc88f0fa10846109800d1afa3f646b481eb070a366432386f90706352c01e813f09a107fe23e833c801700246bd8fd91ad208b40068d7d000e362c1cb8213058e07ac0ff87ed11a61fe440e821100160d92268c20506d611fe3e987ec86cf0814002836a86271934268869a860b1fbc46a8817067d085e3f888c3114e1ada109c009000e362c0068d7d07b635d4109830b0de1084e0038d8b001a35f41ed8d75001235ec1638fd91ad207ac6b78397045a085c6a283111b2e199437f8212842f))) (q (q (ReplayFast.packedGroup 6 0x1bde06786f6a0cb1d64831c4691745417e2fc877b1eab1d9c5d0c7150e3e33a2422c1d9203a01f4422807d128e223246ccbff0f0e3002446cf891849211669d85478eb2151c3c58c148a8f1e2c2a381970802417c39d85e90bda2fd420c884516b63d543f088db110a3fbc5d08ff5144921162fc90630efe17a42f6846911b22114447888d1fde2e848288a24a0c71b6c36c88d9115a2e8282fc5f90bda1df43bd84170db61b645d08885111a236c44787e1108a2364005878b183b2d6c5f48c1d019e06e25d0c5a50bd217b43c585ff0a62307246cc78b10532fa47ed8bf49043230c41045478f162ffa03ec54700fa3efc604407d83b240742a3807d150a2fe44148c0d0b52418c5fc482990520eec5f748298eae2a142d485e90bda10c4395815b10522e845ef87c90f9a236c46588d911121dd41b386bf0a5e40fc1a88a1f1fde300c34a86ea80fb0f2c2a34079839a059c2fd835101be04e40e1807900fa066c7c1454783b24074605905f20ca30248338c0d0eb2151c5a9906980160f3a833d01d1816417c8328c0917f2065c2f88757150a07646a28c0300e216bc2a685f50c0616c4603855b0bd6051c0bf87c90f96236c46b88790fae21ac2ea81a90ad613bc052849d0a0525262fa81d51291419654285af17f21e1460690638eb217a40cb90618ed61d9c1fe87050e4235d4603505f9816417c7cc8c08906701bc419505f8f0a41746064f758bf21b6425a85430ef61dfc7ba85250e7611ac27d8301200a1a44379505d8eb2416e3b59059870a1d9a7fac5f90db21dec3bf85930e7611ac0718ff4a0af19ec3a2505587061da2829c5b702a5002e2fd846700153e3e4ab84ef0a0a14043b380bb0e423e3a828c5fb0db203843bd85931fe941362fd904ca09f02ec015504d81d63dd2825c55b0ad541262dd87d18bea1f4430250478bd640c60a38806a0431eac41f48339ffa043c42c88cb0f7d1bde37b84808fa307842ac86028a8f2a140ac81950be606c42d790310f921f2c3e787d111b6235c45c888f0fc21f5c42d88cf036e105c54285af106617d42a3858b0b621df46038c0d0bd6051c81083fd0355151e54285f50c0a180c0f0852f0aaa151c6018c0500e2411625984cea087051423c504188161dba3fec5eb0ff940fe29786f0a07b1f94415839e8f2f003c4418796a0731d7c81c41538e42054a81dc3510aae04e281cc45f174540de035817c8ae71da42b983fd028a06aa81ac5f3087a3d52006c5f9001940ce3828766a06305645d0502f814a06a2816c5f308723d52815c7ab0f793e662fa85bd1f311f0e42487c2a0533f343df485f91b6217a571c75f08162b8a1b7c75f08160dba813c7050e8905fe0bf857902ed20ce33f8d45180510ee21d8832a0431c943b487051a8a1d1433f8c02a02317d40e89010974717e45d1501d8816214a807c15b2017083c7ed839f202620f2800cfcd10812e662ae8b988adf15742b742138aba084a7fec67f0b5601bc2598533099d3f6e197842109013e263c38c269a771e2c5d5c78918511cc639886890ea12e9e3c28c0c974b17e4397877c97471b6c3bf4ba182f605f40a2814700e2301c6018b9f8aba1c847ed4b9d8e361dba5ccc7190ae52d1e06f81e895c71c6c3b44a758b46400a508c71b0ea1218e3f8876e90531cac21d820f02b616a41cf882911b61f240bd8145028e301c23cc71b08f120ce107839e9027150c7c4437b9172204a0ecc1d908220dea0eccae3173e2e9c2fa81d914222d1c4198b9d200210745d5873b0eb21dec3be846517321afc0ca85f306f60ff45d38d450db22e845d184b3019e06e43f087e711b622e43ea8863128e14842d885bd0b8e2e9453a8ba9828e06aa0a9c55d02a528465cf8ba70bea07648008bab0e7634ea419cb9f174e17d4419437b86f62eac411c7590ed50dee5d3882306f62ea42f88ffd03ba077c0eb8ae314ea28445a385af02b206544298b9d086e06dc3f088db0f9235145d0806d02f2051c810900a974f2e9c807901ca04b17ec0b8819f0395408e27a85e4904707641da8822a04316c45d24feb8bd6051c0ac88069f671cec6a548358bf620d2419c1d906f62ea43c3883290472e7c8108a75203a17d45718feb168e208c5d285b10c09208e0ac819506f62ea42d785eb028e05ec40387c90f961c1446d88d70fc21f5c41181ab1f662e727f5cb9f204229d480e85f515c607640b88feb173a10048118a111b3216e42d88ba101162e9403681471ab20e0c6a45023a0364072291c52301e5408680e901f8bea404280ecb9f06f62ea43c58ba6a03717d44a4501980fa01e401550178bf21d6439d84510ef920be46b882ea027236c41450118b7a1812438c8db10e2160a802c7350e7218ca6a2c5f50aa616e43014b9b9092211a470c8e10dbf22e443146558aa214120eccb9b15c6195480286df0b0e162c2cd81d9142235145a385f3032a058c8078ba70b7216f42d88ba114ea2e9403685eb028e201c809817c9a8b0dec5d481d7174e1e146a28baa83b3074c0ec8b468dbf40445a381d91422403c5d381dd14ea0dec5d485af201e2e9c2fa8163032a17cc301901917561d6480b817b0f92236c3f08f55036a105c21c80cb0dbe1dfa80cc37b175216bc0b185f3087a3d543f0855311b62e843e48f9180da05f20ecc163032a17cc1bd8ba903be) (ReplayFast.packedGroup 6 0x20e645a88388f8b22d43e2461991a618623c6c8d30f1921f646988ae906f234c41b47b391a61eca30cc8930c3121ee44b86188bab22042ea487990fa175243bc87f0ba921d643c85d490e721ec2ea458390ea160a42ec8770b051e6e439858289e72174279400f8f36003a3c8c791001d3db614b86a103de3eba7b5c163036f17cc0db4f598b5217fe2f685fe8adf16cc2b74f5782ce07127aac5f31ead35ee2e090669ad3150c8264ba38eb22e8a69dc1df203518162fc8604983b00fc7ee462b83de18aa60dc1f51f8130660fb8f84982717e47b9470383ee3db2257c497095d181e2b0870287cf07dc1f341438ac6050a105c1f30415089e0fa8226845307d4114427b83ee09ea301c5f50c0d15d62fa8602844b07d4112422383ea088a110c1f5044115762ae85748ae315742b845278bee149a304c5f50c1112ee24c84ba850707dc141427d83ee09f2140c1f7050109fe0fb827e8a5317dc29445258bee1492295c5f70a5514b62fb852c8f0717e43c1477b8bf21dea3bfc5f90efd303e7ec8d6886eb07e41ba41c98bf607220e1c5fb03852e962fd8f58838b17ec0e241c78bf6071a3bec5f90ef91e062fc878097331164812462583ea1892511c1f71f35259e1578fa6839717ec0e54961896e16624afc1b50ba2146a4aec15b06cf16a42f6817d1fc20d9a4adc4f50a0925662df86950ea1254e021808292a304bc04548ff8eb2002a47ec66b0d35236638f876e917b17dc25a8598916720bc3f1486b8e5e023242dc5fb1165212642d88b90f9e05fa423c86b11ae1f2c0bf40d781ae036c01547d782ce3fea37bcd9702fd195e0e888348ae717cc0ac81b68a8f17ac0a38f5e82ef1d743ad863282a7076480e807d02ee166c0a985c30b6a16fc2dd87d70a8e1d642c585870ef61b6436d8ba5082e17a44248197080215cc00586f712a601c44228be518322d5c29888bc8ae7054c0bb859b0b8616d403e85bb03b240742df87d70bd2151c3ac858b0b0e1dec42484010db21b6c423857312ba25944ac457383b2166c2da85bf0b861d642c585870ef61b6c36c85e90802211c47e849d0d9a1b4c0cb857311b216143b7874f06ee0e04381865719d123f620085e90ad630445f88be5183201c47ed84b30a6213344208859919621622b5c55b028e3d7c7bf856a908f17b45438a8114fe2a247ed8531108e35ec2ff48d98e0a1fc44ae8d7511f91f5e6098bfd183e259454645478a8e1e244b3417782a605dc3e6c7590e361d9a2b9c8ff12be25944ad417782a601f480e81d90fae35142b988d9184e2a345fe8f5d02ee0eec5f94177883e3514395815b20162f9c3f48a23067601ac24088451082307c4658b990f9a05140bb47e98d2a1fa246cc54708021e2454885a907762fdc20c869502b61c6c3a8872320162fac3f48a27067601ac414c481200205f23f4c55706a21bd23ebc15300fa40740ec85730fd220a43eb8947184d1f5e03e815303b21f5c7da87d08faf107c200819718262a340388845183e1c645cc814502fe1f2c3e688d711961f5c42081a70902029419d8a2311531d9c2a88fd4905301f40a9857303b240743f4894717f91fa62a385e90f12305c548896700e22e640a288288fc31fa445484808bb3083435f831c8ae70f2c0a945478f1230020a9c07d203a07640a985870b1615cc3ac877d0ef6105c36d85470b7217042d988d917fa3d7461281970fc2002c2ec48d98bd21e2c5478bff18422fa42008147065e3d7c446d0210901151e0ec901d00fa054c2b987590b16161c3bd86d90db61df420b854711b222342d88849032e100480786f712a601c442289511841254e6088c0f16aa17ac0a385ef0c5925464228b5717ca30640678f6a8def29fc5448a69065e17bc37b484992a2254c424488d8db622347ae8c25032e1f8460d800b16b123663ac858b0b0e1dec2de896112c621263ac8f548ae715cc2dc8baa8fbf21243ef488d97fe1e2c5fe45738ae634ec46c888d0b62259c3c38a8f182a259461049679522305c611896580e221162f58147105305fc6c98f5e8ae716f45d5415380fa40740ec8153108a35147c487590ae62ff47ae8c25032e176400590650fc115ce7c487590bda17a43c5896712ca2a3c5ff85a9032e10042b98f75183a2d6a2b9c401032e1d64005906517ea20a40ad883f1082235c46587d70f9a400c610855d0e4215ca834c3fd0ed1403e3ac90688fc32a345f38bf308361c9c807415380fa40740ec88451f12054c8378d4517fa3d740cb85d99a8a2ff45ac841d0be61d642fc8c1b0efe1dec39d846b17e641b47ab8a230bb21f82837c7590bda1e2c4b3896517fe2d6c7ba81970802307620e8b5b0eb230745d186db08ca2fd47ab906d0fc228942ecc8db06761762836c55720d70d443784c1d983a2fa43f0832f11b6176641e848082a7407403e88451f121d642fc81d902ce4044005906520d62ff47ae896112c62fcc5f381971fb620fc46b87d702a6307c2f585d8a0d7407403e88451f1241943ac800b02ce17e40ec85e90f16259c4b28bff17ea2fa40cb84011fb620fc46b87d70bb33d7c0d68145014a419c1b0854b0de21bd428285090d9a1b4c34885d9200a0c4a833c167039a01fc0c8504d8dba41327c4cd4517573e245d58c249f131e2c7c44845a0ba211260dc5f30db61b645f38c1b065e)) (q (ReplayFast.packedGroup 6 0x404c3e450678dba14fc294506180ba254a828c49b0bc904d642f813498271b6c609504d8bce17fa81ac6d90a49233e6a3888511690e5e39389550f920e5c6a388cf06321d1457a87051f51409621c80c90375403e21981b8a017121c6b75003833e0dba109c0cb042614727fac0cb03693ef60cc8fbc9fe701ac4ae4fef90aa1fda7f0c7270e893e567ca874490cb1dec3be86bf082e219428f4fdd832a40d27e5c195036d219643287eb03713f0e04c80c09f831d943c14f71896a1492604c1770ecd301e0ca81aa980b154437a4c038bc2141257bc04d150b19442574a1f819606e2074c1cb01cb0394074802a90f714fc7b8455d918217fa266c7590e5e1dea03ecaf702a60f1c03e43e58ada3e0444385fe863310bc0cc8f6a842717440da407d863201f4040c54d0c0501f60408a1f181221ec60382130a6e01f42d98c0284272bdc6048a850102287c5ef88891f9a0f941098c03094b01b40bf4213810221ec60380498b66152c10984a500910f965428af70102287c6048bdf1112216443d8c070bd216a40a283e50b661c84601855d00da1274266857f06cd21ee6048081143e21ec29785370a6a300c6028f7909ea1414280895f813212a4060407d8102287c03e852f0a6e14d46018c050d3212944af4fbd886e15ca7bacfcd1ee92e9e2a18ba69efb3df42b64fb58b72366218cc081063215340f44c0b981613327d7c5df0a0d36560a3817e981f1184606c7650ef91cde0bb85e4863302046068737150a287c6a28c0300da01f4115831904c2096c37a4319981e365432186bd0632229a7d6c5af02b6255440387cb0e0a3e043b3904b0bbe12742804fa78bbe14147cec501009a12ba39bc5750b1235146018a1f0a66301427a8f8b0a0a14042c1c099009a030227cd06903550126280850909f2012406043718e6e0dc430344cf8b063e4c2674f9b9106226a7c2c19f03953dd63f2886111a9303604081e8981715fc0be4ba7896a149a5a9c1770ed51cc6398895782ee1da24aac15b02f91ff6259851a81032e9c040852f0c062e9c040852f00fa2a144aa895703aa2d4c57b819506ba2fbc60585af0dea15d4349868d0b6205dc603876b0ece051c1fe87050ff92fbe2dd8574974f01f41ae8bef18163024040852f150a3dd46018531180a13d47c28af7181a14140898ba69f1305640ca81b4981b17a42d4813901c22d4c0ca8785181a1d648304f85810230247ba8c030a62301427a8bef181614bc0f280e1174f14a436c8ba69eeb01f41ae80810a5e1a6437a4eb5910a351c0da4bef810214bc03e869706ba1bd245cc5b11b3102062a880808cfb05b401546098386067c236434989ea149209ac4b30a3d020609a8603010105d62dd8608810330240408175150a2fbc0bf408182ea0d24605813500fa03e41158d5d04c2095412d80811d6a392c7428c030cfa00f4343cf510d0e0d0a0bac135181205d47ba8b5300d22a142d4807d15ee2f7c442888910be3f341ae817b027604e42bf80a50186038445c8c051eff174428d4f75950a16a40ac817b17df3f344448bdf15ed05d67c28c070692302c5428c0902ea2d4c57b8bdf07ca22142c585b310be3e220bac135150a05d40348c0900fa2bdc5ef8195110a0d746a38139018606d243dca851efe2bda40fc16d02851eb640f84cc8a073e7c7a844078eb21dfa1f2c145201104d62a8813487af1e5c43d413597de2bdc7cd834918163dd40ea8b53032a2a140ac85af02fa1f246a381b7036a1f2c7c087ab1f9a17cc07c807d0ab617ac0a3904b0dee04d40d4849d0076048c04880ad0a061eb427783e510f20f5c2034f9b95ee2fbc0ea8b531eea2a140ac806900fa17ac0a3813514e93e3e2dc8574826b06543e487cb1a8e1eac09a4bef80fa2a145f78f85180e2a1457b8c0917be22247e6888510be07941a48c0b0b5e05ec0a28b9f0e421d8c2c58f8998061e14606875920a21dec60286bf09663e3c28c4f85950a2bdc6048f7f97be22247e68a8500fa29d45f7c15b076e2fba7bec80502f13dd66038f738b6215d27b0c6ad0501363e36c8bf98eb21dea469c75911a52f7e2f48f5886930f2403e4135836e06d40d480c3014a04d41a48bdf087210fc2198bef181a00345fc4d7582b629d26a1cfcd14e9257e25a84e880fb01f457b48db80be166246bc6891fe523562f7895e906714cc41948d3a0a23fd2316c5f30c59232e2f58d74919319147e548c38bf63d8245cc5ed1ef910ee395843a8157196c05548b785323f0a45ac5ed1fdd08063248200915f07dc7de48a58c6e3ffa16ac1ed05a922860f88d8e912f08dc6a1489383ea3eb2447c1eb1f3906e62f981b886db07c41b6436983e20da21b5c1f106d50d960f88364842b07b410a421983da0862137c1ef04dd09c60f7827084e707bc139449f8926127a250c4930941128e24984a28a3717bc28d456d8ab615b22b4c55b0ad106d62f981b4837717cc0dd47758be21dd2290c5ef0a41147e2f7851e8a3317bc28c451d8bde1472101c1eb040521de44788768fbb223c3ee479191861e423d1c8c30f45213646a884c8fdf23543f7488391aa22923e0c8b90f81200e45c88028f37232c3cd488191962322439c8d710e521d646d8874905b236c416481191b6204241dc83b116d21fe41d88a090ab20ec42a47b791061eda3d2c8830f49) (ReplayFast.packedGroup 6 0x1a6a2b9c1990ae509663278259008a082a87cc24f21f1442e03b87a50fe9442658187871601416686085d720b1441e2728086a20b27fc50091038f0a27f2880cb2b165a1e1459750ff8cde089a867d0cf170543f621b8c5a87670ddc1d950fb8c5620247cf888e916f190445b50f98cde017411350f790b2411287acc41188a1e1462150f387ea0df43b450f19042229a877c6750445345e1c48d16a1db018411050eb887e3232874c5131ec5348668d8d29045a3482873c05d0449439602e8220a1c719bc11250e18f0a2baa86fc0fb00a601ca86ec41521810fce1f98774a1b707f486450d98c8e1be438450d78856109420f8b6aa1ab2bac3c48aeea1a710f42188b72a1730c2485c50d180aa431a867c42f1919433633a82248dff1a7c37f50cb8cb61a12864c05705d6431e3328214a18b027c38150c3910a41362ce904ca183175c3b550bf842a42f6342887f90fe200285dc675183542e62fb85fb013e018407b50b7813e0c2413f50b580663d42859c06700c2149a858c31104fd1ea619f87a901592056168833f102a085235dc60b0d75364622981d31b2142be2da8719074112e636a84b90a4912ae2558500808f137c3268047095d42b60308228a15715dc2bf85ff118206da854cdd51daa0aac79650a784fa0a0c04d82c4a14b0dd41c94017802e009601280c0a14719443b750a18d5a41ba74ace431cb208c474a5099a14242646e782931b7d426614c9098a143378477282911e39427e84f8295054e3b4a84fcdd3051e371a84ec231046a3b5279ac01f004240126d1cda31e6a3bac1518edc9e6b0a6c14f8f409b473b5c79a82a91e49224601e80410072368a1f2c59d07c91f0e3e18890a1370c2c11150858b3a42126ccc1dd1b3142661558ece9de7099c7795097964202a451d50958aba06d276dcf7b03593b3617c8ecc87cf288c35683e70bc93b36356827c9bb30a4c7184dcd885a083c72e4dbd9b9a36f414982911bb136f676d82991b7937367898ecd055637320d7c7590ecd069e0d385cb035d2a0e335873e93cb1dc44f28a8289d313a413084ea8e3b1c743b3451d8a3a424e2e385fea123099c737422984521ce433a8782a11f152c37a508d9a961dfc3669004a11311545d1439d83da07c41ce45cd8fce1b7c3f285f3019612cc3cd85958b9a146a295c52b0a5216542f081caa1071d7c2f2416d8b161d8a06bc16d01ae3e0e0b681c9038e05bc7c140d981b20374015507d813203c21b3c53706cd41e643f87f6a0af1c1482b50318bbe1402812c19f038d402e28085df0ecd1ed642687b49fdf22cc1ef416d833605b40e24fad9fde127a40fc19b103d3e9e34280770a071e9444f43438686190c28188189f2f1e1463d467d82de19f26c8c0df038d2d560a385a3032a2d52609c45301be07225fdcd990b1616347cb44cf8bde12cc2674bed8bd6056c8184b578b5e01b44aa4b5582c636447b54b51986e1e1461d4aa1850e0a7c14d8f1c95130a3c1498f2c89c3169c2704a8782b236442b9436780da0d9a541c72b154113862d085af1595135627084d50b3119b6336866b0b312a0656685a919b529a60bb8a1d8c961dba501c15b02f527963928727154512c6392872718fd0e5e2a2860285af01f41cb82d7151612c44f28bf1076a01f24f2c1df14423514608806d0b5a075c5ab815917f512c62588c1e90af1b6c3c044b1878a3084806878518450b5e1cb807d0bd6420c0eb82d714d206542588a9110ae0ed454048699a8a15347d3876a90af3514543859f0be617ac2ad81631fba1cac3f187e51f021e6c2598a8908221dbc3828569093a21ea258c1d714d2077c4f290170eb2402c5408a8f09621c1483e44b18e4e16840b185f30ab6215c3f187e51f0222043cd8569096212744348a870b72154c82b84e890d312c42598a890a8a1b641a4485782c606dc8128319082e29fc6098a8285af01f48418397076a35140a381d703be17ac16b83c510ae2d445ad8a0316aa01b42a68fac90af056443487051f5229d43e48d471f7a3f745f642d7828e075c0ef85eb05ae2d745a8875902b640cc40342d7832a056483c88570e0a0b5c5fb875920f921a60a385eb0b4615b44348d4710ae3f7450e508380fa420c54684112111422e3ee8830a1134034548876f0f0a1c6c547508591824132841c39700fa42141da9082a10f01ac0bf5083828e17ac03e908700fa0f14246908302b61e145fa5085872e01f41da9084a10f2fcc0ad88070e0a401a842c48d2106056c4118bf6a107051c2f5880721031c143b74f7d8b7e1a542744bfb97f6308c7b48fdc97f7075c5ab8f7d17f625547b383189efb1d64204876a90af05640ca85a3028e17ac7be856d10d221bc6a387df10ae06d283fc8750fa90b5e0ac8195028e17ac6ba88070f921f2c3828d470f563ea418c81ab18020ff416b5079828e17ac83c8a27100e13e63e587590e0a1eac27c507d88221da283dc04b018141e66ba8a1ca0ef03ac29646f38d5a0c2c13f439780fa41dc0ef81d713e62b5c52e8afd0ab6168c7df8b01072e0ed457943979a8a2be403681590be61c9c1cb89550cf619fc3e481d91a8e21c41ad902509662bc457d85450dba1bca83bc07d15fe0f14806906ca0eb352c3bf873511b233a2839c53f0de141c65488785151d41be04d827ea0db2c043c28b02a0d3)))) (q (q (ReplayFast.packedGroup 6 0x1af445388ab109e1ebc60e80ad012237aa6d0cf0b1c1200ec04880ac8f5339043d48e4e912322446e38da1007e370a6e3c037007638d214dcdc721520a6c14e8de0a153371c6eb82a72151371e15482ab053e37526ddcdc723a636ec15690a8a3a70a8c8e94dc79db2371c1508ee48f5339446f68da505b2024415287a8a3db394c70f85671c9147ae395839ea3d31abc13e45d3868e44bc376457b882a2e7228ac57b0a2a21ca2e8c00d0e760a0c357877a81c71b7407141bb837606e42bf85810ba2174c29088e10ee9172e44285caa3cf1d943bd51e58992127a8f1cbed17b505d62ac81748d631ac413f51c98f0a47228f0cbe523bf051c54351c9a01a2faa7d9c1470c591c4e38981ae8b9706ec0dc85790b95084e42f8d47042515de3f391c90dbe15dc28f4f679f663d9a204c40910a547462ce91d0a2bf044c8af407b8b8201ea8b8c6b122e11e9e14a87a68b9b14cc2e64a1f886e06640658535143e42ac66151d78b4a14dc06591d6a3bb13dc35951db8e3215ba8ecc52f0a09430e29a8f7f2185475e2598cc29eff14d47bf51d58a96141246ac5350196169445a84b3110a330c42f88d4a3a70a946df4bcd80da2f3228cc4ef0d7e146230cc6190e11194632885009eff217c6a380cb037606e42bf8f7e8d171a443458632a0a3157c82845418a961402071c0e30a8214a627a85288f8b1f1442851d18bce15a28e7c4f50a7e14128e6c33906760762811c5f72045419e27a9066a397213444d42138196084c2bf851ea01f0664807453b89ea14ec7b8509384ce0bc2661c7e71a8e1b7c44290930a350dee6618b9f19a90bc60dc82f106f61f9a2e5c5cb0bfd114639d84510f0147263f38d470dbe221428e503589ea14fc81a500f8192403a8e3c12b02521bd28e2c40300f9417e3ac905ea387051c2b651c1814a069a1a9c0bd082a0d4a8dfc82f07c146f65e28785179146ee1498e6ca37300cc3218202a36f0aac7434c2b884630aa8dac83b10010686038821082a305440d042bb868a0aea7d9c42b1f6546ce1a886db2363154437847638e421d8a8d7c23321a146b60618f78a3573e4c44551a98d7e0d2465751a786b20b1221cc163087240b4107903c86a7081c1a982c4a34b10cc6224f6982b23da40da437380b200aa15dc275057506860d083728c33186445d51a38aa214228d0c537022130ae2138c2a8c1f0dac30780aea33f066450f519d815206b28cdc06101d9466642688b0a32f1b1441d87f68f071b6c3c14b9b973621ba8cacae5067627d287ec43d21f9258639e8960a327414c66e4fc1866e043222dc73b08b63f028c8c75922ba11ac3be518f8e3e1c54319518d8b1e1dea3b1c5b10ec51e0e39d84650f050fa636c8545072e0fa42ba518b8e761dea8c4c42b084631fa8c3c351063d461621384231861460e13584a0a3034604644842b1945460620e8437197d45fe038817ca2fb081411340b98c4e18bc39f80b8a2f702648bc416582ca00aa8bcc05901d940a6814810ea2ef026407651758442088c0328204a2e701ac69f517181460a0a8b7c059010545b632982b7223d3fd60ac8ff4a2d71cec3c045878b0e17928b4c6dd01c614a28b3c4330ae54596064832d021945861a78490a1af017404350d384ce0f827d9c423083a318a7b3d0d721a62de2108c41d02b215cc7b382109e7711947d94f399db22a247884f139e263c8479d83d91e813c4e79c8f1d07a63c4a79cc3db07aa3ce205cc4990abe1662059c0b3017200aa1b9c37322c1458e30e86230d3545860b28142a1a71074869515f80b2010c043515d8eb21b6c3bd407b82d201ec0c8515b88ba40925d2c45d1749456620f84191635455e0b884630391434e20c841f16e13f862d78fe0980f109486943e58bce0f92544c28715112a062708a8092ab16bc4aa44f38bd2301a24ac49509e545562088b9c9a570924695509b8cea426a609c1d31825400e22c9002840307ac10041cf82ce073a2b8c5b10ae136662de8d9897f7075c5fd4fed8ebe102c80a41cf839e3fb2841c19f0bf6420a8a9c19f038525ae20d841912d545462d883a0a29f178c3b5513d8aae44f28a6c6990dd9452e00c8027018245262a8913ea28f058c4bf4d4d83f64264154909e87db0fb42f240898d36022433f80711a99451685382bc943f10dc50f51438a7e44fa8a0c52f227f125c24d8500a27b125c24c807f0b8213aa89cc549227126ce4d9878b0f1227824d9c9af0f0a26ca89dc4970936141a89cc49b093240d289bc4150edd3df624b84991ef944d62f38edb2099421684281b6a267125c857513188be3032465c5a311951aa633486a90c6542c604f86ad216144be36b86d10c6544b64d989a70f0a26ba895ccbb196e1e1465c512987961e145c05127991a32243c28c8a912f225c68d4d258cde090c327820b0022089268bc27b04fa004c68b4d238c0e18ca44bc8971a460a4c6994897851e0aa4692481580ae20520f6c1ed112d41860fe82029a5704948304d1d8c4609fa3b6cd2b1a3a1db283cd0790d053476151829b1a3934ae6998d29053e346a68bc61d04151db62eb8d2b0eda0aa468b5125813609ea891cad50f122b42890c64f223f012c105511d823e0c04079511b874e44663378222a22f1be41b551158f122c0a889c5d70ecd44463c58b00a21f1e245ea510d8c96) (q (ReplayFast.packedGroup 6 0x19bc6808cff015a120c1da90f9044e004400d805100c201941898e83003a103c1c283771d1639f409f800f1b5603042a88138803b395c241866f076a089c00e8477072604c434d43939cfe3904712861f0c960e4c743837505520f447fb888e826339fc68080ad19fe120c72b866f076a089c03283131d0600242cc80611be243e46aa82230b6616e426a903b1d0a0404098837d1cfa12446f88315060e112474488131cd2144c1ec8a36826338947458567149e29443c2849108aa294a056c4830cd602b41d78227002204c4120c64f071244dc1054131815a1f1424183af0e92162c2cb8191079e0904098841109210b563fa85672305090633583af069e088a056c7490b2e162c2418e211cae398c05681911aa200c43728e650d3e1ba41208e5f05aa130471e8643074a122c3bb8e5a874b190c1e78395074a39643bb80af027e396c3f683850fa647bc73344c19f460e041bc82b7055e396c72c8da70f4e395216ac2851f4638f432182a91cb6122c1e78395074a0e1472c8e67027e47bc12cd0f10d6909067308d510c82053e262849f023709ac45586b4815b120c72b8e21015a0b5437284830cd61d2472b8e631cca1a7c0128e5d058e0c1472f803f015a190403487230cf61ba41a38e6104b21dcc71e811b1ffe076445188a7048221f442788030d92127c60e88cd0a6613043a28a2482370aac1498da7029e3952056c7490cd60c1472f8e6301f2046c0928da70dca0d640568259055638f216ace2105aa1b9473242d58e9219ac1828e5f1cc6190401f82d50e9219ac1828e5f1cc6122c72d87791c7a0d5c12c47798c8200fc3bbc2a90df50b561b082851cc61a7c35c88a7109e127c60e84bd221a399a098c7490cd6165c2c5848305aa06443e283051c7a388472b8e5f007a121432480250262046c1b086e5050a399473186fb815e182634f82168263162c2cb848305aa06443e28e57004a12141d5803b0ef204c2012c30106060092241c25d049a395a16ac3ab0e9219ac1e784850906395c37d911b08aa1cfa098c7490cd609843e283051cae0b5409281310a110b56012826105aa12141b08597075600ec3bb83d7882a1daa182c4df1f1d0b561d587490cd6098437884e50d36187c32581af0e7d01fe86d820280771824239402584c21d243e283ab004a120c1e7818703120e041c2837702e600ec25e84e509be0b54182807f007e0f5c7278e531c8619047e843d7807e124c762864911223b0474b8e771cc63afc6fe86f9027e015c33286a5012a0f5a448c649007e22447358fd11cf52246324803f1f5a1ea203fce1f008201fa16ac2f50de101fe6f48e211c460b54718403b80fe00941d5874904c2120c1bb838507020f3c0c4818702e61f1433591630d363e3c6dc861f0c6a1cfc3b8845f0076010c159831f068e03023d4c293111d0f8e01f8e6b212a39ea182ce491d5e37e47168e5f1ce200f416ac29305a900ee163803b1b6239247578e2d1d62397c155888f0d3e19948cb403b912200ec6cf8db680772244163803b05ea0c141f18fd11d8239ec6ff8e531cce0aac16a43e39c4622dc71843059d2e36f47358e431cb20b546f9403b91223e1c01d80fd1bd237cc84a8dfe80ff09843a487c50756009424183cf030e06241c0838506ee05cc163866b01f201fc1a891630d363e3c18f863507c60acc01dc8911f0e1ea46d68e531b6e00ec18247a99b5a22446cf83050076387c7e88e4280770a74116803b1cc50c163d48203053a0c126d6cdb11c9237e47588e5f053a199411688149b3f367c7e88dac9f0f3a0c7458e7d1fa238926dcc01b0026021a541ce7f045a396a380c01b0026020a012c3ab0e92098401283cf090a1c02012c02507561f143a4866b04c2061c54191630d36187c327864b0e7e117c1c98375003a008c00a808706a20b14140831e9507137c27280250a1121568888afe85ab190c05787ed1f561a8416a44e7a132427c15682971b7100961d5874904c2009438083cf030e139c27286f08e030eac3a4866b04c211543788a8309ca187c34d44e780860eac3a4866b04c21a6c30f864f0c961cfc22f86f1024e0e4c043801d06e900961d5874904c2121427383cf030e0d1c09280430cd6096437d873f08be1ddc8ee8025010e1a6c00e864b2149009637d80250d16009c06046fb8df61c041c947c5875e43e2273c125029f010c7c340a7831e139c045400f8ace07ac322849323e202bc053800f10aa3072053c0a70f8a053a8f8c7f504d630720a6c13f029947be37c8368a3a7191c01e8202a39319bc3a583af062542b604a862b01aa1edc4064f8f8c9a1a6a2aac5551f1d407e0ed901e9f2316b47c8405980b241f208ec11d0336070a06dc169039a036c0e150a985263d927e8c13f0ace1be40a68fd10e1d1f163e284a2a12b159c37c88c8829704fc0a54f0b813e0a0a71ac1950b4e17a484a410d8f860432704c09f04f536ee72282871cd90a6e14d8dba845308a4856816f0395380639090069bd701f40ee82d71b8f16c44a34dc3834a053a6d0cbe723922fa23d8c6af05011ebe29790848163006c11240ad80760e241c083870162370c783403b8c8200ec3d8869f0d72229c4558f9f0f5e02b404880af1c011ec632087b11b4102c6320803b01621ec67dd87b0816302b40588091034a37aa6e1c6410076) (ReplayFast.packedGroup 6 0xc6112805100ba0bd401883e307260fc40f88def1cde0bb473c41f1827e07c43d487ed0fa60d941b482690c2e1e321f8cded1c8e0b8471f439387e209bc6f68e47072639421f8cdef1cde0e4c73c42f59a9e354c69f826e84b304c4337864b0dca0e9c3c086250d36204c37482f3044a017412c8d5b1ac235741f88d3c84b319bc112806700360e9c3c083ad072a192c34d8813097a00c41f1825909b6115417a8ced07e2344222ac3ad2392176c82d43e39c963ae43218777070a3a7a12cc78104b23aa475883f11bf109660188641093e213c43382591bda3944080826d8a2614e212cc26b0fea212c3e9813f111e0d9414283d104f5023e09c81310c4a19bc09f81f104b2344c7298dff1a2a0f64189803d0c863acc24986e91d7609b46b18053098a127c425826b0fa61e343fa808f012a223c73d828505e609ec11183d1072a2282136c66f21f201741d38225058e0bcc1364259827204c4312866f027e18fc22a8223044a446c1ca83ad003601748f78825104e1f4c1358fb90fda09641f1888f050a09fc34e86b487c733e467a8d4f062600c48f684a31c91096637c813f06c60f8c3d48ded1c8e0b8412c43e399fa33ec18983e31ce1115637c81310c4a04fc16382fb05e609641378cfb19fa19bc1ec83131ce200f484a43d98b1a0eb400e426f8f521a8414987ed1f56196413780951bed09666f68e471c7e1a841ec41318cde1d043a5874f074a0b1c17d82f304da04c41ca800921fe019412c426d9ca63ab473d87a904da1962098c13f0df204c48f74259827e0bd425086f9026211541ed82591c7d04c631f81308943344c68a8598874b1d3c3a5866f044608941d68067074a444c2cc43a58bb61d9a17acd0b1a12166209cc2f522363aac88d83a5027219bc11186250d3637f437286e9102645ac75f8eb707e30bb41c9c51307250bd61d282f505f60bcc17f83f087a7082c1e98e9a88ab0dac1b286f9072a344c68a801c87a70f4c1ed8e6c87e304fc1b18e4f1d463aac7898e771d7e00f41478f5310123e7c410860e874b1894337813f0c6a19343258eaf1d82393c6fe86f9074a0b1c17d82f305fe3aac73b8ebf0d4a0f6604a83db04e63f3c1b543a58ace00fc09f8223044a0e5402e91ef1abe20943e9826b0f321fb4250814d00e2474a17ac48b0c4a19bc6fe81390d361b943748fb510263afc75b851305ea446c755878105da0e4e3b98c4c85eb0bec42b8eab0ee60abe66c8cb50f16335a09ccd0f1a1a19bc09c42599cf633f467d90d9003a22ec1ca87d323dd0906731800f090602b41208e5b04b20e1473342598906003c05680931c7a1b94732869f0c860abc3fb8fb90d6e0a1415582931b4e096472a42af812638f437286430f52223c72a82850556369c12cc6f91cca1a7c09f82af07a209641b542b59f721ad2157c09b0f62416a120c0931c7a00f43728e650296398a0d2c2a9111d052e32187768127052c0d28e21012609020d2c1a504820de471341a592ce052c0d28e2307b218946f480951c621b9437486a1052e38cc717827105ca144c7b6880f0c1620ec36341a58296024e1d2809282970e0472d866f0c4a259c372814b1a4a088c11282b7056a0d6402e8daf1bea39b47528d5901f6446c8b58e9b05c21dcc516414b858e0d1c7d1912107020e4a049c64f012619bc34d86e902963e8c890850882971b944b386250cde0ff41b18285056e0d641a38223044a446c1ca805d00f60fc410588a102961e540d2880b1b3636a43158db48297052c52f420b87a60f64737414b960e27dc8b98ae6812704fc32782f508aa052c1ca88a1104a1e543cc880b04160a1415b82af1b4e395473180930d4209c2105c64f04163e8c8908389005a397c6d38e670ace370a22ac13f0c9e0d5c1058fa322420e240168e5f1b4e399c3228567034a1be47e9414b85ea04fc1e781730712399c37c836b104a1e6422a82b71b4e00dc0d2814a88ab082c7d1802d1cbe159c0a643a5827e1d043a5874f07760e0482c83a508aa399c37c84c10e1222ec3e9836b05eb0f441e983d91cba395417a82af1a2d130630686450982397a22ac66f003a176c3b443a59cb6341c337801c87273a747518e6d116e36ba120c2410e9e0e4c1dd864f0cde089c008820b21ba0de4681801c8483193c12083791cb219bc113822300220d1c105424184820e4e1bc8e588483193c337862512ce0eb41d383a30d3639ac7478d051a0637cc74b84bd0dca1ba417086a106263a647498e910ee6144c01f86410d92466424f400f815a120c7128e57001e09041d183931cf909063378227002209021c9c64f0cde0e4c34d84bd1a0233fc1ca83ad06263a0c01f813f07123a2c8f786450ace460c41243938cde340467f81398e9e0eec00e400f9cae19bc6808cff1c4a02b42418e41001e1d043a5874f1d16191c00e8395074639f409f86f923de04c6413879d0e110076004822700ca1662007ce251c8200f472b866f1a0233fc0568483001e007411383cf00ca05cc03d83130d363a0c31a864b1d163a1c2b381311cfa0ddc73f82a9111e1fcc3fb8fc71f723f9c387413186c63e1a00ec66f1a0233fc1ca83ad07460c4c73e8e83003a3a2c325869b097a3a1c324813f007a127c425826b0fa622ac1b486150d690076324813f0ace1be43c791ee801f3894720803d1cae))) (q (q (ReplayFast.packedGroup 6 0xa3c2458361058e33f4461801b013a02643808ba71bde06140c3818f064a228444f8e5522fa08141d785990976137a192c6e509b2003c2cc820d004b009419244df858e19ec26f8e55113f08c432f8057217d137e17f86ea84bf097c26f8db88fe7006c06047a5808607ee6dc80c080e70a7c1498e6903f601cc45b80330c861e9437286e91cf239cc34f814e8f4b22840fd8073116e132411e80330c86127c13588ab113e1a1430886b480e70a3c14f82930f4a01cc0b98e6911e222cc245838511b6474c3f687f30fa63f1c1bb8e6b027e47bc1ca90d90e820f3c12e8743114127a609f911691e30e0c14747a587061e92039c293055636a414f8e690c860134019828500e6080a3d2c23d045e003c73a40738fea1e94478807301f201347e184ff1bde040473948f180a637bc1d8c099076122de45b8e4890d321a46d78da9052e36ca477ce3f1c9e0a5c72248db9cf60a4c76048c399f60a4c68648b79d5e0a4c73848b39bb2388a450ce7505263af2147c28f055246ea147ce77051e3a8a306c65f0c19224672383011bd918e631c87430d01223e1288fa290d321a473b82951d4521a615682991cd909c613886431aee42a2433c0e511852176800848090b70ffc869484785fa466a413d10f17b12096209876a9027037c8ab480b83d2079c0b38f849007108c5aa462d8bd6051c20e84010c591f5e036853302151f1633e85988f6b10743f083188f5312cc299851e86e31d6c1b84683865a1a0a3d3c405065612023cec14720951e5638c87668f1f10d41b247798bd6470a3bbc847238506a62f5814703511d3e2f885eb0ab6065c2a3875720fd1d2603688448e231f740d646fb819210fc0dc411d82ce073442d811d20311b3e44681ac8d0702a4088466b89021c1c6be465980da4682328c0df22b5191e6a187d88c3f10d436187570ee9185e2df84ec8c2b18ec8f2460f9e363c0416e8e188c1b085443f86828c1706540658f688b9f11846b745b78e421dba1fdc1f903ee0fea26bc4d70b6e2dac20d8b5e8b6f10642108b6082d305a446d44d7883a30aa25dc4d700be12ea29ccbe70a723e6453f453997ce14e47df8be88a73020429c84771bd514e603e878717d614e45ee85b38816208a29ccaf100fa35145f0878717d60fa45f184b30bde16bc0cb853917b61c9c0ad85611b8e2f922b0c55b0a8e1f7c42e453980fa1e1c5f587590b5e05cc39d800b1a962d3c3e884170b62478226dc129022a070a262c4c515422a2478644c59daa3b941468ece89831b3c7b844a1839a1f5a241c1bf2239115612690fe830706340c1859888930b4c36343f782ce07448a943e3896616bc42e879f1f210e961078efa8727114c8b04369842e29041b48a4f082209a21bac43322ce22cc1b2436986d2294c10b900d14810da610b8a410f0a0f145284365832e100c869426f833e09ba10bc217149e23c447787890f16294c3898a50842f085c504824184820202189c58b0d7e2fe210bcfbf14a21e1c529821714720bd62308c0d05ab162c4a342179f7e29443c38a53202227a44fd8401032e085c51082af882a208a137c45d1eed09b6033822484d315343b5876f10d2177c3284259819e0bc2125c75f081a1daa120c47703623e640f042179a8a29242d6878714a6419447f83e9145628bc526841b0656099c0ad87270bde12cc240883d105a21c42e783e083e31f847b5419182e2052e0e28b47039504c613f8449050102b620091c481270c243378c1a811f1914120407b8c9a12ba018c4c5093d003e24180ad001e024c018808f0262052c337826903e243e411190ff05f60bcc17f806500f61a6c7c786e910ae0d3c31a864b079e06442db824b042e391c6a78e4923da392c3b984c51991085e01e86fb05520a4c73683771cd502be10b80ae8497394473c8d611d863ac475c8293098a092a0f8c26903e2189433783a3075a34147218df30dd20c4c01e86431d263a4412c8225003601746ab84c50202127c135884f0fea219c44787a904da0a1473586f31d31096617982ff04b109a60f886250cde1d2c3a783a505e60bfc889801d0746390c6f982599cd63a6414990fa829704c40478e59012638f43728e6502960ddc72d414b807a052a125c643007a0b544474131811e024c0988e628483159c1668fc90e2104e62b382cd1f921c32098c13103e2343c09c41f18cde158c2b085db0bba340c1d1824b04460dd4179837707ed04e63a7866f003a0e8c74b41318c4a19bc7278e971a1a343c6fe803d07460f6487c822321fe1ba41898d5f058e0bcc17f80511d6e3abc73b8ebf06fa13140808649012a144c76080d50f6a0b32047c0931c3e389c71083a3011e38c2018c483015a003c04980311c3e388471886251bd233bc678866f07b2190c098822500ba019c6a4859900661d3c37483131c5e38b42628101093e213c433826d0dca38ca098c08f074e38ac32182c705e60bfc7118e33052619644078fb91ffd023e3128de90cde43e411190ff1a920b1c17982ff00a2388c71986e9052638bc0808513215900c624180ad001e024c120866f027204c4047864b0d3600c411190ff00f70d3c03d83ce806304c4337864b0d363ed4372862510261ba41ca83a70f02096401882c7069e07c46f68e471ca2392c3b98513055d07c601e864304de39e43bb83851cd9) (ReplayFast.packedGroup 6 0x5366ba8d930a8d00960b480251ade0f040a64169878201f41e48baa829f2fd43c28bf6804b0f04012403d832a2a1a012c3c9007a01f40a783c7076e00943c38169058e05ec0c7905d08da2fdc820870517d9063e82e8a9082f70b1c0bd818f1b8e2a2a0c7c07d082e371c6a2894917e2308c608821710460ccc5ab83fd10b905a603e8025058e05a40bdc46b0b6611ca0b4c78714ba2c0c5798dc71a8a0fa44a4872702b62bf457c8afb13e6156c2f783e2804b01f420b8bf5151e009458040758a5e33aa012c025066628942ac8f73184225244018b5a804b056c0b48c211ee601d424088411f9a009203ac40117fe1d7c03a416982b62fb453a87050f961eac2a3904117fd053e1e4814d80fa41745d541398e4206ba06ac481115a4132068c06d1f220ccc0669028807b0f2401e853917d217f43c58da100f900f601e841707820f1c1db807d175611a422f80d1184a2a3c5ad8bff1afa351c1a586db110a2c0481f8bde81a31e2c5468bf316b22ff48ae85af0332162c57f8a87100605148048c1e807b0f0403e83c7007a03445478b5b08ba2ffc6a28dc7129230546108a2500da211458040d180fa1e1c6e380d100e7419403940d196ba308c22e8c01007f351460b8a911292289c0368845160500f61db83c7078201f40d8803d0f0e00fc2378a9117ee3fb46118803160500fe0d883c7078201ca01ec3c7078201f4547803f18521d6422f8bff007a01d680a83830ec501ce8ae80458b161f4201fc3b717ea0f1c54781b1078201f43b8846f1fda30844018b00807b30843168b00804b15642a98a251f223052007c2ff2199001601f804505320a3414b803d050a00144778e9d111e39fa002c381001e39046d28e49000a13fc7254005804a013467c8cf5000a353c12d818500e638f402e8d2b010e063c2698599075e45f2039c25b09160d840a6804d030a1a8403a889900e612f40fd40738cbe01ca03acded00ae197c04a82c71f6e3eac43e821904e601d48748e5080eb0f4436d83031c8e0724603842f08322e0a002c025009a18dc350800504a5019e32d868511323edc16f81ec800b01a4061809500a6040400240258c6e1a8407c8125022a04b46a78ded1c9602540298005800a394417285131ec604e406a40059a9e37b426580251c7a091c029809519e633dc67c8cf505fe19d48778225072a0ebc1d183ad074e019c7218e4707e216641ed859b04e620244068821113a1e8c3db80d501a214440d980730c2619741b68871000a04fc3e4817b00e901ce31c83851ca5009632f82370d0a21fc6b9400f8d4200941c08e411b4a3934245825d0dd2392c1c283831ca6003c02a807301f204546f6809505ba1b9472886650a260354363813990761ee2039c63f0d420d843728e510cca01cc458811b91061ad2039c2c70d8e1b142898773112100fe022828d007a01cc01f811b070200d432086a11c823934374814f1c95046e01f8073008a0a64146803d050a00961c08cf519f239046d28d4f1c9a122c12d8043024a06140538361029a046c045808700ba00940b4411b87060c9201fc073008a0a64146803d050a00fc25e84c909860e047208da51a9e046c12d87a4823704940968d5c807f01cc022828d007a00fc1c08e40807f01cc1c0803e811f08dc047409d874e43ba01fc03d008a0a646d2809d1c7a190408d82c705f60bfc7238e510272127c01a803f1a9e387c0c38d2a82731a84055c0ab1095046e022803d0532369432086a1027204946a780350236185209cc28500e604e42458360815721f4055409d807a197c12281ef1a9e08dc04e41ef848a197c01e80450532369409c867b00e619041428125008605346f680c10e0207bc0c38e1e83df015c04a820d092607bc24f884b1f6e1e346b9813f06ee3a52129cfc31bd9091601e80450532369409c8285005a00d401f8d4f1c3e049406081870e0104e6022803d027200d4122825304b6353a129c251048b0a3472082551aa904e6022828d007a04e432f824504a200f409c865f04a5091672082451cad094e1238e3c829b010c0928fc2827308ac32086851136213424f404b80960ec204ec09d1136213430a409d8c821a12039c045051a0a5c01e88ef1cfe0944039408f8cbe132432090bd03d901ce01e88ef10d2011414b828d1cfe1904142912122da3a8475383871c5200fc1bc8e8d0df201cc25e8743027101ce3a186f9007e159c32080730e1a132445f8d590f3204940a68173011501ce01f808e808b00f41428e3f008a12f40398e7104a621a473682a31cd2094404e83871c45094e01e83811c7d027601f82cc80e700f471f82851f4609440394045807a38fc1298251007a38fc14280451cea448404e4045807a38fc1c380451aa600f471f82851f4639c4264803504a6388c04e82cd9f4639c4320916d1cf6159c16688511f8e1c3c37c83791cd5094e01e80731c7d011601e8e3f008a01ce73482a3070239b2022c03d1c7e0a14022825300e602761c0886880e704940fd403d850a0a3c461829f0c860a4c1558cfd1cd236a40398d5300860494245825b06c20b1c0c2809d010e022c8af805100be01740c3818f0b323954459803d004a2284118865f20c2085226cc7ef040500963728024813b010c7348125050a0274060418580b60614041409d897a39a412d8125050a)) (q (ReplayFast.packedGroup 6 0x27420ebc30308be18e44a083c308be18e4181890f03ae0ed44c041d78c72117c0448303125a40344f084110d96075c0e989d911ee17a429a8ff30d911b2e395815b072625cc30f88df105610ec364c3c1129d169e29a853111ee44f44dd448b8bd22ea222fc6c90b96122c48589290606022424b80190936009c8a488f52276030489f854108261dbc29789b900da1c8422f89cc89174524181848b201a1b2a245c70d0d920c0c04487850e461c3c2f485a70a6a17fc4438f810ca240344b489d5091644da391c5350e1e194480689690e231c8489b470fa01a244a386c3030f0a403449746cb8f0a23e2364c3c306051b1e3c289388d5f0a3c01243038606125c24d85408d231e1c4ee4615892e1c848a845cd80da1bda181c5cb060516ae20d885a87d7154405e850886070fac31c8089060616ac3c587871372277483288ff125225ac4b884010f16452447a85330666033424088430f823fe489d45ab93b226ec2d28531125a10040cb85e90bfe221c3d5861503590c0e1f5863901120c0c32e80890c720fac181878b229223d2181c3030f161e1c4dc893913ba1d642d584b30a6610740cc80cb03722194391873b228e1732181c9d9128226ec29a841d060519768a488f687d70fac8a488ec87d718e41f585cb225913a624b849909d10fae1f585cb134d13a62dc855309d10fae31c89af011214d42d3865d123a065c2ff88870f56208c89d83fd07d519762f4891c8ca3065c2f48bdf0152100c76d420b9d36082c747463f83a6204a273c0251a9a139a2aec55d1f9518e62bd8627a29644ea30cc57b00491856052913a8c2745045ef41698eb217e41e881688b7f125c85789cc8b771d7c2dd4089924602244d085bf120a125c2e589c10b521e243c585e9139227148579141137e3d640a3888711121eac7e68f5f1406262c00689768b97153489f45bf8b7e3e644e045bf8b7e0f2c4e245bf81121e2c4d045bb8bf6067c828408981121d7c2df89050b9626fc30987050b7627042fa90511246067c7f589348c273ea404445cb9fda02222dfd00d13920f144e28d990f0a2702044c5bb138217d404489c917f615c63ac816881130f144e285bb1382366448285af076a25dc014898b0032189c31080210862248c2b8803d126a075c45c8fb502aa26d41e08089129916ee1e289c5201a1e144e4428f851e23ba2b8c497028a051c2b889be8b6b176c2eb85988b671a7c28ec6430d6e3e8485a410d821a17fa288c403233913ce62b841b1945137e36486110d951216534876a88af3fc41d084970c65053e0a7844f83ae02020a7c4870896114c22b83c509be0f0c0a743218e2220c20a7c411078a112c227845308ae14741908b11090a0f047eb8bb709e6053c2d991368643144424283c10ede1c1439083890b6616d41908b0b09e62f92190c32109e6478a2dacbad15ca2fb45d945b3871214e615e90a70d5e416a28ecc31090a2a5c58683c1176a3f5c2798539226e1c143908bed189d14463c28a98834744cc2da81a289e7100c73f8e451b7622bc54144df96a230e21a6c0a50ca90c863c28b0e846735941198ec6803b074c2fd80df0ca23644609834d09be17740ce858d0b2e0074311867505020c8226fc1d301be19446c8834d06360c8c0ce8f6081d703ac83343718e2a0dc2261c7790f3a191430c448b8e0a1de2239c5e10a0111a60b38ba488bf051c2f585ab109241143a1877683ab17ac2d687ad0f3905d60ea817487e315645f743db88ce45aa1d6c0cb0a6612cc0ac8f751f210db62f58ba881a314cc0ad80d085ef0bdc70441b7832a13cc26881b6864b02ec03d43038196475c7bf85ca859b056c21d42739f42080212ac34b0de1094e2f481950aba40b2122c0350c29086634886f4842f21747c841d9836a22140c7c5790bfd00960a7818f004a07641e68153122a245c38941d9831e053c0ec874b035d076610c8025029e063c10b872f03b21c6c1e283bb0ea2054c57c8af315fe29742da807115fa179c6c7895d0a622bea10cc14f031e1cbc2df8a10842f2fbc26686e30b761cbc508418f829e3efc0c741fb832a168c8ef418f831e00940a98aff031e009403e8153222907be2d481b382b640da0d1d0af0e32428c398418f878a053a0bdc1a31b99053e0bd814f031e05ec0a7900d0365072611190ef0e722fe20d9d06d15fd068e11190ed0442189c0088f8282d3009c01481a320a1053e012817b02a610440a781690b6e307a0b4c02502a605a48068e01184505a601281530f0a3804610414f804a05ec0a98169082206cc806814f21022fb20d9c17b004a054c80681b2829f053c5f941b3878641c4546417b810241740bd418f90aa01f20bdc1b302f6442403e417b831e05ec0ee8afe836700940a983c302f5063e0c785fd20e22eac1e1807c831f00940b48173079e05ee23b8e0105ad05a61da8169004a076403e81530f161e1c57f8b031a8a003479d83e911fe2be457a853915f62b5c19780cf0342297480f883313e505a601283b502a62c02087c5a900d60cc429a80cd021e1eec3e0885f11161472012c3b7004900fe2f58fb2804b0f1c1e48025078201f482e8dc702d21e1c5fb8c2316062a440ad85eb028e200c4038b5d0e0a00fc8208c0082d300941e0807d1b8e2fd45478c210b46416c3af8bff1602051c2a38d931405) (ReplayFast.packedGroup 6 0x128625084090502026c5118654900727448c747c78a4e463a250c4130ede0e2425047b983ee0a9438147b78f0a2de23d6cf9718f11e8e8f4876a8a4f1bc433486f4888f1264293801886df111c1b7479d8f0a2b32241cb910f0a2e3a152c6dd003244ba150c68d02ed0a562ef84b902ed0a3614a828d05420a2c24142a1851a3c741508dd2851b0a8c152828d1b9d149e2a48526850f001414e82871d0d0a760028e76850f0a1c72741dd8f3a0774727829d1b651e7672091b71b55028613d8e090142070a3ccc437007d008e3ab8199086e3fbc7de401580460054060478d967a1e1459d47798f0a2c323bbc265237d1d8e37886f50cd205da03dc04d00f51b2e36e907287ab1e1451e43d382b216a421f420b84160f4c36583d51cd51d0e3b2908c836b12748e8418f8f761f046a3888b031e06d214cc88d08790a4614887431da20a646e0474385560a4c6e842919bca3bac1488f208e6316b442c8fcd181503c604f80f08e4718f411e8f508e270e9c1104115822a41f2387c0051b6639dc1488e4e8e1b3e8c27344e1950213842ce85a315a112ae2ef84aa8d970f4c74646c99f86004483e464d8e0a232a301c6030d61189e3138d6a8743193432583a08d8f3dec358c5e91169189e3138f008d2315540f0468585ba0b94782465d857a13140124657864e120231cc82d1079189e11e8ec68a7b14f427a8f9d12b502be32180ae8c2f0c24704461585b20cfa0ffc2cf03fd184e20a80248c0b176c8c645bda3961a122b1c2070049046608c916e8abf0b4c8d7407780a603fc03b43738086157c2b1809906e5161e2c2858689070a246f04295852a120c6e582971ba9120e15682991e190a566eb8f11052a3cb21d5c4830b7a06fc08f84890a8a079a1d4c3a9075616d22dec1bf023e12242de81e68c07230480745cb8f0e33222dec1bf0912047c01445bb8052079a2dcc46b231611c21f7c8e308d50fb610081df1e8909261f783ec801f092400744d39bc63b9c1558f4e897712dc26984bb0a01169e31b865b114a3e6c34243d98b2e0f622bec2e5215914562be85148af3128c82f43f180820fc22bbc02f21bd15c62d78a028abb168c3ce455389461c4a018c6410061117e32190a8862b192422f409d862a027227dc11322f513e62d18778898313ec26040a784c2029a275c24d2235028e05186b089d344e400c44a3a2860062196c333065a01f2250c0bd234d11a621590fc88bf0104251445b91c21ea2228c54b10d9113e29d86d509ea3de443d85050952129c7e18177104910fe2f4855c887b10148ce442f80863f0a206c29b058a00921fbc0430136049c06043f388fa3fa21f8c6491f5a0802007c05d001d0c5e18b90ba83bf190c7a841dd853e0a946d241c79c1209ec0ce81c683b3190c85a41d1862243120e7cffb0b2e1f1a0b4c97912f61e243c58c7b0e2631e2044c5930c2d009e0678427037100660448027003205a4125807c82d3102400c4089850a189a013c5cb004d00a630185750b7a0782013c029004e1e2c34840278032009c014800d20721e2c494897f12e246140ca8f551a8e20f43d38963081a208a00cc027036200a40b48019130e02244c985f50f0e15c44cd408982d200644c3878b00510066013802902d2022400c8993229223ac48c80cb0a6a076471a86bf02c625d422887851335006669d8019004e05a40448d99131223ac1d68900804f05a40ee81df039e264c013844f130d009e0138169039e077c4c9802903ba074448c89010bf6126c2af86150eb2002c4c785e512ea17ac0a381931aea13e45f641d18f0e266a0e7c5bb03b902e62cb8c0e804f07742fd80290e82059c0e88027039e16f432b80b8839f009c0ee81d1039e077c0148691134d009e0ee81d102ce009c010846109423e1483280f083a307740ef8169132616f40e8860502d2266c0148d990f0e261a0efc1df03b90c0e393815b10e1084e4059024829711840cf91310b2e052a0efc02902d2126c2af878b03be420c4c341df80521e140b485bb201a266a0eec0290b9624e43638945201a1e2c49940198b72125c00c849900423ed4274855309d6077c0ee808283770fc423b81e11f1900a60dd802883af092c01240ef887a1cac1f98fdc805300a40b4899315c603ba0ddcfbf01dd021606786c3087e15dc0dd402981de45240148019004e44ec12580c0805345240b48085131200a448c40858a963df2014c8eb0bfa00640148021097a075c1e58901226602140f4806d02aa263c0a38d4883af075c1e6890083af17a445a88891f9a01b48998d95131d03be8a485cb02d2265c07785bb128103be47b80ef121e276404485350196056449681951d6a2f7a077c169132e0224013802103ae03bc2e58941042610240f3421393b224b42f488f70a6a032c6fd821311aa152c4dd421391ee14d4065892d03b21afc0ca85790afe058c66189810372116c3b989e083b317a40ca8535019615dc10981d883af05a44cb80270042075c4ec81d107ee11a407841d782d2265c0b3819f004e00840eb89e108c2072c81c80f083af05a44cb81cf0f1226ba0b4c45f060618e404481d7085e243c496816913c23ef46a388850c26172c4ec4169836205a2217cd9913b2169c2178981202e278449685e920a627442ce8a1f0cb910be6cc89d9033210bc0b1908520a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac66a42bf8f5a01cc15f82d5882a09a215fc787193e25241b48d45199201b40128339011a120c6a28cc912920da42a680eb11623352046c40116ae106442e40738f5a074c03982be808b02340229190811b0b5404642bf83a632e455987ad19761c9415f851103a62df43ab8fbd086e1fac47287750d7e22ce2a6906b00510afe15f88b30f592146012834708c605c42fa8371082a1dac8a788d90bb6071442881769167074c6a28ca7156625241b4806d0a9a03ac65788b18a66000c1db808a857f074c3d68cb91a8a329c559894906d2319c15f8511a03a321a15fcb570f3e23443e4889519761c942f885af057e1d5c3ba86bf0a220094456c347226e415c376451196ae1f2c3d587c90b5e050c2e2830301d61442428c5d30a4e180433647ad83a61eb442887ad03a644aa3d6d06503a61eb4450d12b10a3200c412c78710d23372401ccdb0f12337a3d6c1d30db646cc1b487ad20723cec401813b02d21e2c5c68c9b080208443da806b00da0c9c5e7914d1989200e4018aca827704ec66d47ad83a61ea609d8cb68f3b0cec73f478d819a1ea239bc197080206b2377d021034d1a6620280248d231a447da467f8f0e2b3a305c78719b914462598cae89071e1c63d416982d231da0c7d1650192063a227c54922d10e4e2ef85e107e908660d990690599074e1e181d3010210241e2813b15962cec4e689cb03a613842418cc50a960a5c1b4844f19a214445e7806b0c162e342fd839306ae104c412914f0432149c2ed85df0e6d0e4e64d802508220e4c3d18155189d18e63ec8fcd210d144634c835b211d120e09d8c9b03a612f414b848319a213d429f807b0a0a0d3c1ab9125189e0554012448382760da42708cdb0822420424141d38812123413481d287df032c259853310c9074e246813b1936272c4e68acb07de2e340e9900d06d233743b7876b0e0a0a546688511198a16b4241915519b5144609d848d139627343b5829519a21d6c3ae85df06d22cec2a5868b0a0a423c1a783570912313c01286c9086a03342018e12852b14fc43d90a30529120e8068cdd0e4a120a22dc61f0d86033422d448387822f3c33f8f951ff90fbe0d8829703c50fae1d68cd480f71bd4280807b0a090dee0d3902b022104ee027813a85af18e442d413b9142403459f85fd22aa1e32023c55106b202f40e6813b030e011a103c0bf04120b12023c55106b20fac0e68d7b008d04de19c8298821f41940ce404f821e081c09b4047808e013a09bd05d079621a2023c13b026e011c0e886ee857f10c420c8cba840f0f0c087404f809e0afa0aac2670539050e0cb8510821f043c428814302aa1b6c10391b322ba208c26683690b2640d420a80250ca214d4669878b195d055643482070af61c6c01287670bbe0b5c1b486510a5e14dc29a85010a0a013400a8fc302aa419c1bd8789195d0b5e44c86950649050e087885121120d3c1f783d109460a5c365915508221dbc3b5914f0eba120c229838b07120df40a1802505ae0a2640982888287128c074c2c5057a02fc05b81f70cfa050c074448386d217f424181e30922105c1e9852f0a6a26f43e343efa2aa1e72087c10f07de21422f2c78718a50fbe1e883b507760fba2c7c55107d602f41ac8c05008e04ea1b3c41b086a32ea103cab3040e1e2c3d68acc821f21441e8810f06ce0fbe434819d13461e2c4e7419d904610540d787150e3e1d642fc84a30af24234674858f200a0fbc27b91dd0bca067413d4803959a1e2c55943678f9a0d9a3d6c9070aa50d9e0b483d10bfa11b438d857b0ece009405687530bbe47a41b381e9000a0a747558267083230fa1b3c1970bd2195405281ad0faa20b41908c3f0f12314a190c42d06c905a60b48c66840f2b3c3c48ab2821f21441e2900d052e1e743d684110ed61d743a9876f0e2a236425183690bd2056c1038c5313a605dc1b38cc90a961a2c22785270dd633541ad86bf021e2f4a103c1970bd20f443c28431139e31444018207004a100c054832106c9081e1ab840f0a4e081c2978ff317a11e763ce8ace91432ca43c48b3f124a1e2c2a98b3c913b154403c46fb919e1bea192c5510caa0c94280452d8a5a0062434c89d0f1221a244eccb90f0a32ea44cc351180908662a58218912305642138fca911f02d4827488b98a609bc611487f98a209bc610486d8e5a1662434ccbb0f16337a42ac0a9034d2146428885510d24074643878b193921a6571898d0aa6327a42ac851082210244118c9e90a31e243c28851190e2b8c65c48518812455464e40b981723fea425c7070f4d0ab61eb8024855302a408442a7854e0aa477182ad1b890aa615482ab1bbd0a9e6f38eed054e3d2a207c40f228914ae22e86dd0a55209e4058826909321243c5878918b1212662b878718a920ce3c4878b13bd20868de8bc690171e2c3c38bd689430a2415e8024852f0d7c14b841309423f5c15e429788220a5a292c033098b015432f8fa6888f126c2234297852e0d7c60242a38932126c2928018852f12841af880b10420094144c4c510660a5c14482a31da50a5e76c82971d9520ce2628aa105523ce2410c25722410a3614680249027026c3d8876a901b026c140480b8ede0d7c012838905350b5e23b849107120a6c16b44a1a00e0d7c250861d0c461ab437886ed0aae20261e0874b0d35) (q (ReplayFast.packedGroup 6 0x2b2444280fd026903562f586cf01aa02948ec431d863a1e241f5c3bb07d50fbe382900a87d7168c2f5871b07921d9c3b785df07fa0fac6318bbb0ad6259424e854118dd0c7618e83bb07790fae0a38bed02b635d438281bf0f961d9c24e87ab0bbe470428343bd88ee15ec1e48f5d02a60ef462f8bb9083e151c19a888c877b35d40a684251f9a0fac5df431d9946065c200814d119631fc382873312b20ef418e43eb908204821f4c74b0edd0f8e214841f186d03862a480e10a510f3e613833517ad0e5e2f581368283199c0a0436b908a01ac5e64367828e35d46c9832c86a70d4c56941fb83f611ec0ca85eb03561f647e687f886a72e543168ca2811b02342a3426d8b32081413641418df2168c2f885eb0ab6130c384875511761dd43e986a306d6050443c432d8d322154012419188c6064218ecca315a633344b28bd681eb1cac2f88fdd02c603d2189c32b04b10bd60ca8f5b09a210f2108cf5b08461f8206dd137229e036c1ac841506fa0e241c5881f057a0b140fb80b28277084409d840685ab463c3b742bf832e0a62156cc55065e0f1c5ea42a9a26e0092108c765057d06fe2f58a75100a157205cc0b903d2047c0df41bd8bd606f20dfcc0f08c2165c7c241bd834e1cdc0a38aaa83432b8c8c8413b8db20062090c33509010346853865c811b106c44640739f42117a022c159032a051c2f586470355009e82e8027159a01cc0228c51011a2e3c21389d1139e074c66f88030fa240742388c9d08021d5c1ba8c21082a1dac46c8e9b02ee078430083590a4d009e0468073008a074c0688a6d152a06543c38acf0f162b2c1f487591a8a2b0c3e88abb004e033c2c584b30fce0fbc3bd88650dbe0da435f852f0a42406c2778655025201ea068c08d00e6011406881210f16313c5c687591122109c6a3883d0f4e0ab2090c0d1037a01ca068c073011a011482e85e501a21e1c5c8824b1122109c425802481a30b543c38c9f172235148b382110b96351c0d0806d107a2f4c1b487a706a6308a046c073008a074c04680d1159a314409d812105ea337a090c949049635141b48c21065a331c20285ad00da0c72068c08d00e603440df878705ea2b3a068c08d033e01cc02281d301a20aa43b2846107f61e2c05c800d181e27340f485970e863e1408f81210dea1a4c1e742a9808a01cc04680d1037b074c41240d185ea25241258d4506d200942f287871992144421087a720022d5a046c073008a02345668c9d027631440de8cdf07d2334c47f89491a8a31e41b480d1198d06f6628875712920da4199826908361004240883d105a0d9420a8c20811b01cc0228367011a2a9c54a81bd037f1e2c56541bd883610041f48ac3129235141b48abb066603342598533090220f442f89470626147a046c1d3008a01cc1b381bf011a01cc3c589cb03a601140ce408d86ce0fa447f89491a8a0da40468c9518ba0aa4647408d92920da46a2875911fe0fa404089470b16352c5fc81bd0d7e161c277808d136e0672046c3330802106c24088411f9a20f442f808d1f2231c42bf80cd0a4106fe039804506ce30d40df878b189d06fe1f48c4b0bde23fc4a48d45185e0da4623815b0e4e02345ab81bf07c61f2c07e85c50f561cda1b3c5e506ce1e2c305436792920da416a826906ce1e1c64f436786660ff4240883f0f5620f44168787082a308c1b283038b92050a16ac41b0852327a039c04503a632e4039901d03a630fc64382d520ba32ea16ac1d315662df48b387eb11ca1f8c41784330e4a1e143ab87750c3e32dc1b286bf195e01f41cb854503c20d64378407383a601cc3d442bf881641d2039c073008a074c61f8cb915660fa465788ff1a8a25246338ca706d20aa606681bf8bde16bc5ab853309661f2442f8595060501ce0e9912b008a074c61f8cb9156601cc0cf8d4512921d7c1258ca706d201b40df87bf1f9a2d5c8018c66837f01f40df8683019a14bc65785750b0a408a0dfc07d065a0aa2039c1d3197630fc643836703a61c9403982d500f901ce3ab8365105e23742a689470c3e1dd42c491a8808b1eb40398f3b2072074c022407380e61eb40e981bf057e2b346a287d1198e166c80e8b8f19be10ac0ac8fcb1a8e20f464e83eb0802195a1f5ccdf171e10ac1f58b8f02b23f2c3f28fcd02fa01c41db8bd087d732742008cdf0eae2e3c21581591f961f8c417819507c209943f2882b18f211bc8f585d901dd0afe039867f037e074c15f81e106d201cc3d68d45072e1e1c5c883eb19910afe039867f0f5a06fc03982bf0906407464f44839722351466489d313aa0d442ac81d303422f4c134807b0906177c1bf8766890715642ba858b1a8a0d444598c0500f6149c36886930bbe463c69142bf8f0e01ca0dfc0730f5a0b1c15f8acd19be35144a48cc706d216b403681bf193a21fc2028339063b0c748018c78863b056c2128828837f25241b48acd1a8a331c03685ad13a2273c20f81bf18f2118c18e833910a10c761b48acd198e01b42a680eb19a614cc7998d8b0696022a0dfc757083e10040cb872b02b605f43e48fcd202620b444a884123d60f843ba8481041a099435f8327063e0c740df8080857f01cc33f80730f5a25241b48d45058e1e1c664806d057e222c054833909061efc7e68b570a23400c63d448382120444061852f0a66) (ReplayFast.packedGroup 6 0x11dc6b7846702d221ac64d81bf02ae313a0dfc33310d6313a0bac003037a173c014411d82ea000c08e81bf08ee0b34177c3bb02d10b363c482cd07962b2a166c78902b610943958ae31936065c20087570e3644dc1e48025179e048441e9013105a225416691eb07c21dd4627820d04ca1afc06f91868577101430c42ad8b52280a104c4791306068a0f0c4791332068e1c181a2823b000c0ba811d005206fe38c847907061dba08ec175023906f63af879482af133435f8d6f082e1d6402783d7004a099c3d3883d10220bbc107813387922f3a08ec553007e013c4e540d59946315c1338c26807f11e438c875920a900a60278cdc800700fc7cc811d007e11dc001854d0051000e0f0815701aa40745558757080200fc08e8a71032a000c54c81bf0be217ac2b2855b04d21054012836510621f7443b81330379055e08e81fb02ae000c08e80d503f62d9c0f085a3028e06fc2f5824b0ebe1a64012832b0ece1c142408b9b0ad9078608e80d520ba2e5c0fd8ad4823b00fc08e901d055a404406a8003041200fc2f5856504d20ff417a81e113da2aac54c87570736184a0f0c03f128e166c6a2854d0006035415d8a3b1872324464b833303c10bd613489470b1235142a6887b09ea3e2c4ad853d095a01ec15c8fc2857717ac1a942ad807e404408e82ac83c301b40a384b30a6607541bd849d014a142208ec949007d000e01f8f99007e11dc08e800303c20202001d01d057617c408e803f01aa17ac2b2855b0a9a03ac4a38d450b3609a41a689ed15562b1c0cb8757082a000c012834b02860bd403d434d807e35142f5834d06a715ac3a780d9893a03621a6c14707fa035451d8c91192e10540368533004a425c19c837a85770474156c0d520ba2b5452c905d203a0354652803f1a8a0aea08ed01d007e25240ab82ad01aa07ec486890f155610043ab803f1a8a40744a482ad0be2035406d83510ab217ac2b2855b023a30140528325037a0bd6277907e82af0ab406a893f127629c45bb814d0e9e107c3ab81970802151c3ea882d07c21a9c46583df0df21f6440e88950bd6168c2b586450be21c2426188bb0e521f4c3ba91ef0cc6055c2b042bb8e92333a156c0d520ba329456a862d172d0826214841f1871000e53d80f9157e022c299806f000503662778500807f03643c4803e840f150c26084b9231d00fe06a803f08023284202824b184900fe06c8789007d06fe214842b16cd050620f842b16ed036e0ca819716ed00fe06d80d501b205045c9842b007e081a0a0d05d01aa036c8018ca1028221240df820787722b420a0c0d501b6400c65083b901aa065c23b8140837f036420f8757032e03542a388cb0faa1c14416913706ca30920a0cad10322232c2f1903281b703643c480d901aa31f4212905d0bd611dc06d8a55203a05045c9846f03ce0bd474d84151849050606c80d5203a32840cb8c7d02822b4482e847701b629542128167041210548a781bf109211b415681cb1e4a0d545ea90ed074906fe06a89d7226e1c5438f82a5068e1bc44ec85d3082a036421285eb0aca1dac103854b0bbe05dc542868d0a0e2f5405281be8413065c06a8a55084a17ac09b8c2481b7036406a8c7d0be217ac2ad901d1942065c3ab80db17263d6c3f187ab10e604d60d6813389de0d3206dc0d901aa40746508c7d02822b4482e8477084a27640e6816701b63094099884908da0284848413393ae276444e40db882a036a06cc0d520ba04cc06c83b9026906d63b3875306c904d682e80d501b204d4652819708ee2b542a3862d11961eac5cb8705107e44dc614817b18b2106c3d3417b8322178c3b3413581b2417406a9003172e01141dc8ad481b3417406a813301aa417406c8a59190233842ce89df13c217ac80e8ca5032e10641cb8c29082a1dac89b85df052a1c1466c85350bfe44d444380a51f0206d428340d9a0ba035406c813387fa10044298ca481b3417406a8c8119c216744ef89e10bd640746528197083203645cb8f5b02c61f8c6a3843f0f5620f429781ad014a04cc62c8fdb17b20d7408e41338a5e277c4f08351023b195407ec5270bbe13dc06ed18f0ecd036606a905d190232940a68ad5032e277c4f08477039a0f1c5ec80d918b211b40bd40d9839a01e406f83510a5e047409991348167037406c80b304120aea06ac3cb01fa417423b8ae301aa0d4c824878902690d4e82e80fd15c6035423b904907760ef206ac47707d62ab453981970802107482483530e360352288cf5b09a31c1c09043bd8f120ef20fdc14703f503f61e580fc8907109420f8c5e88bf0a9424d9077003110f61558dae873b0d54012439b832e050c845885a86770cec199833917d50cee513832b14590c7663f8bd7041e315a14cc3c9004a473414c40fd9f7e03f20a0c14d028106fe19d86ce828317c42d1855b17da056c6ba872b084a06fc3e487cb1f9a21c42498645202622547c091eb073a05041cd40fda0ba407407e878906390fee2f1875b0386235c2c685970ea10c7607e831d026b2aa438d87670bbe107c20081970bd615ec1e48a8d14f20cd43678299014a19544f540fd863a2ab40cb840115a61c6c23b876701aa178c20d84191536064455140d5922624442f585650ece177c3ad88d701aa0c9c602908f00f61bb44f78ac10a5e14fc35f88b5226a))) (q (q (ReplayFast.packedGroup 6 0x3f405c8285011a407406a82091946315c0b387a7036a20fc2e487ab0286295c0e680a1053903f613280b90772075c05c80fd055e009207ec167011a11dc613846d1946082420083d7082a0f1c2f1831d039643b477d40f198fe25f409d40b980061e1c132808d01e22b4c8d9808d017229bc3ac819501fa2a3408f8a970e7600348c5832b084e363c55486bf158a099c12c40b980061e1c046811d04ca02e40468ad320ca023448481a0817305ec202808d04ca11dc56980b902961d942308a9f033e0f4454b8229065610840ab417b81fa0092078c1b704ca05ec078808d01fa2b4c54689eb14de1cec19c81951b1e00348ae8ac515522fe454b80cf083a1afc849417b81e2023408ec26511fe2b4a078c0f104ca03f40468a8d13d62a7c53784050239047e07e808d151a2a7c54b8a6f080a0cac10840f184ca03c4046906515a503c6132808d01fa11dc5698a8d13d62a7c54b84210f4e03c441f8aa90f560c0c0da40fd80061e1c04680030f160abc569408d80061e1c6e38029011a05ec80f802703f605fc0bd901f037a05ec6e3808d203e11dc0d887d10b12156480d80250aaa128c82e80b5122203f408f41bba36201ec29386d10bbe037208fcaad036206ec23b8471153609ec133832b1e1e047c7c58e0d019e2b2207ec89906a203f419241bd882a1564157876b06b244dc48989110eba1f1a0bfc40b05dd05ee120808d836e41740bf8dc70052023480d81db004e252423b8a7302f605344b28b71076e2d320bfd05d011a252480e8b78811b41747cc901d1b8e00a4013808d147a27bc0a68a331a8a292c4b283b714350236046901d0602009434c8dc70052009c2f58d4502fe065c0a187d50fb2217c42c81bd028e0d9c2e6836b076e31ba0decdc70006351456082f50a9a2b2425985331ffa29f41a5807b0a321bc20bfcdc70052009c5568147065a364c0de408d9f3240746e38029004e0c0434c833b011a35140bf408d947a28b404689ee82ff0cec34c80251b8e00a401382bf028e0cb43ec87ab1f9a20fc0bf81bd090201b420d8c48857f17ac54d8aad08360afa180c41505df371c134413b88c204ea0dec1bd155904760ca833902390b5e25a84ba826719942244079837e01e205ac0b502650076229801c859b16441ec42c9852e234a0dfc499037d0aee0198722855b044c21742998bd61572018c03500610a2e0e98b2884fb150c26042658f16000a014c7410051084e36986cd0db200643194067846e019a00ec63f003908261f184f283e318f444f41e1973e0e442b741bd894a324a0ddcaad083a29ca0dbc787000505ee3488b868047058c7f18f5a8007008c014800302f63e64013417b9b8e008a0a0c6cb0602419a09fc6c30f1904ce2a88fa48047008c82980290006013c66d4023805206ec89181b70f1200a40bd81bd036e050406d847703ca06ec0018027172632846be84010eae1f8c01187ab105e0f841328721226e00940028ea31d563b042378133072a22ec3e991ef027e069c71880a5071a1c3a0dbc1bd02f606ec0018029004e33845cb8ca50bd205646be841d08021f8c1e981b70f5614bc0a28737173e0294667853112b633620bdc1bb005205ec89141b5832e0b5c3d3417b800600a4013847703763fb43909137004a05ec3c489b3106632940f0884908361e9c41e882d03690786075856f19b2333c298865103c229620bdc0030052009c23b81bb0e4244dc0128ff11fda27644eb8ca102f6212413e876702aa177c0f486550252073a0bdc02903763384001802708ee3fb4650841f0e4244dc012840503e2295419c820902f631f2104c02914aa000c013815b090221047e680491f22332a0f8c0290006009c4eb89d90e4207861a881cf8aa21d9c2558527181106fe310862f08bd06f6001802902d33fb401340f183d20b1c3b28461033e084c0e78ffb02d208a436c816f1cba03c41648e6e837700a400181a38272009a0d0c477033905d6388802482d3118405c8e8082af3c9477b838507020ddc1c1820f1e6e3b5c7918e3b13d211fc8e941098932126c2964029805204241e581ba82671be4385411d884607c2084c02902120eec829847703ca11e423b857b07923fb408e815308de3d9c20283831d3504260018029077611dc2bd83c902a6013c084411d8e5e0682084c405171a31dc5e784230a2100a67df8028807f0c2c3704029823a000c01481330f120f2c0ab803f021211e41dd81450906317c2008168821311dc177403f88ee07a40ab8425007e04242008479028a05a61e4857b004a473405486ef0901042623c8991034500fe212871b0b7e326c4e58acb080215ec1e48c1f239a2f3c054812100d6210c3e08109007e1d9a0abc36911e6068c23c41338052047400183cb037a04cc23b81e9106a1e2463b4133837a11dc0f483690f12055c62782bb06662b2c0ad8425090220f4809843b0265055e212845d04de307c202840b1d3500a608e800302ea00a201fc0c307f500a60149053007e055c0b481bf077608220dfc03f0bd207842bd81970802106414c41698bd200fc23c8145147a27bc7af87d91f9a0ab41dd8a3282af00fc23c81451946295c56991db199a01b42d68157077631fa0abc401032e106450186f70f921f2c7e685c9105a1eac42083e1034e1204145857b184d00a60148369009e) (ReplayFast.packedGroup 6 0x3b9476f869f0c821ae44518fb91f6e206c2af80d907e63b1c70281a31db90546142865d081a026c01983ed0fda1fdc3f78fb71f72205c2af80d907e6054437f8d2f1a663c0c7a081a383420c24124808d8382023201ac4c900690686184919a83270934049417f9e9e0a7c773416d8cca0b1c18690d10596368a06ec0250cba05b47a7855f05a60374400869d107609fc26f830d0ee6368a0b6c29f1dce1a7c06e415382a63b1a0b4c12b1d45055e708829f1c35054e77a829f1e05053601983ed0fee3ee40a880ff1e4e3cb40a68f2e82a3385470e8e1b029b19247ff4145808604940c2413785f21ab409b413b8b7a091209bc2b120dd04ce1e6808a824f040c1688815067e3f1435d40fd80ba093c07e411f831207a203bc21500023d4201ac0350c7601dc28190ca81fb010c093910681bb157c8da813281b303fc30a40b3961202cc58e40d581aa456459184251625035658e8b2f08622c5205cc0d501722c1c20c8b0481ab2c74584842d162902e620d8421162502ce133807c814327ac0378abc811b0af48a291711fbd00f651185010a0a0134257861d056500a60b880a08047156c14c80d90ba9002e751843d1c89000e059869904ca008c00581590166023423b803d00061d6439d8025001a1df420b84651f96351c41e87a712de0672001c00b0166008c0018173011a00a423b8787004a07ec4ed89dd004e407465191811afa351c390883d09020c9c0a8403d811a008c0b9800b005202e40fd802701aa00f439080dd12fa047a06ec00b01723d6c3f28fcd02a500f63ac808d004605cc23b800b0362079400185af09ae11ac01e8e9b0efa05141c2816c81ab008c0b98029001607ec0b440b9800602343c3901d026e03f462b400b84ca03543ac80b90f060234005893701aa02e4011817300522dbc06e8b75029a009c390811f8eb2457438e858b0e721cd422b40dd811a002c06a8771023e02e206ac2650016035205cc2650172002c001808d08ee24dc3c38b95001a067205cc00b000602343c58b65203a03f2005c0b3004605cc0468003005211dc05c878b0f0e0094202813b02e2118c0c881930bc6002c4ed89dd02fe009c46587051fe21da40ab80dc82ff0dc439090150e3a3fc431981578e7a08741d9413b8172419409bc0b3004a101400187870f16008c0b9808d0052276c4ee8c7f203a328c0a68419004e1c8409b834b027612040a8c339039e295a09dc0030f1602343c38023203a328c0b98029029a009c39089dd13b621047e6856f039e33345ab8a56826f02cc012840500061e1c3c58023011a0f3c405848110823f344aa80710ade333205cc0b30046000c0b9808d00521e2c3c38025026e400c47f88490412328c3d380b9107e1d4c3d58547027504de001878b011a11dc80e80fd12de067409b40fd81660094001878b011a05440ab80fd0836317a0abc08d08ee1e9c4208fcd02a625f40ce4153804605cc0148d7503450546059802500061e1c3c5802302e602340148ca318fe02e40a687530277009c3908766826f02340db8c5681ab023409d40b9883606d2059c265004605cc01480b303f602e2059c0b306e2105409b808d000624dc3c38b9511b21d6406a414b9d4a0b7c736413b836e2e5209bc2650166400c47f802302e6023400180290f0e44dc65187050e421004078c1971196009a06ac213231502ce001878b004602cc0db8197080205cc046802901aa31fc09c91370c9a009a06ac023016605cc014814d01731c4401340b38046000c0b9808d00521e2c3c380b30eb2105480a802703f644dc3828bed18be03c45b740b380061e1c3c5808d0496328a011c26500061e1c01183c70171008e011813b080a11dc15781528047035409d840508020ff409b80b9011a000c4ed89dd14ae328c613875f02a2052c05983b904ea0d1463f84b12312055c011820d06c60c7c1fc8fe502f71c7c38a82a48297000c04680b901aa06540a583c717ad055e046800318fe12c40b1903d1eb5052e62b83b918fe12c421c40d58276101406a808d172a0abc5ac413b82760ee405c413ba0ba04ec05c808d000631fc258918902c63d6c10887e5110220ac1cf91930b420f1c5eb83cf046a409c89b413b811a03545ca8137141646cc05c83c7011a03545b78b65084211dc5a4832f041e072480e846b16ea3bdc20383591d9a3bcc5ac413781720234001901d026e04ec2008f5d1946414c64d85a10296055c1dc8c5e82af000c3938f5b0fca220436d88ac829702344c881a0827702e41dc905d026e407406a808d08ee03e40f380b908de460463f8e9b042210541e383ce826f407406a808d01722dd409d813707722dba09bc19708020354046847701f2079c05c841920a62e342f5813716b210541e38b49068e1e7209dc08d01aa2dd4200847701f2079c05c8b6506660ee45ba8b65083611dc2358e9b1d020f1c20a8360823f40e45ca40d580061e1c13280b901aa047c832808d0276295c4ed89dd113904ee1dc8405011a31fc8c985eb0276328c0cb8419026d04ee0cf845d0ebe102c879411f84ca035405c811f004a0ee4832808d0006276c4ee8ca30962105489b919311b21c1438a85a10bd6174c33d8745118e1eac7c087370ad2029424e8faf07ad047e137802481ab099406a411d842a46d436240fd8832108461b40d5a0ba)) (q (ReplayFast.packedGroup 6 0x211a124c2e905c63bc2120c69f0d6e22943218ee2847f3b9c1758e04847737241558ec68473378c1758d9c846b0b0c27342339dc20aac6ee40538c4a19bc8738e1b1b0e014c28981010af908a61148f051de20b94703422984521a1416f8e1c84533c7c1758e0a844f3b7c1498f1684233c641498ee081a33b1c1498ef0806b0344108803501a235143b585df0dc63dcc03d421d8ace074a068cb9d01a1077e2438e7e837b08bc6bc40d19fae077c06881db006a197476a821d0dae1b7436d830b003206f477a8231090a3caa10ec035042b214c0ec41df8782076c01a81eb0d9a1b64369818b83be1dba068c18b01a208462a686f483171dbc38d818a841b435457441fd961a2c443c48b0883171dbc0ed803503161b3436c86d303bd062e3b781db006a05ec0c541df8032463a0c5c1eb052e44140ef818b066206f20c5c3c103d506060c581810b3107ae88081b5836a1e2c3c48b44836b2d043c38b4281a3076c06881b50069076e0f981f70cb906d636e80190da219a416a40d181a200d40da8b9d052e2874334876f0d3635140ed81eb0d9a13a40fe832f1236463a0fecaed15d21e2c57541eb837a0cbc88041db961e2c243c58b0c836b076c12b803501a2103405e90a081a303448068a1d006a19a43b781b50e3607aa0fdc1f70d5a218a0f5c69b1a8a44140de833103bf2c3c3bc8b10837b2bb48708aee836b0f04068c0350dc606f434b8823006a1dbc8a781b503be17d42ba85850ed61aac3af838901a1077e88083331091076e12b865c83b3197435680d0838307cc39687f106f2181a0dec1bd232a0ccc19789f0837b2c24574833113f106d64ff8a010f0e27e20d1cc430f0a31020d0c1a1045a08d477141a19d8e08ec780416d909243d20afc3110a45055e2fd87c482a319f40e54041808237d201fc6ad0cea00fa095c9b313ba269c3c389d8823b199408e4117813e0682081ca1914361e1450b40fd9e0e3bf42b38e36818b0b0414640359fae00d2049c1071d3d01fe26485a6808303fc6ac4035806a08ac020807f01fa031477a909d1e561bc42728093011503f603f80410197068c20640c580fe01742068043008200d411580830127062473f407f80821034049803500823b5406282851e5e19746bc822f1dea08f479581171e4a1dcc1158d290cde0b34693840d01361bc403f80c0818b0104797865d1daa00d46bc822f1dea08f479581171e4a1dcc0198f2d0d3e190c20680250d7202f445386f1109e13fc793849f00de0312049ce7f02561bc203fc01121fe0ebc8b584d5140201bc59a4041808206d48d8804102fe197401a808d02da045c6d18773045619bc1428329066e103404d80c100fe28040088f3b044d010601a840d0082024c37886ed018f009420680bd04561394045815102ad024e07e86ec8083009420680bd006a08ac32e808d02da024c0208ee71aca381407f81171dba1dcc062c4071401010611580930cf607ac11c8d871b12338c6a0869f0c861ae408182d9022e228c45388ab1f7214bc27f8d7f106e21f4427881b1b021dcc23e83150926010426f86c50682127c06380c5019619842cf8797088a057c26741b78246391207ec0fd0de105460c48a82820708ac04982391a82360c16c81030a26045c6bf877308fa137c0a8834082db05b46b2823f1dc505b611d82391b0902361198239045a35aa01ac035011a35e40b681b58de20a1420683f70cb9068e0918e7e82db1bc4206808d1e5a3cbc34f8ed50c8613fc35c82731e4d0236378840d09fe02347a78ee702fe3d1c3218201029b3eec3fb408d881a00d432e808d050a05341fb8d64829b0a14206865d053e0fdc6c3408d881a13f427f80350cba026c01280bd029a346c68c8ee51aca3b7c34f86410d72228c7dc8fb710360fcc76e8249011a38148648ec701fa1bb2046c30d011a45e20a6c0350235000637f88a3114e3edc7cf820103be3bf400082d3218d046e20684ff02da1bb42a580fd0346046c0a686430dfe182445182011f6e432470a41a384c2457a0b6cd871b0209cc37f41699aca0a7c6c34157831239120a8c83b1035053670d8f45219207f4100411b9ad6139472d82610312254208bc30709d503761b98ce4806b1bc401a8ed51e5a3cbc34f864323720ad43fb407f98321dfc5884035881a13f427f807f022e009406e817f02363b8c76f80351c09046e14f81571e9600d47a24117881a13f427f8285017a03647a68ee71e8e13241f8407f881a13f427f814d004a05fc06e807f1dca3b7c702869f0c8203fc08b8ec70abe046c3fd41178aa2068a03fc025081a13fc019829f02ae3d14324811700fe3c0a08bc40d004a0a7c0b480ff03450376012817f0eda14bc32e840d0136045c0da8d191dca054434f8ec702da037428586c8836b00940bf876d0cba103404d8033053e34bc6988d2d1e8a19240a88f030abe03743fd850b109a127c25f84c70d92157c3ff883905a6030c012840d01360c340b68da30d3a13c4360847d05021ff41e88861088611040b183990f35054630b90b70342067c7ef414d881a13f427f865d01360a1405e80d91e9e3b9c32181d90fda1fdc3f78fb71f72205c35d86b90d3a064c7828151029a068e12689f0832734d469b8055042a07fc1638f4304920a0a0a8c1930cb90366142865d081a026c0a88d1b1a32) (ReplayFast.packedGroup 6 0x24c853844d0205029e02a80c7014e00940bf81191b450366206865d0136076c06080d90cd2046a091c0330c8642d434387ef020e205c0ff8f3c8237287407ec4a316a50366142840d0cba026c37884ff0a9613f48b180d91dce3d1c777851d216a18443f687ef1f6e205c0c940c580b600dc01881691b0e023432e80c50dc6360c0938d4108120742018cd79011a0a5c7968ed50c8600cc02a840d01fa013479381df1e4a046479786e31e5200c413587f50405046634f877305d2047207ecf2d1daa190c206865d01360304142814d2169032e0198342818f103432e809b0de2029c098854b22c503166b286f102363622053c0bf081902364118248806f016c05380c7011a00dc37a812f1cb500de046805b018e029c0ed81190c9e0e24065838706f23c1c0628dc91c6e3be42a880370df2149c37880fd0d5a0c148d18fd5092e07043194119881a3b1c0918a82811b016c0638ef51fae023207ecf071dfa03f446440cb817a4482063cfd700b6029c06380cb045a06dc20640cb9fae032a063c05b1fae06f2053cfd700b6046477a8153014e023406381a0814f016c690840d02323bd404680431d8e061468f81a1014e19b40ed818915050466151805b037a046422881328233016c206865d013606f402180c1050a0a8c0c2909d1a42046468c8ee3014e19b4063805b081a076c72281898312254c0c3c021011d04662068043030a42741168d271e56029c33683051e4e04642a5808b0d36061c32583a11c7208747984119881a010c0c28e7f090e062408c81e308e6072a151c05b05463bd4763808d023e2a0a151c05b037a0a8c0de811f1c890a8e116811f1cfd06f604681bd1da9028e0c181e880b7028c1ab834f00b61dac4298faf23d21c32051c76f0712208c16082a300b60b441a8835901461952168c05b05961ba416842cb9faa1daa160c76f0e360922156ca45148e1e1452142a380b609fe7eb823484e710244094259813607c660c876a80b7016c04d82b102971dac42987b080b7016c0a2d16d0edd016e151805b0dca05141ab8025027609cc16081f11046052a0f8c357004a09fc02b82e105ce0b6c25e81f082770ab47e1825905aa013409d414b80b61b9c0a28357004a0b2c3728897002e052c3b5914b0bb6177c14a808f0a021b243388673009a09cc06082d90e020604147414590462e740a242d184b2047c16f41458296016c37386e5049205b43b7914f04b20514021876b10a6176c2ef86fd0a02047c168915f00b245bc27d82d709ba1b5445e8f5707521cfa168c2d1038611c20a5c05b0dce0d1c36b86dd002e0064047cb530ed6428c818405b80b60d5c17a802480b70a8c02d40679882000c586405b8296023c1b082ef0dd20a14860854b00b5017e3ae86b280b71dbc38b871915ee019c02180870116128c3b5801f00b6017c2e185db0eba21b2177c14b07d21baa151c12906b21aba0a5c08f1046052a12fcbf9143a23f20a5c14b02d9023e1a38351002e0b1c012808f0dd2097c15186890d1e2d4a047c6eb0a9613fc11387a5011d097e411825e828305041a4859310ad097e1a380250dd20b2c1a881eb04921dac00185df0a0201341d880c120ce09cc12f82ef05aa144c0808a3e85f319d484d8225003600343814125824a010c86b42f5891e0a3a177cf051dce08bc6c442db8e821834099825883e30b8413f865f05ce1d04340889b110607c416d42c185820b420b2c6290ce216d402d816501050bae17082e7069e0d6c375853f09fe01fc1138273048a132413588ab05d608f416d42eb97622f2c0668a1485b73b9476786a10d690b06244828e82770b8413f822705ce197c264813a85273b9c1498f1e853b186c1124261853a3d3470c82ed1e7d080645188a71f563e7c08a82611d9e3c6c11e820084c3098415d8ee70c563812130cf4d0c56386208ac2611b1101fe030811480cf096403f80671e8a3d1c2d98d8080cf096410086490fee3ee416082db1e96132403342db84823d9478f408f85c209fc04780670992361a047c08f05a70b4c6b24227844e3d12168c2db05a1027633a86ad05f21b9c11590ef044a02741d1801b0e0600341c990b30dc10b9e31b863d1dc90b8613a8f4a859b09fc139860f059a0b7431e8d710202132c29242df9c8a396c1188ea085b70b7c70382db1c150b7e17382e11de10b6612c810302020b566b28d8705a70a4c6b842d19c263bec16e8f14859b3b3c76382dd1c090b2e1088f488543287415042c39e360b8c79f42c19b0e36244528d8480ff3b947738ee31aca01fc76f42bf975e2edc3c48bb4856b175c2ed8d2b21ca439c02e808702d6138c4b042b39e2a3b741498f408493209c410414b845209241d5814a853b0a7411e8d891a820bb46bf429d9dce38141768edc84f322bc110822304f2479c30d8f3484b30964313428d9c3636741558e0485033b747a082ab1bb508fe11082230036347211cc239047e0aac7a782eb1c35002e1d5800a84ff034478142759dc60a4c78d425984b208c411b8d6480cf3d3c7a58ee51e3a361c781863d00cd09ce70d826f9c0a0a4c70542658c7a08f483c82ba84c335c43158d4084b33b8c6c2822f1e01052e0a58e5a849309641248f0505b63c7a12ccf151e860b7c77d42578c0a17e48b587810b1645d2127d15f0a860162126d0ed07b6)))) (q (q (q (ReplayFast.packedGroup 6 0xa14000896705e600b48738038805b014c1ab8359005e002c00486eb050a00044b382f30c4619e433b821f0076010c009802d05062e640f38e451d4a1a7c0574043810e020c271816b0b6a1daa01dc053005e0ac400582850002259c01ccd391aca36246c2803900961fda01cc03900a60a1409e4009800200bc179800921da4394110822304f2339c6c48ce51a82019433b917500860bb46bf80a30075014e000802f05e600d401880330083154437540358cea02c43794033800200bc1798361047e453c019822500360dbc13d4033a29e188c1b78892806300bc00082f321c6006c0f8402f84fe00c403b8001048e00c40178f1d056e3b941428001068e00d43728675001e1b9c18b8f4b044a361c7a48e1b00a20aec019823d099604048854035868e0d5c15b8ee5050a34bc69980011e9e00d47a586eb0cb600dc6c38d2b024a439c872816b09c6081201bc23d04ca1d0412480930e76072201ac6e900a63d22017c011000200bc33a82ff044a090c1ad8040805f00c401b8025000200d41ad834f005e018201ac031006e000402a803480c30d6c375854b024a0bac6c34041806200dc000803505fe010201acf4b004a1bac7a784ff0a96089c01a8041848e0d8201acf1d0d4a0b1c1a582fb024a0acc01a8d86806f00040fa866f0dd200da018c00100320104018405584860512020c35b06be0d5c1a7802f008219d40088224805f00bc88f801b053901061ad86eb0a9604941ab802506be0bac16940318002091c01886e700020bfc33a81f5030e0892018c001048e0064375812d0002010417e806101320d8412790ed22ee093401781710062023404780551e9a08f4773408f8af6092202ac3a7058608f476782e31db900c600082fd00fe17dc60d81f501ba35c46c4820500860b8c018404382da1d343b7404180321bac096800100820adc1a3805500860ad43b540558dd6208c02a405780021c4c12b4055850a015c27f854b00aa023c7a68f1f1e8e18dc35082010d71023e34f809105ca38640478e0481233b3c78d808f847a147202ac055057e07f403780031879023602a82bf03fa05b40358003077e2a4a02bc1151b12203c025cfb90481010600c86eb025a000401284ff06c2152c16382fb024a051413a8293044e0acc16a869f006b02ac122401180221fca00cc0010cde07d408d400b80021894374866f03ea0424047400180020f0400580191fae103200cc019017a3f5c01a4037a296023a01ac00b006d00660208fd700161bb437a80010456197413183f7023e14fc00c8285006a000c0ed82150ed60b1c36b81770c6a39fc751833d1f8a1af2020c0010016128c0ed82a10ed500de020865c8017002c781800106aa009401b8251047500de0008355006e010604d814a806f00041aa802500163c0c12880d0801700041ae800a805f0adc83d400b811a00041aa804b014e002c7a5802f10a60bda017c2511c3637841aa802506b60d2c1158ee505ce00e412d8d8701f60154262823909961b9c7a4400b80020d54053804b005e09440054031806e35fa005d0b1004a08ac269825b001500be0258001011a09441aa802506b60d2c11582a705ce096c01880570dce08cc02084cb098a00cc0178dbe80af0a3402b82e709a608e434f811d0c1a1dc404840a7809600041288234809700041aa834b04b200041aa8025011a029c025813a814f00041ad834b011a08ac0628f4b1e3a386c32f805705ba35cc02a88011076029c3738f490202096c6c340a79e96197c3758f4f09fe1a943628f450ee218ec05340c58002023406286e704a20d54012835b069608ac137821104b60b4c166810100a903160008355004a0d6c1a5808d0456094411482e104de18dc02b8823014f1834048c74102d9023612e800080b703ec04881e903ce05cc0d8805b0aed01de0948ea280b7034c3d987a080ab28a400189f4808301046ee80fb1c2d010608281011b3900de1d58d58801700c402a811900160a02018cd65055634e2000cb9d00b60004376876f00620e2410a40318ede076c0bd4001800219a402d81db02350006000805b0de2139412f800100b61bc4272803704920a5c1e1808a80032e74000805b0dea15443b78031006e016c0ed8035011a01046b583891dea00d4001865d014e1ab407f8e070622102478540419fae016c01a81db006e00c43b7808d201a016c32e803503b600dc018876f011a103413982850002031437a80030206010403b80ff10a619740ec81d1058e38647d881ec80ef00d40018d871aca3614321865f090e3dbc19e88191f3e1e4c03b4041808212440af844b03a1031601a81db0ede02346bc8f2b07123cb431b840d0cba3b541398285029a0aea046c00312962e8412440318002016c3764001973a016c01b80311ad63bd400086e31dfe041c04640a79dea3c0c0a980cb1d8d023633486e303b6287405382970119029e474808e8003016c01b80310de23f5c7828f031dea10340a98ec709fe0002018c3e90061024e5fc8248811b09243b78715042500c67eb803700620a5c046403180b600dc018840d011a031405380c70dc63d2404981071e82040c16786db1425031e77280330de23d3c27f855f1e8a1fec32484d8814f197420680350006036405386e3012609cc80682850206048c0838ee0812719743568487061e) (ReplayFast.packedGroup 6 0x2bc3c2871b156d00e62a884a300f2104420a807d126229ac03d87d50fb220b440e8051009e1c8409c81cf0ece2e0c1a8875316c600e41b240a38ae62a7203cc0a300f2102c2088985005e0f2c06040798146065c03c80d3a0ba031e8298411082a01f401783fd009e0f2c00480a9226a14d429b801b017621ec7bc895f239d02ee65a8785196501e605181cd00ee414c208841500fa102c0178551007a055403c896d033a0f2c87a4079839a0d4403c81f3050d028e208840b0146261408780a30822102c05d803f005e07a455285a90bd2105464691270e360f241dd8bbd18b608647f98c330a5e034205dc4110816028c4c2802f0176030608791268177104420580a3130e2614058c71b0aa202d43b385e31faa1d6c05d88d70cfa136c60240a38146030405880c70197105420883fd019606bc09c870501e1032e2f4807d148e050c32885370fb214bc656881d00a2012465d40c78162030405180ab8aa201ec3ec881d00a202ac09c804e815715442518411082a01f4205802f136232ec39081cf0ece0d447ea91e921ea04a40aa407b832e17a41fe81ad00f6029439080aa8163030405185e907fa02c43ea87d90f5620b47e688871eb2031c1e4871b082206bc1dd8a47179207bc63640c78e36104420a807d094606bc1dd8767018e311463687530641030605185e90822105403e87850eae03040628a450286194429a87d5196620b4075878f188503163ab87850ee210444d5802f0256065c2f4841500fa17b420583fd0aa202d401188690e421d9c0e78fd50f620d4409481551885030605187710bd2104420a807d005e0ff406080b10fb21eac7e688871eb203140f485e91eb214bc38d84150196034625187670bbe3f542808017002a013407283fa81970f24208802f14520afc0f783bb18590316297871b0822031406f8447018f0d443b380e3113246c43ad86950d1e1aa44ce8531133d031638d840b0822128c4b683bb0ece11b47ea875b0176235c8e380d68163065c2f480b081831d5c0cb85e90f1e20c43ee80b18356410c03d40a38822102c48180a3021e2ae2051c5e90822105403e83fd0f0a1d5c55b871b0146279c0a187d50f5620b4443878f0d622a4c5578d69156214d41c1904d08f22aca051c7570bd202bc3ea87ab105a221c3c78a930fd22abc2d280a30bfd02be0cb81ad014a22a2055cfd50ecd029e2ad8147053221c425f8178814714c40718ab0813f1d642dc8406813b1d5c7de81990fc620bc2d540998b5e45fa049c9290006269a048cc6900062c5a047cae100062e0a046c1c71cdd022e20f8038810f1e144f6401d87820072041c41d09a21d82040c41d066a19aa03dc04f032e122a03bc3831af501966cb857080c30ce43da405d889e32ca02dc6db0a7e050202cce69224a345c0ee4057815214d489a40558d8e050a029c4f903a500ce642831918c900be7cc802f0a9e3dcc80d8d4520b6177c7ea8325238d00be7df802f091a0202018c15b0832085a017cd45128e153404085890b6216ec01784f510f6473c7c5807b009a039c15c80c0805f15344a385b10b1635141fe8031005e156c01985eb203a014c48189e7156e2abc5588aa50bde065c20a857900fa2ae40a1875700961f543ec8a9310ea21642778ffd00f60d2c53b4053828e014443787df06da069c0cb80a519063214284849d146a12cc036853303a9014614c84f9093a0fba019cb2513f22c9c299803280971c9422d403393f22984592804300da141403d8501014a0c9c02540319a8a000c0188b3313fe2cdc299800313fe29946a28051166500c600189470b1600c447d87870af2299a018c003128e162c01988e70af200c2019c003128e162c6a2803300aa014c490857880ab247c2bc40339a8a00cc3c380031672014e2998051882a01b42a680250672010c2828501014a012e24e81110e621efa021c5df20b500ce001803280831d5c1f0403f946a000c4fb403b96f6000c56d4039886e10d45b14035806a433c636403588d200d201bc5eb004500d66038b6c8047008c5d440338f0e2cd2018c0030f0e2802011c7d90fbe2074011402f804e0a2a016c3c303c5008600181b4803732b43c28caa801f003c493401982260162009ccbd00062d02007c00313490026156800303d5001e001820c80030004004867503ea001c36c86cd0315001e00380190dea0004004800f0a7e00fa007c0071fae1972005c435197d002600380190dd9001e00382470001001e00d8001005e0bcc0038137013a19d400782f9007e0c5c37380351bc208946c3850b06ae386c859835900a2019401085e100b6070a003c0070082001c1ac8030800f001c1ab8032800f006c7a78001005e259c7728d2f1a660bcc1b0828500163d2c375865b006e361c004805d21ce001c33c8677004205c4021826d0026138c141808b030220d2010c1e71d45006e000802f05e6014c1ab801b013a19d417c8249044a00840fd401b80a60d641ab802f00020bcc01680390036045c60d90b9013e188c33c86770506116441a819f03d2060c1d185db07e9006e01c802f00020bcc01d85d10036015a01dc069007200bc1ab8359001600044b382f3011a023c1d38260807300bc00082f3049622ba016c02f00a60d5c1ac800105e6002401681171836188c8018f0a805b014c01782b10016)) (q (ReplayFast.packedGroup 6 0x12a400a801110ce105c1e38775178a143428b8fc0806b419c29f887b0b06256a014c00500061044017801700460f2c65e840b1912414c65b841500fa17ac52181430fb221647fe80288067104420a800300fa0014017802320a632dc2f5840b1912005c52181430faa20b40cb800f07fa019c1338035086a010200bc41100060014017802320a632dc2f5855b081632240cb83cb197a168400b807716fe00cc07191b3196232fc3ab83b918d20c6407780f50a2a1f8a019c0b5082a102c13d8032802f008c82985510816105401e8017006710440018005005e008c8298cb70bd6156c2058c89082a01f400783fd00ce099c0aa81cd16fe17cc2198033006b067465f4033832e1d5c02088310fba04d443b4029878e2f12011c003005e104400283fd156a008c014906516fe011409c8cb6805300a42a580290822102c002802f0006322465f87570be22ad40cb83fd03c200dc65b402980061044002802f197e008c55a840b1912065c6548033148607a40148b7f1f7a056401d87e5197a3f3404c83ad178a32c41a586ca805300bc002841100062ad403685ad0be2008c2058c89032e105403e800f01260ff40758cb1096600d4061915718d21cac0ad8029196e1c8401c8cbd12aa1f243e588710f5617140a1403987f61d9a01ac533096602a43eb87bb0f7a217c3d5851b0b8e050a019c003082200140178cbf00462ad42058c89001e024c1fe835100662dfc3cc80348067008c1a88411081600140178003191217c455a8197001e024c20a83fd0aa202c465e8725006631a40ad8029006b32dc39081ce8067037c2fd802f0322118c2ee85e30336300c447821b06360f9c19140298b5a0db43ea87d91f9a20740534023805e0014208840b001e067401780050822019c0018ab50816322420a807d001e024c65f8757086a1e3c1ba882f16fe237400d81e9016232f439287750c3e1afc0708cb08037099c0468155005211b200bc351005e1044002800f012615440dd400588160014001878b0046005c3e68b20802f104420580050006008c00b801b0eb21054012878b07fa00cc82983cb167a2c6401a90630db62b7c0cc808302c64214576852f04a900d601983cb006900ce208840b000a000c011801700361d643c583fd00662c64532815b006a418c36d8adf033219ac09c8327167a1ebc3784035800a000c3c5892b0822102c0ce802280671f34011401780461d6420a8025000a1e2c001840b1e7623fc39d918b00a22b7c6c786bf16422c3c00b8199083a0c4c59b4023882a009400287890006102c208802f07fa06d438d83c915de008c06a8b1b024221047e680330796299a019c5a902b606cc0be8a0100d201c459a89590d2a155c0444023800a000c01783bb0369006e20b8ba30171005e5808267161d00162088005002e417459740178822001400b878507962cb200bc0050822005c4fc840b163a006c0118ad900663cec36d8ba3162a105c18c81391a8e0a2c442904d218614bc0a08b2680670014208801b0816246c0ce40238822246c205810e80371044017801703d200142058b1d165e006c0118ad880371044002802f03d61044017801703d2001453089f91236247420a807d08161c6c1e48ae900d60cdc00d83bb162a07bc3e7876701a21f0403a83fa803727e403e8ae9066e02cc1b08058802f102c20880051236006c2088005002e00bc1e581ea802f1044002891b0816006c002841108162c740178b2f002e2b640f28023833200ec3c28b2c802f1044002891b123a00bc05881ea800b104420a807d08160ff42f48079002e2dcc0ca8005007e02a40d687d50f56351c443802301a62a92011c6b1190606547fa8f89235a3212002c4110816005c4c2801b0816104400b8005005e0f2c89340058822102c00b8985000a006e8d9819c800b01e4017841103ca005c20a807d081602d4893871b07761d9c23780350f6200147554017a0ba005c01c8197018d005e00b87710072065c03c85e90822105403e840b07fa1f3409c80cb009e279c4818a6b0152050c2bc819d226a1f5439d805b0a6a351c019401780f200bc208803903ce065c2f4841500fa0ff4011803b002e012400480550035005e0cb807d009e005c05d80570011005e251807d10f6473c00b8011002a01340158fc30136419c0aa90f48077104420a807d08160ff438d83bb0ece11bc01a807b0ea63aac3f187770009008e0cb85e900fa17b45038a6b170619443ab852f0a6e008c01d8049009d014620584110e5e0eec8c84039832e01e4208841500fa102c05a803923660b240d7819d013e09ec1c7801f126225b44cf86bf01ee099c21980cf1c06383c14f82f0807300e41e59053009e065c03c85e90822105403e802f07fa014402e89b1014602940d687d51a8e0c641dc8c6c8147154425184150816104432a8fd50146288c27b8767231e0dfc1c785271b7a0d441ee8471052101762ad81970bd217b43c28757086e028c05281ad226a1f546a3882d10ea06e41b284ef0a1e01740b640a38ab615442f686551faa468c2778767093a21e4382881d23a1014603c841122522e0a01cc40b082200e43b891b30f9a02ac481819c807300e403c840b082201443ea8d4700f60eec05180ab1571028e2088785018a2ada03dc319006a028a028c5510bd210441fe807b1572) (ReplayFast.packedGroup 6 0xcc89b914f0e0a0e243908715058a0af40e984e10022029404d87b90de21bb433d88230036009c27c8f81118e00a45f68c7c80531c943a240278cf614bc390801107860f142708705076a279454f89eb15a21d1446288cd1a8e1f047ee8a6f004e152c05040278222042c19880c3152e053c19181cb02de115200dcc7f17da2b4a00bc3c5076a0f0c209824b06ae00cc89b870507121c8438a82c5057a074c270809b0f721bc4376852f0cf6208c00b801b004e00a458c8785162d00a60d98fcd0f3e2224468904d1fc22d02013d10313fd006e531878514c9005e5a18a011636299c2f38ff28023005c1a786cb094642241e2802701f2074c2ce855b002a17f40028033076a00a43b5841700220654861801b0f0a271c63a817702c61ebc293401b832a17a44e18cd918e605dc07a85270a5e42aa008c0050ed61d6c0198017069e1b2c251840921120f1401381d3002a17f400d8011004a00b43c28943171605dc2e980390a6a1a345c3904d169a46ac7fe402d800a1dac3ad80330d96128c2ce893d171205dc2e980390a6a19ec3468b85209a2d2c444806f21ed006e3db8b76802f102400b802d0036065401385e90bfa02a40088785000a17f48068b51133200f40c7402da01a00b400bc02506ae44dc1c48016805b006c0ca83c5004e17a42fe80a9002230e44cb8ca5132a063c37d85351922012464b401b881240341da801b0f0a009c00a85fd08ea2de45b48b71078200442168b4d004a0cc4107803e803740341da85fd002a0f145bb8011004a2e5c1e1801a80530d3c002802d0921009e80e900d00520f1414b802680530f0c0148005078a074c41185fd052e004401291370e0a3fac01b4029878a074c00a8297141a0f0c14b8197002a17a44f181470f0a283c80b8a0502b6019440384030e0a0aa200ad01d008200ec00180150bfa449c832898500510126002853b10f613d436a84a7040e255a020c03b0006010400a89ab0f0a41744d8401587960052020c01520a60102023c005015a0002020c03b0bfa001400080ad0082011c0248823002a170489b8715006603e43a08005007626cc3b5854b0072177c3ae81770a0a0d5434584b7017e02dc375816509d901260028823007617f40028041008e1e143a08015000632b4358888910b2008c65a8ffd078e0922023c0410e8200ec2fe8005000202b41e88015055e011c0044041807617f40028001015a17a400180410af644dc65c87150b3a01244d7803900461dac2a58327068e32cc7ea8c430a6a0294066810c8093000c2bd8cb90b3a44dc38a89af006600142fe8cab0a6e1ac4442888910be216415780230ed633046598177027e068c2e9867b0d1a41140378248808300ec2fe8005000202b40018015007615ec52281cd0b1d00ee1e18014804f0f5451d40118822004200ac005002a00ec41185fd000600142f4857b008216a489b87050e42009c0a3856d07ca21bc29787df10a61dac8938fd5032e40ba022c0bd059500ee82e803a80832adc3c28ab8807700144298003002a01f400285fd003a0004018c403224d00760028b9c802b0f04002801506ae00742298031226e453c1c5838906fa03a200ec015000a00ec8068297226e0ed4382872103a60104429801c8083051c27c886f0f3e35d45dd9087146500761ab801d052e2ab453e89ef15362a8c2168331041e395c243803fa26e0d5c0028ef7071222bc15e403b800a214c00a83b5003500e63b5908f0eba1a2a00dc57b0bfa44dc39084e103a61c141ab80050bd20e2415e840f0c461ab437886ed0a5e19ec00d85ff07ca09f44428889028e225444089e50e8a2aac54c861f158d007687791190dd90056012901d007200ec229801d000a17a42fe8ba3076a01140008403002a2f0c6318ff30a6a03ac64c4039804a40743c2800500760d3c1e28041006600c42fe803f0002100c5e0899501520cdc01c8c910ed6152c3b1403f803a00fa01dc02500760ed4002901d0bd217f480682970022012451e89991786318c7f9803d8a6a008c64c403b804a40743c283c5052e0ed400280410bfa00f401d40418bfa1e140204049804a4034022c011155901060088aaa807f00142fe803b802200ea01ec5a9000a17f41e28001080630e45e0821918c100ee1e28a3a80731ac43e18658806f021c4f7402380461daa01ac2fd00fd00ce00288d8805f00bc13440318c6206fa014d00d0339008e25182948037192c4044017800a14e200aca3d0806289a008c4030001001601780050816004458f841515fe1044595800f07fa00543ac819d1e76418c8d9809115ba01844fe4015805e001400884111656005c208802f000a0044595841515fe00544fe83390036102c58f83fd14c607a40da871b07920eec5758091010200c456e8b310a96034200dc02f000a102c00884111656105400a801700ce2c7c5958b43083e2bfc53181e9013a006c56e4015882200bc0028011165600545318017879606d200ac02f000a102c0088b1f082a2bfc2088b2b001e024c1fe81b5079202c4575808115b900460018005082200bc008905d197d00460018411005e001420a8017006600d4658802320a632dc1e58cbd00fa17ac2058c891486050c3ed87c10faa22546a380a90ab6065c00780930be21d5c392887509de467c0148b7f1952059c2a585410a0a))) (q (q (ReplayFast.packedGroup 5 0x5740a48d47112a21d40dc87750d46025c28b87910929008e00d8020803f006c011801b000e007c00e806b0f0a41746564023803e1e2c3c480070006247c59a855300d5007e003801f1951005e00b80470015007e0018b30800f10240034005800a01d200cc0050089005e002840c801f001450e400b800a1282003c0051fb2005c0178055000a005c03280068013001407e40079fb20014000828f000a001c24784a0800f00040028b9d0061000600d80050ed61d6c3ae85db0ede453c411802703ae01ec11a805d00ae014c2508017073a003c011800106fa001a000c0050942015400081e700763aac7158e4700e639ba003c055008201340e28035003207a4003818d00561d1c0b681eb0042002400a8063224e32fc658800b009601b401e8ca8801f0014250801700aa007c0fc800f00722e740374027803600140eb8235094200143b7882300a6029400b8055073a11c423686190e420ee40f58021114200241249127009e065c013407380e6069203dc38b00a101e600280228073001400b81e701da11c410580391cde391c7558df70d42025413840779356000c495403b800a01dc01d4069806e100c1ff8b2c800f001c034400b841231040058c88809f298400a8ab48057207c026802b009d01d60f981f7094101b6036807480ef11ec000405580aa0074002834f0063417400d800103d60084429803080db01b4784822f1b1901b611e806c80eb3ba476482371acd01c6002800080d3079c0348bc480230044523402d80062804008c0110ee2006c00e800880230f0c8aa900700e2006c390801106d227ac016886f076a1e7c6ba8a3080e327fc00d910280df00540f540458aa20112036c2311ad901ae6558003166501a600a8ae880c72cb400a8cbc807700ec01c402b80c600aa023c285101900be142802e804b0a140234017802e0092022c0450049019614287a2807f00fc0124061856e009202ec0bf0049016e158802480b309dc0124057816e009202ac3470049014e05e802480a300143b7404f8946055a026c4a302a10126251918e8083128c33e403f8946174a01ec4a30d1500ae251802a8077022c8d28b82807300e45b08c3b085630ca01cc039084e43aa01ccb7908522dca01bcc8b00062c82017c289053500b6382872100a5009e0a386390351005e14b801b002e009c01683c1076a2ee2016c02d005d009e013802f08261dbc382815b208e1c840e9402f802e00bc1e08aea805f0f0400b900d15de1e141e28aec804f005c013802d07820f0c53c402d882616dc0084027802e0f041e18a5a802f005c00dcdc7005d005e1e283b50786104c125801706ae) (ReplayFast.packedGroup 4 0xac025801f23aa152c01e908f002f0184000400d8042000c019800b0c460022002c0510e2a00cc00180210016010c152800500b2017a002c0510006008400580330e2a00fc00280350cf6004c00680450b421c1401e801f00f200ac7fe8f93119a00a2002c0550ac61a340028048802b014401c8003001a01142d085eb00421c143c280150bfe0f9401d8885028e351c0138319077200ba005c0230f0a00c2002c00b00b240740024011807200840128036800b005c311861d000a0022003d05d005a001c0084045800e2282012c0070049010600380668077001c0474039800e07aa01bc007224d00d600382488063001c4d2402f800e31b2015c0071961009e0038ab88047001c4d84013800e32fa000d05b0002016c7ea400d800e00840f58fed224e00940ba4003a0ba008c0038003148a006c038901d00d20062001c007000601dc03c4003800e009c621801b00c62e0406480f903ce004c00180f30a6a37ec2a58007004e310c0018b2d0036018c5c080130a6a0214660801f0b4a180c1298037001a31aa013c01b004d000e0038b37000632ca009c0070025009e82e800700a21c1402a901d006e01dc01081eb135a26a40318cbd1982036c5c085ed0bd21d5c21b80330e421c5465c82a50ab61bc4297904d210a0f94442858102c2)) (q (ReplayFast.packedGroup 1 0x3c32980010de9000e29780030016010c0048505002e149a002d05d000a0064003400580a2008401b87150006002c021801500260014020800d00f2) (ReplayFast.packedGroup 0 0x6c00e901d20ba004482e802120ba001429780510006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26967 : (runProg 6 (evenMask 217) (s26967,get4 s26967 0) p26967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R Z4767 u78 78),Z906,Z906⟩,⟨Z1522,Z5463,Z1522,Z1522⟩,⟨Z2479,Z7068,Z2479,Z2479⟩⟩,⟨⟨Z186,Z3741,Z186,Z186⟩,⟨Z1093,Z4954,Z1093,Z1093⟩,⟨(R (R Z1646 u16 16) u28 28),Z5706,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R Z2649 u56 56),(R Z7335 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z360,Z4080,Z360,Z360⟩,⟨Z1182,(R Z5099 u78 78),Z1182,Z1182⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R Z6248 u16 16),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R u113 Z2934 113),Z7534,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z596,Z4504,Z596,Z596⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5274,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u43 Z2224 43),Z6849,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3557,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z4807,Z983,Z983⟩,⟨Z1577,Z5496,Z1577,Z1577⟩,⟨(R u113 Z2509 113),(R Z7174 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,Z4999,Z1109,Z1109⟩,⟨Z1755,Z5744,Z1755,Z1755⟩,⟨(R u49 Z2688 49),(R Z7365 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z388,(R Z4162 u78 78),Z388,Z388⟩,⟨Z1198,(R Z5145 u78 78),Z1198,Z1198⟩,⟨Z2022,Z6368,Z2022,Z2022⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7608 u118 118),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4564,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1387 92),Z5318,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2245 43),Z6902,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u28 28),Z4862,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1594,Z5546,Z1594,Z1594⟩,⟨(R u49 Z2528 49),(R Z7295 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3849,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1145 u118 118),Z5028,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1848,Z5787,Z1848,Z1848⟩,⟨Z2801,(R (R Z7393 u16 16) u118 118),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z423 1),Z4244,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1225 u56 56),(R Z5184 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u102 Z2079 102),Z6739,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z3052,(R Z7772 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z764,Z4656,Z764,Z764⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5370,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u107 Z2277 107),Z6938,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1035 92),(R Z4911 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1614,Z5660,Z1614,Z1614⟩,⟨(R u49 Z2586 49),(R Z7314 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,⟨Z1162,(R Z5072 u78 78),Z1162,Z1162⟩,⟨Z1880,Z5867,Z1880,Z1880⟩,⟨Z2839,Z7455,Z2839,Z2839⟩⟩,⟨⟨(R u43 Z530 43),Z4350,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1248,Z5224,Z1248,Z1248⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6776 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z824 u78 78),Z4728,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1490,Z5422,Z1490,Z1490⟩,⟨(R u109 Z2326 109),(R Z7005 u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z926 90),Z4778,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u126 Z1549 126),Z5468,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R Z2486 u128 128),Z7092,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z191,Z3760,Z191,Z191⟩,⟨Z1097,Z4959,Z1097,Z1097⟩,⟨Z1659,Z5712,Z1659,Z1659⟩,⟨(R u120 Z2659 120),(R Z7340 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4102,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1186,(R Z5105 u78 78),Z1186,Z1186⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z6262 u16 16),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R (R Z2968 u26 26) u62 62),Z7541,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u92 Z608 92),Z4520,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5295,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u107 Z2228 107),Z6853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z4816,Z988,Z988⟩,⟨Z1581,Z5507,Z1581,Z1581⟩,⟨(R u113 Z2514 113),(R Z7179 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3814,Z261,Z261⟩,⟨Z1113,Z5007,Z1113,Z1113⟩,⟨(R u102 Z1770 102),Z5756,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2718 113),(R Z7370 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z393,(R Z4172 u78 78),Z393,Z393⟩,⟨Z1202,(R Z5151 u78 78),Z1202,Z1202⟩,⟨Z2046,Z6460,Z2046,Z2046⟩,⟨(R u43 Z3016 43),Z7654,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z693 u16 16),Z4577,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1392 92),Z5324,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2249 43),(R Z6919 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1021,Z4870,Z1021,Z1021⟩,⟨Z1600,Z5558,Z1600,Z1600⟩,⟨(R u49 Z2532 49),(R Z7300 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3860,Z308,Z308⟩,⟨Z1149,Z5041,Z1149,Z1149⟩,⟨Z1853,Z5806,Z1853,Z1853⟩,⟨(R Z2811 u56 56),Z7403,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z477,Z4256,Z477,Z477⟩,⟨Z1233,Z5203,Z1233,Z1233⟩,⟨(R u120 Z2085 120),(R Z6748 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u92 Z3087 92),(R Z7783 u118 118),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z775,Z4672,Z775,Z775⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5381,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 Z2300 45),Z6950,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z1056,Z4922,Z1056,Z1056⟩,⟨Z1618,Z5667,Z1618,Z1618⟩,⟨(R u113 Z2602 113),(R Z7320 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3988,Z343,Z343⟩,⟨Z1166,(R Z5078 u78 78),Z1166,Z1166⟩,⟨Z1884,Z6006,Z1884,Z1884⟩,⟨(R u120 Z2885 120),Z7463,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4368,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1278 u26 26),Z5234,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,Z6787,Z2176,Z2176⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,⟨⟨(R Z829 u78 78),Z4745,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1503,Z5428,Z1503,Z1503⟩,⟨(R u45 Z2333 45),(R Z7037 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z4784,Z957,Z957⟩,⟨(R u126 (R u90 Z1558 90) 126),Z5475,(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨(R u49 Z2495 49),Z7109,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,Z4965,Z1101,Z1101⟩,⟨(R Z1675 u128 128),Z5722,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u120 Z2666 120),(R Z7346 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4118,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1190,(R Z5114 u78 78),Z1190,Z1190⟩,⟨Z2003,(R Z6284 u16 16),Z2003,Z2003⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7574 u118 118),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z613,Z4534,Z613,Z613⟩,⟨(R u90 Z1352 90),Z5302,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2234 107),Z6863,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z4844,Z993,Z993⟩,⟨Z1585,Z5527,Z1585,Z1585⟩,⟨(R u113 Z2520 113),(R (R Z7184 u16 16) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3820,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1124,Z5014,Z1124,Z1124⟩,⟨Z1784,Z5769,Z1784,Z1784⟩,⟨(R u113 Z2726 113),(R Z7380 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z4214,Z398,Z398⟩,⟨Z1207,(R Z5160 u78 78),Z1207,Z1207⟩,⟨Z2054,(R Z6587 u118 118),Z2054,Z2054⟩,⟨(R u107 Z3033 107),Z7658,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z724,Z4586,Z724,Z724⟩,⟨Z1397,Z5331,Z1397,Z1397⟩,⟨(R u107 Z2269 107),(R Z6925 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3380⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,⟨(R u92 Z1026 92),Z4891,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1605,Z5574,Z1605,Z1605⟩,⟨(R u113 Z2556 113),(R Z7304 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z321,Z3864,Z321,Z321⟩,⟨Z1154,Z5048,Z1154,Z1154⟩,⟨Z1866,Z5838,Z1866,Z1866⟩,⟨(R u120 Z2817 120),Z7415,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u90 Z488 90),Z4326,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u120 Z1237 120),Z5210,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R Z6765 u16 16),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,(R Z3099 u128 128)⟩,⟨⟨Z810,Z4684,Z810,Z810⟩,⟨Z1466,Z5405,Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z6963,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3437⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1067,Z4934,Z1067,Z1067⟩,⟨Z1622,Z5687,Z1622,Z1622⟩,⟨(R u113 Z2612 113),(R Z7325 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z349,Z4028,Z349,Z349⟩,⟨Z1172,(R Z5088 u78 78),Z1172,Z1172⟩,⟨(R u45 Z1904 45),(R Z6172 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),Z7492,(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4404,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1284 90),Z5257,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2203 u110 110),Z6809,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1513,Z5448,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,Z4796,Z962,Z962⟩,⟨Z1573,Z5488,Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z7140,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,Z4976,Z1105,Z1105⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5737,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2673 120),(R Z7350 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z384,(R Z4148 u78 78),Z384,Z384⟩,⟨Z1194,(R Z5135 u78 78),Z1194,Z1194⟩,⟨Z2017,Z6314,Z2017,Z2017⟩,⟨(R u126 Z2984 126),Z7599,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4550,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1378,Z5313,Z1378,Z1378⟩,⟨(R u107 Z2241 107),Z6872,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z4853,Z1001,Z1001⟩,⟨Z1589,Z5539,Z1589,Z1589⟩,⟨(R u49 Z2524 49),Z7229,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1135,Z5020,Z1135,Z1135⟩,⟨(R u107 Z1827 107),Z5776,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7385 u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z404,Z4236,Z404,Z404⟩,⟨Z1215,(R Z5177 u78 78),Z1215,Z1215⟩,⟨(R (R Z2072 u38 38) u56 56),Z6722,(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨(R u107 Z3042 107),(R Z7701 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5358,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u107 Z2273 107),Z6933,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z4902,Z1031,Z1031⟩,⟨Z1610,Z5585,Z1610,Z1610⟩,⟨Z2575,(R Z7309 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨Z1158,(R Z5063 u78 78),Z1158,Z1158⟩,⟨Z1873,Z5851,Z1873,Z1873⟩,⟨(R u120 Z2821 120),(R Z7430 u118 118),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4334,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u120 Z1243 120),Z5217,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2095 120),(R Z6770 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z820,Z4700,Z820,Z820⟩,⟨Z1471,Z5416,Z1471,Z1471⟩,⟨(R u109 Z2322 109),(R Z6988 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩⟩,⟨⟨⟨Z172,Z3733,Z172,Z172⟩,⟨Z1077,Z4947,Z1077,Z1077⟩,⟨Z1627,Z5695,Z1627,Z1627⟩,⟨(R u113 Z2617 113),(R Z7329 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,⟨Z1178,(R Z5093 u78 78),Z1178,Z1178⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6236 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u49 Z2902 49),Z7513,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4490,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5267,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u43 Z2214 43),Z6820,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4758 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1517,Z5454,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7061 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3512,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z907 u26 26),Z4769,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1527,Z5464,Z1527,Z1527⟩,⟨(R (R Z2482 u110 110) u128 128),Z7069,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨Z1094,Z4955,Z1094,Z1094⟩,⟨(R u92 Z1652 92),Z5708,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R Z2650 u56 56),(R Z7336 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z363,Z4082,Z363,Z363⟩,⟨Z1183,(R Z5101 u78 78),Z1183,Z1183⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z6250 u16 16),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2942,(R Z7535 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z597 92),Z4510,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5276,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u43 Z2225 43),Z6850,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,Z4808,Z984,Z984⟩,⟨Z1578,Z5498,Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R Z7175 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,Z5001,Z1110,Z1110⟩,⟨(R Z1756 u38 38),Z5746,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2693 49),(R (R Z7366 u16 16) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z390,(R Z4164 u78 78),Z390,Z390⟩,⟨Z1199,(R Z5147 u78 78),Z1199,Z1199⟩,⟨Z2032,Z6416,Z2032,Z2032⟩,⟨Z2999,Z7635,Z2999,Z2999⟩⟩,⟨⟨(R Z665 u78 78),Z4566,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1388 92),Z5320,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2246 43),Z6910,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z4863,Z1016,Z1016⟩,⟨Z1596,Z5548,Z1596,Z1596⟩,⟨(R u49 Z2529 49),(R Z7296 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R Z1146 u118 118),Z5036,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1849,Z5801,Z1849,Z1849⟩,⟨Z2807,(R Z7395 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z455,Z4250,Z455,Z455⟩,⟨(R Z1227 u56 56),(R Z5186 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2081 120),Z6740,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u64 Z3063 64),Z7773,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z772,Z4662,Z772,Z772⟩,⟨(R u92 (R u90 Z1451 90) 92),Z5372,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u107 Z2278 107),Z6939,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R Z4916 u78 78),Z1038,Z1038⟩,⟨Z1615,Z5662,Z1615,Z1615⟩,⟨(R u49 Z2587 49),(R (R Z7316 u16 16) u118 118),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z336,Z3885,Z336,Z336⟩,⟨Z1163,(R Z5073 u78 78),Z1163,Z1163⟩,⟨Z1881,Z5993,Z1881,Z1881⟩,⟨(R u120 Z2872 120),Z7456,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4352,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1254,Z5225,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6777 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z825 u78 78),Z4734,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1494,Z5424,Z1494,Z1494⟩,⟨(R u109 Z2327 109),Z7006,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z4779,Z932,Z932⟩,⟨(R u126 (R u90 Z1552 90) 126),Z5470,(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u49 Z2490 49),Z7098,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z192,Z3761,Z192,Z192⟩,⟨Z1098,Z4960,Z1098,Z1098⟩,⟨(R u92 Z1662 92),Z5714,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u120 Z2660 120),(R Z7341 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4104,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1187,(R Z5109 u78 78),Z1187,Z1187⟩,⟨Z1996,(R Z6264 u16 16),Z1996,Z1996⟩,⟨(R (R Z2969 u26 26) u62 62),Z7549,(R (R Z2969 u26 26) u62 62),(R (R Z2969 u26 26) u62 62)⟩⟩,⟨⟨Z609,Z4528,Z609,Z609⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5297,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u107 Z2229 107),Z6857,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z4820,Z989,Z989⟩,⟨Z1582,Z5521,Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R Z7180 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z268,Z3816,Z268,Z268⟩,⟨Z1114,Z5009,Z1114,Z1114⟩,⟨(R u102 Z1774 102),Z5758,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2719 113),(R (R Z7373 u16 16) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z394,(R Z4178 u78 78),Z394,Z394⟩,⟨Z1203,(R Z5152 u78 78),Z1203,Z1203⟩,⟨Z2047,(R Z6480 u118 118),Z2047,Z2047⟩,⟨(R u43 Z3018 43),Z7655,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z694 u16 16),Z4578,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1393 92),Z5326,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2250 43),(R Z6920 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z4875,Z1022,Z1022⟩,⟨Z1601,Z5566,Z1601,Z1601⟩,⟨(R u113 Z2550 113),(R Z7301 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨Z1151,Z5042,Z1151,Z1151⟩,⟨Z1856,Z5808,Z1856,Z1856⟩,⟨(R Z2812 u56 56),Z7411,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z480 u26 26),Z4276,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u120 Z1234 120),Z5205,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 (R u102 Z2087 102) 120),Z6758,(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R u92 Z3093 92),(R Z7787 u118 118),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z776,Z4674,Z776,Z776⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5383,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 Z2301 45),Z6959,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3433⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨Z1063,Z4927,Z1063,Z1063⟩,⟨Z1619,Z5669,Z1619,Z1619⟩,⟨(R u113 Z2603 113),(R Z7321 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z346,Z4008,Z346,Z346⟩,⟨Z1167,(R Z5083 u78 78),Z1167,Z1167⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),(R Z7464 u118 118),(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4376,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1279 u26 26),Z5247,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,Z6797,Z2177,Z2177⟩,(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4746,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1504,Z5430,Z1504,Z1504⟩,⟨(R u45 Z2336 45),Z7039,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z4785,Z958,Z958⟩,⟨(R u126 Z1560 126),Z5476,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2496 49),Z7137,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z4969,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5724,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2667 120),(R Z7347 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,⟨Z1191,(R Z5127 u78 78),Z1191,Z1191⟩,⟨Z2006,(R Z6286 u16 16),Z2006,Z2006⟩,⟨(R u126 Z2973 126),(R Z7584 u118 118),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨(R u90 Z1358 90),Z5304,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2238 107),Z6869,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3601,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,Z4848,Z995,Z995⟩,⟨Z1586,Z5532,Z1586,Z1586⟩,⟨(R u113 Z2521 113),(R Z7185 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z3821,Z276,Z276⟩,⟨Z1129,Z5015,Z1129,Z1129⟩,⟨(R u43 Z1789 43),Z5771,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2731 u118 118),(R Z7381 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z400,Z4216,Z400,Z400⟩,⟨Z1209,(R Z5162 u78 78),Z1209,Z1209⟩,⟨Z2056,(R Z6588 u118 118),Z2056,Z2056⟩,⟨(R u107 Z3035 107),Z7661,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z741,Z4588,Z741,Z741⟩,⟨Z1412,Z5334,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R (R Z6928 u16 16) u118 118),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z4893,Z1027,Z1027⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R Z7305 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z322,Z3866,Z322,Z322⟩,⟨Z1155,Z5050,Z1155,Z1155⟩,⟨Z1867,Z5840,Z1867,Z1867⟩,⟨(R u120 Z2818 120),(R Z7419 u118 118),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u90 Z501 90),Z4328,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1239,Z5212,Z1239,Z1239⟩,⟨(R u120 Z2092 120),(R Z6766 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3105⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨Z1467,Z5407,Z1467,Z1467⟩,⟨(R u45 Z2311 45),(R Z6967 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3439⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨Z1068,Z4936,Z1068,Z1068⟩,⟨Z1623,Z5690,Z1623,Z1623⟩,⟨(R u113 Z2613 113),(R Z7326 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z350,Z4030,Z350,Z350⟩,⟨Z1175,(R Z5090 u78 78),Z1175,Z1175⟩,⟨(R Z1913 u38 38),(R Z6233 u16 16),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R (R u120 Z2891 120) u128 128),Z7493,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z565,Z4412,Z565,Z565⟩,⟨(R u90 Z1286 90),Z5258,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2204 u110 110),Z6810,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4753 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1514,Z5449,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7057 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z4798,Z979,Z979⟩,⟨Z1574,Z5489,Z1574,Z1574⟩,⟨(R u113 Z2506 113),(R Z7141 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1106,Z4978,Z1106,Z1106⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5738,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2678,(R Z7362 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z385,(R Z4150 u78 78),Z385,Z385⟩,⟨Z1195,(R Z5137 u78 78),Z1195,Z1195⟩,⟨Z2018,Z6316,Z2018,Z2018⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7600,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4552,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1383 u28 28),Z5315,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,(R Z6885 u16 16),Z2242,Z2242⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1002,Z4856,Z1002,Z1002⟩,⟨Z1590,Z5541,Z1590,Z1590⟩,⟨(R u49 Z2525 49),Z7230,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3842,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1142,Z5023,Z1142,Z1142⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z7386 u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z405,Z4241,Z405,Z405⟩,⟨Z1218,(R Z5178 u78 78),Z1218,Z1218⟩,⟨(R u102 Z2076 102),Z6725,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u107 Z3044 107),(R Z7708 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4612,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5362,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u107 Z2274 107),Z6934,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1032 92),(R Z4905 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1611,Z5653,Z1611,Z1611⟩,⟨(R u49 Z2576 49),(R Z7311 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1159,(R Z5064 u78 78),Z1159,Z1159⟩,⟨Z1877,Z5854,Z1877,Z1877⟩,⟨(R u120 Z2822 120),(R Z7440 u118 118),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4336,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u120 Z1245 120),Z5219,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6771 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z821,Z4706,Z821,Z821⟩,⟨Z1477,Z5419,Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z7001,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩⟩,⟨⟨⟨Z176,Z3735,Z176,Z176⟩,⟨Z1089,Z4949,Z1089,Z1089⟩,⟨(R u64 Z1629 64),Z5697,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2628,(R Z7330 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z354,(R Z4050 u78 78),Z354,Z354⟩,⟨Z1179,(R Z5095 u78 78),Z1179,Z1179⟩,⟨(R u109 Z1930 109),(R Z6242 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2921 113),Z7531,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4492,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5268,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u43 Z2216 43),Z6823,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z883,(R Z4762 u78 78),Z883,Z883⟩,⟨Z1518,Z5458,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z908 u26 26),Z4772,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1533,Z5466,Z1533,Z1533⟩,⟨(R (R Z2484 u110 110) u128 128),Z7073,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨Z1095,Z4956,Z1095,Z1095⟩,⟨(R u92 Z1656 92),Z5710,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2651 u56 56),(R Z7337 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,Z4096,Z366,Z366⟩,⟨Z1184,(R Z5103 u78 78),Z1184,Z1184⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R Z6252 u16 16),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨(R u92 Z599 92),Z4514,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5282,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u107 Z2226 107),Z6851,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3560,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z4810,Z985,Z985⟩,⟨Z1579,Z5500,Z1579,Z1579⟩,⟨(R u113 Z2512 113),(R Z7176 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨Z1111,Z5002,Z1111,Z1111⟩,⟨(R u102 Z1768 102),Z5751,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2694 49),(R Z7367 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z391,(R Z4166 u78 78),Z391,Z391⟩,⟨Z1200,(R Z5148 u78 78),Z1200,Z1200⟩,⟨Z2043,(R Z6436 u118 118),Z2043,Z2043⟩,⟨(R u43 Z3005 43),Z7652,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z688,Z4570,Z688,Z688⟩,⟨(R u92 Z1390 92),Z5321,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2247 43),(R Z6917 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1017 92),Z4865,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1597,Z5550,Z1597,Z1597⟩,⟨(R u49 Z2530 49),(R Z7298 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z304,Z3858,Z304,Z304⟩,⟨(R Z1147 u118 118),Z5037,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1850,Z5802,Z1850,Z1850⟩,⟨(R Z2809 u56 56),Z7398,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,Z4252,Z459,Z459⟩,⟨Z1230,(R Z5191 u78 78),Z1230,Z1230⟩,⟨(R u120 Z2083 120),Z6742,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z3076 u28 28),(R Z7778 u118 118),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z773,Z4664,Z773,Z773⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5377,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2298 45),Z6941,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R Z4918 u78 78),Z1042,Z1042⟩,⟨Z1616,Z5665,Z1616,Z1616⟩,⟨(R u49 Z2588 49),(R Z7317 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3886,Z340,Z340⟩,⟨Z1164,(R Z5074 u78 78),Z1164,Z1164⟩,⟨Z1882,Z5994,Z1882,Z1882⟩,⟨(R u120 Z2873 120),(R Z7457 u118 118),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4358,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1275 u26 26),Z5230,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2155,Z6784,Z2155,Z2155⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z826 u78 78),Z4736,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1497,Z5425,Z1497,Z1497⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7012 u118 118),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z936,Z4781,Z936,Z936⟩,⟨(R u126 Z1554 126),Z5472,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2491 49),Z7099,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z193,Z3762,Z193,Z193⟩,⟨Z1099,Z4961,Z1099,Z1099⟩,⟨(R u92 Z1663 92),Z5716,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u120 Z2661 120),(R Z7344 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4110,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1188,(R Z5110 u78 78),Z1188,Z1188⟩,⟨Z1999,(R (R Z6278 u16 16) u118 118),Z1999,Z1999⟩,⟨(R Z2970 u26 26),Z7569,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u92 Z610 92),Z4530,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u90 Z1350 90),Z5298,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2230 107),Z6858,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z990,Z4825,Z990,Z990⟩,⟨Z1583,Z5522,Z1583,Z1583⟩,⟨(R u113 Z2517 113),(R Z7181 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3817,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1115,Z5011,Z1115,Z1115⟩,⟨(R u102 Z1776 102),Z5760,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2720 113),(R Z7375 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,(R Z4180 u78 78),Z395,Z395⟩,⟨Z1204,(R Z5154 u78 78),Z1204,Z1204⟩,⟨Z2048,(R Z6585 u118 118),Z2048,Z2048⟩,⟨(R u107 Z3028 107),(R Z7656 u118 118),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4579,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1394 92),Z5328,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2251 43),(R Z6921 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1024 92),Z4883,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1602,Z5571,Z1602,Z1602⟩,⟨(R u113 Z2551 113),(R Z7302 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z310,Z3862,Z310,Z310⟩,⟨Z1152,Z5044,Z1152,Z1152⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨(R u120 Z2815 120),Z7412,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z483 u26 26),Z4288,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1235,Z5207,Z1235,Z1235⟩,⟨(R u120 (R u102 Z2089 102) 120),Z6759,(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R u92 Z3094 92),Z7788,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z808,Z4676,Z808,Z808⟩,⟨(R u92 Z1458 92),Z5389,(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u45 Z2306 45),Z6960,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3434⟩⟩,⟨⟨⟨Z159,Z3710,Z159,Z159⟩,⟨Z1064,Z4931,Z1064,Z1064⟩,⟨Z1620,Z5671,Z1620,Z1620⟩,⟨(R u113 Z2604 113),(R Z7323 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z4012,Z347,Z347⟩,⟨Z1168,(R Z5085 u78 78),Z1168,Z1168⟩,⟨Z1888,(R Z6108 u16 16),Z1888,Z1888⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R Z7479 u118 118),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4382,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1280,Z5248,Z1280,Z1280⟩,⟨Z2178,Z6798,Z2178,Z2178⟩,(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4748,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7053 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,Z4790,Z959,Z959⟩,⟨(R u126 (R u90 Z1563 90) 126),Z5478,(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R u49 Z2499 49),Z7138,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3769,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1103,Z4973,Z1103,Z1103⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5732,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u120 Z2671 120),(R Z7348 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z382,(R Z4130 u78 78),Z382,Z382⟩,⟨Z1192,(R Z5128 u78 78),Z1192,Z1192⟩,⟨Z2008,(R Z6288 u16 16),Z2008,Z2008⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7597,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4542,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R Z6870 u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z996,Z4849,Z996,Z996⟩,⟨Z1587,Z5536,Z1587,Z1587⟩,⟨Z2522,Z7195,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z277 102),Z3823,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1132,Z5016,Z1132,Z1132⟩,⟨(R u107 Z1815 107),Z5773,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z7383 u16 16),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z402,Z4228,Z402,Z402⟩,⟨Z1212,(R Z5164 u78 78),Z1212,Z1212⟩,⟨Z2058,Z6590,Z2058,Z2058⟩,⟨(R u107 Z3037 107),(R Z7663 u118 118),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4596,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5335,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u107 Z2271 107),(R Z6929 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1029 92),Z4895,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1607,Z5578,Z1607,Z1607⟩,⟨(R u113 Z2558 113),(R Z7307 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z323,Z3868,Z323,Z323⟩,⟨Z1156,Z5055,Z1156,Z1156⟩,⟨Z1869,Z5842,Z1869,Z1869⟩,⟨(R u120 Z2819 120),Z7425,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4330,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u120 Z1240 120),Z5213,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2093,(R Z6767 u16 16),Z2093,Z2093⟩,(R u45 Z3119 45)⟩,⟨⟨Z812,Z4692,Z812,Z812⟩,⟨Z1468,Z5409,Z1468,Z1468⟩,⟨(R u45 Z2312 45),Z6973,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3451⟩⟩,⟨⟨⟨Z163,Z3721,Z163,Z163⟩,⟨Z1070,Z4937,Z1070,Z1070⟩,⟨Z1624,Z5692,Z1624,Z1624⟩,⟨(R u113 Z2614 113),(R Z7327 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z351,Z4032,Z351,Z351⟩,⟨Z1176,(R Z5091 u78 78),Z1176,Z1176⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6234 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),Z7503,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨Z567,Z4472,Z567,Z567⟩,⟨Z1306,Z5263,Z1306,Z1306⟩,⟨(R Z2206 u110 110),Z6812,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4754 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1515,Z5451,Z1515,Z1515⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7059 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4801,Z980,Z980⟩,⟨Z1575,Z5491,Z1575,Z1575⟩,⟨(R u113 Z2507 113),Z7142,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,Z4992,Z1107,Z1107⟩,⟨Z1731,Z5740,Z1731,Z1731⟩,⟨Z2681,(R Z7363 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z386,(R Z4152 u78 78),Z386,Z386⟩,⟨Z1196,(R Z5138 u78 78),Z1196,Z1196⟩,⟨Z2020,(R Z6336 u118 118),Z2020,Z2020⟩,⟨(R u126 Z2989 126),(R Z7601 u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4554,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1384 u28 28),Z5316,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2243 43),Z6892,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z4858,Z1005,Z1005⟩,⟨Z1591,Z5542,Z1591,Z1591⟩,⟨(R u49 Z2526 49),(R Z7293 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3847,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1143 u118 118),Z5024,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1837,Z5780,Z1837,Z1837⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R Z7388 u16 16) u118 118),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨(R Z1223 u56 56),(R Z5180 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u102 Z2077 102),(R Z6732 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u107 Z3045 107),Z7770,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z753,Z4650,Z753,Z753⟩,⟨(R u92 Z1448 92),Z5363,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2275 107),Z6935,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1033 92),(R Z4906 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1612,Z5657,Z1612,Z1612⟩,⟨(R u49 Z2577 49),(R Z7312 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,⟨Z1160,(R Z5068 u78 78),Z1160,Z1160⟩,⟨Z1878,Z5856,Z1878,Z1878⟩,⟨(R u120 Z2823 120),Z7453,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4346,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u120 Z1246 120),Z5221,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z822,Z4708,Z822,Z822⟩,⟨Z1479,Z5420,Z1479,Z1479⟩,⟨(R u109 Z2324 109),Z7003,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456⟩⟩,⟨⟨⟨Z178,Z3737,Z178,Z178⟩,⟨Z1090,Z4951,Z1090,Z1090⟩,⟨(R u64 Z1634 64),Z5699,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2642,(R Z7332 u16 16),Z2642,Z2642⟩⟩,⟨⟨Z356,Z4062,Z356,Z356⟩,⟨Z1180,(R Z5096 u78 78),Z1180,Z1180⟩,⟨(R u102 Z1973 102),(R Z6244 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2924 113),Z7532,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4494,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z5271,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2219 43),Z6833,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z904 u26 26),(R Z4763 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1519,Z5459,Z1519,Z1519⟩,⟨Z2435,(R (R Z7064 u16 16) u118 118),Z2435,Z2435⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z920 90),Z4774,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5467,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R (R Z2485 u110 110) u128 128),Z7086,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,⟨Z1096,Z4957,Z1096,Z1096⟩,⟨(R u92 Z1657 92),Z5711,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2652,(R (R Z7339 u16 16) u118 118),Z2652,Z2652⟩⟩,⟨⟨Z372,Z4098,Z372,Z372⟩,⟨Z1185,(R Z5104 u78 78),Z1185,Z1185⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z6258 u16 16),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨Z2949,Z7537,Z2949,Z2949⟩⟩,⟨⟨(R u92 Z605 92),Z4516,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5284,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u107 Z2227 107),(R Z6852 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,Z4812,Z986,Z986⟩,⟨Z1580,Z5502,Z1580,Z1580⟩,⟨(R u113 Z2513 113),(R Z7177 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z255,Z3813,Z255,Z255⟩,⟨Z1112,Z5006,Z1112,Z1112⟩,⟨(R u102 Z1769 102),Z5755,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2700 49),(R Z7368 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z392,(R Z4170 u78 78),Z392,Z392⟩,⟨Z1201,(R Z5150 u78 78),Z1201,Z1201⟩,⟨Z2044,Z6458,Z2044,Z2044⟩,⟨(R u43 Z3009 43),Z7653,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z692 u16 16),Z4572,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1391 92),Z5322,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2248 43),(R Z6918 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1020 92),Z4867,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1599,Z5553,Z1599,Z1599⟩,⟨(R u49 Z2531 49),(R Z7299 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z307,Z3859,Z307,Z307⟩,⟨Z1148,Z5039,Z1148,Z1148⟩,⟨Z1852,Z5804,Z1852,Z1852⟩,⟨(R Z2810 u56 56),Z7402,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z472,Z4254,Z472,Z472⟩,⟨(R u120 Z1231 120),Z5193,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2084,Z6745,Z2084,Z2084⟩,⟨(R u92 Z3082 92),Z7779,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z774,Z4670,Z774,Z774⟩,⟨(R u92 (R u90 Z1453 90) 92),Z5379,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u45 Z2299 45),(R Z6942 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1044,(R Z4920 u78 78),Z1044,Z1044⟩,⟨Z1617,Z5666,Z1617,Z1617⟩,⟨(R u49 Z2591 49),(R Z7318 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z341,(R Z3978 u78 78),Z341,Z341⟩,⟨Z1165,(R Z5077 u78 78),Z1165,Z1165⟩,⟨Z1883,Z5996,Z1883,Z1883⟩,⟨(R u120 Z2876 120),Z7458,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4360,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1276 u26 26),Z5232,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,Z6785,Z2175,Z2175⟩,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R Z827 u78 78),Z4741,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R Z7027 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z4783,Z941,Z941⟩,⟨(R u90 Z1556 90),Z5474,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2492 49),(R Z7103 u118 118),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨Z1100,Z4963,Z1100,Z1100⟩,⟨(R u92 Z1668 92),Z5719,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u120 Z2665 120),(R Z7345 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4112,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1189,(R Z5112 u78 78),Z1189,Z1189⟩,⟨Z2000,(R (R Z6280 u16 16) u118 118),Z2000,Z2000⟩,⟨(R (R Z2971 u26 26) u62 62),Z7570,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u92 Z611 92),Z4532,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u90 Z1351 90),Z5300,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2233 107),Z6860,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z4843,Z992,Z992⟩,⟨Z1584,Z5526,Z1584,Z1584⟩,⟨(R u113 Z2518 113),(R Z7182 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3818,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1122,Z5012,Z1122,Z1122⟩,⟨Z1781,Z5768,Z1781,Z1781⟩,⟨(R u113 Z2725 113),(R (R Z7379 u16 16) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z397,(R Z4188 u78 78),Z397,Z397⟩,⟨Z1206,(R Z5156 u78 78),Z1206,Z1206⟩,⟨Z2049,(R Z6586 u118 118),Z2049,Z2049⟩,⟨(R u107 Z3031 107),Z7657,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z697 u16 16),Z4580,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1395 92),Z5330,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2252 43),(R Z6923 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z4889,Z1025,Z1025⟩,⟨Z1604,Z5572,Z1604,Z1604⟩,⟨(R u113 Z2552 113),(R (R Z7303 u16 16) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3863,Z320,Z320⟩,⟨Z1153,Z5046,Z1153,Z1153⟩,⟨Z1862,Z5815,Z1862,Z1862⟩,⟨(R u120 Z2816 120),Z7414,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z484 u26 26),Z4304,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u120 Z1236 120),Z5208,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u102 Z2090 102),(R Z6764 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u92 Z3098 92),(R Z7791 u118 118),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z809,Z4682,Z809,Z809⟩,⟨(R u92 Z1464 92),Z5403,(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u45 Z2307 45),Z6962,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3436⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,⟨Z1065,Z4932,Z1065,Z1065⟩,⟨Z1621,Z5679,Z1621,Z1621⟩,⟨(R u113 Z2605 113),(R Z7324 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,Z4026,Z348,Z348⟩,⟨Z1170,(R Z5087 u78 78),Z1170,Z1170⟩,⟨Z1890,(R Z6170 u16 16),Z1890,Z1890⟩,⟨(R u120 (R Z2889 u118 118) 120),(R Z7483 u118 118),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4402,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1281 90),Z5253,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2202 u110 110),Z6800,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4750,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1507,Z5444,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,Z4794,Z960,Z960⟩,⟨Z1572,Z5480,Z1572,Z1572⟩,⟨(R u49 Z2502 49),Z7139,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1104,Z4974,Z1104,Z1104⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5735,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2672 120),(R (R Z7349 u16 16) u118 118),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z383,(R Z4132 u78 78),Z383,Z383⟩,⟨Z1193,(R Z5133 u78 78),Z1193,Z1193⟩,⟨Z2012,Z6304,Z2012,Z2012⟩,⟨(R u126 Z2983 126),Z7598,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4544,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1371,Z5311,Z1371,Z1371⟩,⟨(R u107 Z2240 107),Z6871,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3606,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,Z4852,Z999,Z999⟩,⟨Z1588,Z5537,Z1588,Z1588⟩,⟨(R u49 Z2523 49),Z7206,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3825,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1133,Z5018,Z1133,Z1133⟩,⟨(R u107 Z1818 107),Z5774,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7384 u16 16) u118 118),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z403,Z4234,Z403,Z403⟩,⟨Z1213,(R Z5175 u78 78),Z1213,Z1213⟩,⟨Z2067,Z6592,Z2067,Z2067⟩,⟨(R u107 Z3041 107),Z7665,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4598,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5339,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u107 Z2272 107),(R Z6930 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1030 92),Z4897,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1608,Z5580,Z1608,Z1608⟩,⟨(R Z2574 u118 118),(R Z7308 u16 16),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨Z1157,(R Z5058 u78 78),Z1157,Z1157⟩,⟨Z1870,Z5846,Z1870,Z1870⟩,⟨(R u120 Z2820 120),Z7426,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4332,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u120 Z1242 120),Z5216,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2094 120),(R Z6768 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u45 Z3121 45)⟩,⟨⟨Z813,Z4698,Z813,Z813⟩,⟨Z1470,Z5411,Z1470,Z1470⟩,⟨(R u109 Z2320 109),(R Z6978 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3452⟩⟩,⟨⟨⟨Z164,Z3724,Z164,Z164⟩,⟨Z1072,Z4942,Z1072,Z1072⟩,⟨Z1625,Z5693,Z1625,Z1625⟩,⟨(R u113 Z2616 113),(R (R Z7328 u16 16) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z352,Z4040,Z352,Z352⟩,⟨Z1177,(R Z5092 u78 78),Z1177,Z1177⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6235 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2893,Z7504,Z2893,Z2893⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4488,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1334 90) 92),Z5265,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u43 Z2212 43),Z6815,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3250⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1516,Z5453,Z1516,Z1516⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z4803,Z982,Z982⟩,⟨Z1576,Z5494,Z1576,Z1576⟩,⟨(R u113 Z2508 113),(R Z7173 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,Z4997,Z1108,Z1108⟩,⟨(R Z1754 u38 38),Z5742,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2682 49),(R Z7364 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z387,(R Z4154 u78 78),Z387,Z387⟩,⟨Z1197,(R Z5143 u78 78),Z1197,Z1197⟩,⟨Z2021,Z6366,Z2021,Z2021⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7602,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4562,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1385 u28 28),Z5317,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2244 43),(R Z6901 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,Z4861,Z1008,Z1008⟩,⟨Z1592,Z5545,Z1592,Z1592⟩,⟨(R u49 Z2527 49),(R Z7294 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3848,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1144 u118 118),Z5026,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1841,Z5782,Z1841,Z1841⟩,⟨Z2787,(R (R Z7392 u16 16) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z4243,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1224 u56 56),(R Z5182 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u120 (R u102 Z2078 102) 120),Z6735,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨Z3047,Z7771,Z3047,Z3047⟩⟩,⟨⟨Z758,Z4652,Z758,Z758⟩,⟨(R u92 Z1449 92),Z5368,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2276 107),Z6937,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1034,(R Z4910 u78 78),Z1034,Z1034⟩,⟨Z1613,Z5658,Z1613,Z1613⟩,⟨(R u49 Z2579 49),(R Z7313 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1161,(R Z5070 u78 78),Z1161,Z1161⟩,⟨Z1879,Z5861,Z1879,Z1879⟩,⟨Z2833,Z7454,Z2833,Z2833⟩⟩,⟨⟨(R u43 Z528 43),Z4348,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u120 Z1247 120),Z5223,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6775 u16 16) u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z823,Z4726,Z823,Z823⟩,⟨Z1489,Z5421,Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z7004,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458⟩⟩,⟨⟨⟨Z185,Z3739,Z185,Z185⟩,⟨Z1091,Z4952,Z1091,Z1091⟩,⟨(R u64 Z1640 64),Z5701,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2648,(R Z7334 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z359,Z4064,Z359,Z359⟩,⟨Z1181,(R Z5097 u78 78),Z1181,Z1181⟩,⟨(R u102 Z1982 102),(R Z6246 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u113 Z2928 113),Z7533,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4496,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u90 Z1340 90),Z5272,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2223 43),Z6848,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z905 u26 26),(R Z4765 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1521,Z5461,Z1521,Z1521⟩,⟨(R Z2457 u16 16),(R Z7066 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26967 ok26967)
