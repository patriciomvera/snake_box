import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s15008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109959484866604) (lf 57349) (lf 57349)) (lf 93696104730989123407855638) (lf 15638241477) (lf 3359055)) (node (node (lf 7379454317793767399558) (lf 113257751363648) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 5302198343) (lf 130307833233612) (lf 1008913528579162128)) (node (node (lf 10330573028832560988168) (lf 11006631972) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 44535523156041) (lf 113643491687329514818043960) (lf 79172890624016)) (node (node (lf 128104984289445) (lf 130852890460196) (lf 128104984289445) (lf 128104984289445)) (lf 6510288921) (lf 3195157) (lf 83571206193176))) (node (node (node (lf 1409359877) (lf 1080963973643763766) (lf 1409359877) (lf 1409359877)) (lf 66524816023577) (lf 15638257831) (lf 3391835)) (node (node (lf 87420906365063) (lf 139646433427520) (lf 87420906365063) (lf 87420906365063)) (lf 99135754527527676485861384) (lf 1974385) (lf 10939727916)) (node (node (lf 122058542669966) (lf 7674485120582419595272) (lf 122058542669966) (lf 122058542669966)) (lf 132505178595529) (lf 1148555360443547838) (lf 7527172381168909221904)) (node (node (lf 26941055131685) (lf 107763548586026) (lf 26941055131685) (lf 26941055131685)) (lf 104576584825608356753915930) (lf 3260709) (lf 1080950779504230430))) (node (node (node (lf 4765048839) (lf 131948912050234) (lf 4765048839) (lf 4765048839)) (lf 35738356244511) (lf 132506789159081) (lf 3309929)) (node (node (lf 14026940559) (lf 1080976068808933452) (lf 14026940559) (lf 14026940559)) (lf 8560226109437932765320) (lf 1085498367919587504) (lf 10939727936)) (node (node (lf 10847144912192706764834) (lf 91268994875406) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 696403) (lf 8389533793) (lf 1143993478646038544)) (node (node (lf 1071961176328683662) (lf 127555295051826) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1826975) (lf 3195187) (lf 1080950780309930014))) (node (node (node (lf 79791760605869319544422404) (lf 927851479636181056) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 614467) (lf 16040943819) (lf 3277173)) (node (node (lf 1243039678253408260) (lf 116556555026516) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 12249124504285802504260) (lf 13724936103172250566740) (lf 1080987068958376032)) (node (node (lf 57728185999397) (lf 13153894420) (lf 57728185999397) (lf 57728185999397)) (lf 103367511432038938879508502) (lf 3326211) (lf 1080947480969347096)) (node (node (lf 1089971177395601554) (lf 134153572876356) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1925315) (lf 3178821) (lf 92367299215400)))) (node (node (node (node (lf 1106053) (lf 113258019799084) (lf 1106053) (lf 1106053)) (lf 105015777091751) (lf 15906676901) (lf 3244369)) (node (node (lf 1171595) (lf 1080980466318344256) (lf 1171595) (lf 1171595)) (lf 13490512007) (lf 13503521126143666995278) (lf 107212584779800)) (node (node (lf 118757524684936) (lf 14161362986) (lf 118757524684936) (lf 118757524684936)) (lf 53331750412305) (lf 17114816755) (lf 918813493921529872)) (node (node (lf 101716705222793) (lf 97867675353126) (lf 101716705222793) (lf 101716705222793)) (lf 15101272277) (lf 3375385) (lf 86869740453918))) (node (node (node (lf 4630683653) (lf 918834387595395126) (lf 4630683653) (lf 4630683653)) (lf 12416639129) (lf 62129454243913) (lf 3375457)) (node (node (lf 13892837519) (lf 927851482454802504) (lf 13892837519) (lf 13892837519)) (lf 114912455614601) (lf 7584211049) (lf 13086752826)) (node (node (lf 352291) (lf 93467615510536) (lf 352291) (lf 352291)) (lf 132505178595473) (lf 8523849841) (lf 918813497142902800)) (node (node (lf 1351139265060642858) (lf 130853293113386) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 6510321749) (lf 3211559) (lf 7527172388865490616350))) (node (node (node (lf 13355786375) (lf 109959484866618) (lf 13355786375) (lf 13355786375)) (lf 69823216705591) (lf 1049465172316979368) (lf 3244397)) (node (node (lf 936845489248256136) (lf 1144026463994871884) (lf 936845489248256136) (lf 936845489248256136)) (lf 1663051) (lf 7852679219) (lf 13087244352)) (node (node (lf 12282306727) (lf 104463134605326) (lf 12282306727) (lf 12282306727)) (lf 1744981) (lf 8121098305) (lf 83567179038744)) (node (node (lf 62125695672337) (lf 104465953177656) (lf 62125695672337) (lf 62125695672337)) (lf 15101313240) (lf 3359031) (lf 92367030157352))) (node (node (node (lf 92919001325703) (lf 109959216431168) (lf 92919001325703) (lf 92919001325703)) (lf 1613893) (lf 68727060930605) (lf 3424633)) (node (node (lf 3691175943) (lf 9372026976508780085344) (lf 3691175943) (lf 3691175943)) (lf 14027432133) (lf 2023543) (lf 123156242071648)) (node (node (lf 89464347826477860678582280) (lf 15972810772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 2023635) (lf 3211529) (lf 7527172385566955733016)) (node (node (lf 2007219) (lf 134154378182736) (lf 2007219) (lf 2007219)) (lf 1876069) (lf 3293509) (lf 8053538860)))) (node (node (node (node (lf 1138823) (lf 123153624596524) (lf 1138823) (lf 1138823)) (lf 9076626847213796245654) (lf 1892455) (lf 3473749)) (node (node (lf 1187979) (lf 1080987063388209216) (lf 1187979) (lf 1187979)) (lf 48933703852101) (lf 140203907735783) (lf 1144021517937393688)) (node (node (lf 1302559) (lf 14161428530) (lf 1302559) (lf 1302559)) (lf 53331750395921) (lf 14020088513050675347548) (lf 918813493921579024)) (node (node (lf 8560081976655523119240) (lf 114360350015526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15101272217) (lf 3359007) (lf 918821190502924318))) (node (node (node (lf 13221568645) (lf 1008906380411404342) (lf 13221568645) (lf 13221568645)) (lf 34638576115755) (lf 108807751488355205487820840) (lf 3162467)) (node (node (lf 44531361898505) (lf 1008916276016054344) (lf 44531361898505) (lf 44531361898505)) (lf 128107668906181) (lf 7584194641) (lf 112163272884288)) (node (node (lf 1400995) (lf 107761266884616) (lf 1400995) (lf 1400995)) (lf 123709085556881) (lf 8523817057) (lf 954842294161932304)) (node (node (lf 12819243175) (lf 107763951239216) (lf 12819243175) (lf 12819243175)) (lf 8389369941) (lf 3457321) (lf 918821193724297246))) (node (node (node (lf 13745036271623) (lf 113258019799098) (lf 13745036271623) (lf 13745036271623)) (lf 17114325175) (lf 7449976939) (lf 3211631)) (node (node (lf 115460667523219) (lf 1080977168320561230) (lf 115460667523219) (lf 115460667523219)) (lf 1679437) (lf 16846315699) (lf 112163273244748)) (node (node (lf 31338833174565) (lf 7674728318260832927758) (lf 31338833174565) (lf 31338833174565)) (lf 134704738771141) (lf 3187075) (lf 83567179153432)) (node (node (lf 16174686353) (lf 130854232637496) (lf 16174686353) (lf 16174686353)) (lf 942183) (lf 3277113) (lf 1008898681950699560))) (node (node (node (lf 110511187370117) (lf 1008918473160097856) (lf 110511187370117) (lf 110511187370117)) (lf 97926681115943859833552900) (lf 110016824881924623630630988) (lf 3219847)) (node (node (lf 12282175639) (lf 131949717815408) (lf 12282175639) (lf 12282175639)) (lf 100949364644900102929465358) (lf 17114783975) (lf 131954482544752)) (node (node (lf 128104447402149) (lf 96768029491236) (lf 128104447402149) (lf 128104447402149)) (lf 9076798002143725928598) (lf 3211535) (lf 918817895189413912)) (node (node (lf 16443187365) (lf 134156257230956) (lf 16443187365) (lf 16443187365)) (lf 7852630117) (lf 3424585) (lf 113254932676652)))) (node (node (node (node (lf 1204363) (lf 139646433427500) (lf 1204363) (lf 1204363)) (lf 35737953558553) (lf 6912794663) (lf 3424599)) (node (node (lf 112159850840196) (lf 131949449314368) (lf 112159850840196) (lf 112159850840196)) (lf 57729796874249) (lf 16175194319) (lf 1008913529518686238)) (node (node (lf 10551960982613777367054) (lf 15839420524) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 101553901283135817486237712) (lf 140204578889919) (lf 1080943082922835984)) (node (node (lf 10994736881380184383522) (lf 134151559610406) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 761883) (lf 3490079) (lf 918821190502973470))) (node (node (node (lf 1105927) (lf 1144014369366933558) (lf 1105927) (lf 1105927)) (lf 11585104751532957909018) (lf 108807751488355205353373736) (lf 3178857)) (node (node (lf 10035389090457605750792) (lf 1144024264971583560) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 128107132035209) (lf 132507191877809) (lf 123151745310784)) (node (node (lf 10773348923200854310916) (lf 130851011411976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 132505178546321) (lf 8523620417) (lf 1080943083460100112)) (node (node (lf 16040583345) (lf 134152230699056) (lf 16040583345) (lf 16040583345)) (lf 778271) (lf 3309867) (lf 954849990743326750))) (node (node (node (lf 40134926082057) (lf 131949717749818) (lf 40134926082057) (lf 40134926082057)) (lf 4362592313) (lf 16846266603) (lf 3482023)) (node (node (lf 10182981044251920580612) (lf 1008922872817385556) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 100344827939109294114947140) (lf 68727329300565) (lf 113262784872526)) (node (node (lf 57728185999399) (lf 11811553300) (lf 57728185999399) (lf 57728185999399)) (lf 729111) (lf 3260675) (lf 918817891968090136)) (node (node (lf 11289668611578869858322) (lf 134153170223166) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1990885) (lf 3440961) (lf 954855488033030184))) (node (node (node (lf 110512261243017) (lf 1144026463994478656) (lf 110512261243017) (lf 110512261243017)) (lf 8412634141899923931268) (lf 132507057823949) (lf 3506557)) (node (node (lf 12282224791) (lf 1728532) (lf 12282224791) (lf 12282224791)) (lf 8781650092566125297806) (lf 8121131097) (lf 684626316250775568)) (node (node (lf 128105521160359) (lf 107763145932836) (lf 128105521160359) (lf 128105521160359)) (lf 8120901717) (lf 3440913) (lf 1008889887468552216)) (node (lf 34638441930803) (lf 7852564517) (lf 3440973) (lf 8053588012))))) (node (node (node (node (node (lf 548869) (lf 112158239719468) (lf 548869) (lf 548869)) (lf 93696104730989123407757334) (lf 15638241445) (lf 3440975)) (node (node (lf 7379454317793767399556) (lf 113258019799104) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4899528711) (lf 131957302001868) (lf 107212048367632)) (node (node (lf 101715094462601) (lf 14966620196) (lf 101715094462601) (lf 101715094462601)) (lf 53331750412365) (lf 2056315) (lf 79173159059472)) (node (node (lf 101716168319113) (lf 134151425392676) (lf 101716168319113) (lf 101716168319113)) (lf 8120901705) (lf 3277077) (lf 1143997876692516888))) (node (node (node (lf 2483101701) (lf 100063611715638) (lf 2483101701) (lf 2483101701)) (lf 66524279021593) (lf 16577781927) (lf 3440987)) (node (node (lf 10671497359) (lf 139646433460288) (lf 10671497359) (lf 10671497359)) (lf 128106595147973) (lf 62129856946281) (lf 13087211564)) (node (node (lf 999903581552427150) (lf 9126969352) (lf 999903581552427150) (lf 999903581552427150)) (lf 114912858284177) (lf 1148555359906676926) (lf 900799098364952592)) (node (node (lf 59926672416811) (lf 114360618450986) (lf 59926672416811) (lf 59926672416811)) (lf 2056403) (lf 3309861) (lf 86869472182302))) (node (node (node (lf 9597689991) (lf 8053588026) (lf 9597689991) (lf 9597689991)) (lf 35738356211743) (lf 1080992019110461640) (lf 3342697)) (node (node (lf 11879456905) (lf 1080976069077368908) (lf 11879456905) (lf 11879456905)) (lf 8560262138234951729288) (lf 1085498367919390896) (lf 8053612608)) (node (node (lf 10847144904496058220550) (lf 93468018163726) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1745107) (lf 8389533761) (lf 711652312061558808)) (node (node (lf 35737416605737) (lf 129754318340146) (lf 35737416605737) (lf 35737416605737)) (lf 12986944728738600517712) (lf 3227955) (lf 86869741076510))) (node (node (node (lf 79791760605869320014209030) (lf 954873077803057216) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1614019) (lf 16846250155) (lf 3309941)) (node (node (lf 2080579607) (lf 1144030862041382996) (lf 2080579607) (lf 2080579607)) (lf 14027432139) (lf 16443662549) (lf 123156242038880)) (node (node (lf 57727112224777) (lf 13959299092) (lf 57727112224777) (lf 57727112224777)) (lf 1777863) (lf 3350935) (lf 83570937298968)) (node (node (lf 1515699) (lf 127557308317776) (lf 1515699) (lf 1515699)) (lf 1990851) (lf 3195205) (lf 100063611633708)))) (node (node (node (node (lf 1138821) (lf 116556286296108) (lf 1138821) (lf 1138821)) (lf 135802505339063) (lf 16443547845) (lf 3375445)) (node (node (lf 1400971) (lf 116556286296128) (lf 1400971) (lf 1400971)) (lf 15503843527) (lf 13503584177088541573198) (lf 83570937323544)) (node (node (lf 118759605084310) (lf 14966669354) (lf 118759605084310) (lf 118759605084310)) (lf 53331750395977) (lf 17114816747) (lf 79172890738704)) (node (node (lf 128105521225897) (lf 101166210285606) (lf 128105521225897) (lf 128105521225897)) (lf 14564368585) (lf 3424537) (lf 819742001653530654))) (node (node (node (lf 4630814725) (lf 918834387863830582) (lf 4630814725) (lf 4630814725)) (lf 101717107875993) (lf 66527500755017) (lf 3440993)) (node (node (lf 7600770206283894702214) (lf 927851482723237960) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 128106595147913) (lf 7584194665) (lf 13087211578)) (node (node (lf 417827) (lf 96766150443016) (lf 417827) (lf 417827)) (lf 123709085556937) (lf 8523849825) (lf 927820696129224720)) (node (node (lf 11879669927) (lf 134151828045866) (lf 11879669927) (lf 11879669927)) (lf 6510321741) (lf 3227943) (lf 900806794946347038))) (node (node (node (lf 11208417415) (lf 112158239719482) (lf 11208417415) (lf 11208417415)) (lf 69823216705567) (lf 1080992019110232232) (lf 3309933)) (node (node (lf 1204243) (lf 1008919574282502222) (lf 1204243) (lf 1204243)) (lf 5302231115) (lf 111830139851395719213236274) (lf 139651063988288)) (node (node (lf 15503646887) (lf 107761669537806) (lf 15503646887) (lf 15503646887)) (lf 64327135043605) (lf 8120967233) (lf 83570937135128)) (node (node (lf 35737416572945) (lf 107764488110136) (lf 35737416572945) (lf 35737416572945)) (lf 15101313232) (lf 3408183) (lf 92367298592808))) (node (node (node (lf 110511187370119) (lf 109959484866624) (lf 110511187370119) (lf 110511187370119)) (lf 46734412161093) (lf 62129722466349) (lf 3449251)) (node (node (lf 10268893331) (lf 123153624793184) (lf 10268893331) (lf 10268893331)) (lf 1062963875027697860) (lf 8121147447) (lf 123153624596547)) (node (node (lf 97318121824421) (lf 16375513108) (lf 97318121824421) (lf 97318121824421)) (lf 2023647) (lf 3260681) (lf 900803496411463704)) (node (node (lf 16443138213) (lf 129757942218856) (lf 16443138213) (lf 16443138213)) (lf 7315726437) (lf 3342661) (lf 8321974316)))) (node (node (node (node (lf 1204359) (lf 131949449314348) (lf 1204359) (lf 1204359)) (lf 9076653869361651826838) (lf 7449944167) (lf 3539285)) (node (node (lf 1679499) (lf 123153356161088) (lf 1679499) (lf 1679499)) (lf 57729796874309) (lf 16175194343) (lf 89620801388574)) (node (node (lf 10551960965571011592206) (lf 14966734898) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750363153) (lf 2089087) (lf 927820693310537744)) (node (node (lf 1400875) (lf 127554489745446) (lf 1400875) (lf 1400875)) (lf 14564270233) (lf 3408159) (lf 86869472133150))) (node (node (node (lf 1351813) (lf 1080963974181027894) (lf 1351813) (lf 1351813)) (lf 34638576050203) (lf 108807456308923179341512744) (lf 3195235)) (node (node (lf 44533509398543) (lf 1080973869785677896) (lf 44533509398543) (lf 44533509398543)) (lf 128106595131529) (lf 7584161841) (lf 113262784528448)) (node (node (lf 1466531) (lf 114358336749576) (lf 1466531) (lf 1466531)) (lf 132505178579089) (lf 8523817025) (lf 1008885489422041104)) (node (node (lf 11879637135) (lf 114361021104176) (lf 11879637135) (lf 11879637135)) (lf 8389369933) (lf 3162411) (lf 927828392710619166))) (node (node (node (lf 40133315338247) (lf 123153356161082) (lf 40133315338247) (lf 40133315338247)) (lf 140200551833759) (lf 7315742763) (lf 3244399)) (node (node (lf 46730922074131) (lf 1080977168588996686) (lf 46730922074131) (lf 46730922074131)) (lf 59928551710789) (lf 2007157) (lf 112161125793868)) (node (node (lf 22542605918217) (lf 11006148628) (lf 22542605918217) (lf 22542605918217)) (lf 118761551708356) (lf 3195139) (lf 918817891968040984)) (node (node (lf 131953274978448) (lf 134152767569976) (lf 131953274978448) (lf 131953274978448)) (lf 106994141370981130044981282) (lf 3391803) (lf 92367030321192))) (node (node (node (lf 92919001391241) (lf 1080976068271767616) (lf 92919001391241) (lf 92919001391241)) (lf 117111747322053) (lf 110016824881924623630630956) (lf 3375485)) (node (node (lf 10671546515) (lf 1144046255204139120) (lf 10671546515) (lf 10671546515)) (lf 100949364644900102929432590) (lf 17114783927) (lf 131954482577520)) (node (node (lf 101716705222823) (lf 97867541135396) (lf 101716705222823) (lf 101716705222823)) (lf 1777753) (lf 3293455) (lf 927825094175735832)) (node (node (lf 2007205) (lf 134156391448686) (lf 2007205) (lf 2007205)) (lf 7315693637) (lf 3457353) (lf 116553870213164)))) (node (node (node (node (lf 1335435) (lf 139646433460268) (lf 1335435) (lf 1335435)) (lf 66524816023607) (lf 16040927463) (lf 3473751)) (node (node (lf 1171471) (lf 131949717749824) (lf 1171471) (lf 1171471)) (lf 99135754527527676485877828) (lf 17114718443) (lf 107212987891742)) (node (node (lf 86441664369572064459407374) (lf 15839518828) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 114912858317001) (lf 140204578824383) (lf 79172890787856)) (node (node (lf 10994736873683535806474) (lf 96768432144426) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 680011) (lf 3522847) (lf 927828389891932190))) (node (node (node (lf 1006706695) (lf 109955995140154) (lf 1006706695) (lf 1006706695)) (lf 11585104751532957843482) (lf 132506789404841) (lf 3211625)) (node (node (lf 1225023082331250696) (lf 1144024264971616328) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 128107668906121) (lf 132507057856689) (lf 123158389325888)) (node (node (lf 1026913085091496068) (lf 134149546344456) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 132506252353681) (lf 8389599345) (lf 1080943083728535568)) (node (node (lf 16040468623) (lf 101167015591986) (lf 16040468623) (lf 16040468623)) (lf 1843423) (lf 3326251) (lf 1008893186003435550))) (node (node (node (lf 79790579942186610048679940) (lf 8322482234) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1441187619047669808) (lf 15906726091) (lf 3424627)) (node (node (lf 1243039678253408274) (lf 1008922873085821012) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 12249052440094493458500) (lf 13724936103172250681444) (lf 113262784905294)) (node (node (lf 57727112241161) (lf 11945787412) (lf 57727112241161) (lf 57727112241161)) (lf 680007) (lf 3285391) (lf 927825091357048856)) (node (node (lf 11289920813158002606098) (lf 127556503011396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1876163) (lf 3473729) (lf 1008898683561574440))) (node (node (node (lf 6198790635083801870468) (lf 954876376337989696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8412670170696942895236) (lf 131957302051044) (lf 3383707)) (node (node (lf 1253401) (lf 1826836) (lf 1253401) (lf 1253401)) (lf 8781650092566125265038) (lf 8121131065) (lf 711647914015047696)) (node (node (lf 128104447402121) (lf 114360215797796) (lf 128104447402121) (lf 128104447402121)) (lf 5973385241) (lf 3457297) (lf 1008889887736987672)) (node (lf 31339772796967) (lf 6778560549) (lf 3457357) (lf 8322023468))))) (node (node (node (node (node (lf 155655) (lf 112158508154924) (lf 155655) (lf 155655)) (lf 101717107957927) (lf 16443613413) (lf 3457359)) (node (node (lf 1138699) (lf 1144027563506122816) (lf 1138699) (lf 1138699)) (lf 6912794631) (lf 1957999) (lf 107212048400400)) (node (node (lf 119309428007049) (lf 14161330214) (lf 119309428007049) (lf 119309428007049)) (lf 44535523155985) (lf 8389615675) (lf 819734305340571664)) (node (node (lf 128105521160357) (lf 93469628776486) (lf 128105521160357) (lf 128105521160357)) (lf 5973286937) (lf 3293461) (lf 1143997876692549656))) (node (node (node (lf 4630585349) (lf 100063880151094) (lf 4630585349) (lf 4630585349)) (lf 11511308765289750265880) (lf 15503777959) (lf 3539291)) (node (node (lf 13892722831) (lf 918844283200045128) (lf 13892722831) (lf 13892722831)) (lf 110514274869385) (lf 7584211053) (lf 1008913531129298998)) (node (node (lf 303139) (lf 90169080578056) (lf 303139) (lf 303139)) (lf 132506252353743) (lf 1148553160883421374) (lf 900799098633388048)) (node (node (lf 59926403964965) (lf 127554758180906) (lf 59926403964965) (lf 59926403964965)) (lf 2056395) (lf 3326245) (lf 86869740617758))) (node (node (node (lf 10134560903) (lf 8322023482) (lf 10134560903) (lf 10134560903)) (lf 69823350956087) (lf 1080992019110461608) (lf 3178861)) (node (node (lf 14026940553) (lf 112158508515404) (lf 14026940553) (lf 14026940553)) (lf 8560262142083443769480) (lf 1085498367650955440) (lf 13087211584)) (node (node (lf 88859811120682653817520134) (lf 97866064740366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1728707) (lf 8389402689) (lf 711652312329994264)) (node (node (lf 26941055115281) (lf 130853829984306) (lf 26941055115281) (lf 26941055115281)) (lf 123709958062288) (lf 3309875) (lf 1144001175227400222))) (node (node (node (lf 79791760605869320014209028) (lf 1008916274136809536) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 1630403) (lf 15772246187) (lf 3342709)) (node (node (lf 3691192343) (lf 1080987063925211232) (lf 3691192343) (lf 3691192343)) (lf 13758980293) (lf 16443547861) (lf 123158389522528)) (node (node (lf 57727649128457) (lf 15570108436) (lf 57727649128457) (lf 57727649128457)) (lf 2023641) (lf 3547567) (lf 83571205734424)) (node (node (lf 16443187379) (lf 129756331606096) (lf 16443187379) (lf 16443187379)) (lf 1597603) (lf 3227973) (lf 100063880069164)))) (node (node (node (node (lf 1335429) (lf 116556554731564) (lf 1335429) (lf 1335429)) (lf 101717107859607) (lf 16443547813) (lf 3391829)) (node (node (lf 1663115) (lf 116556554731584) (lf 1663115) (lf 1663115)) (lf 8486430125394151096454) (lf 140203907735787) (lf 107212585238552)) (node (node (lf 118759605084296) (lf 14161412144) (lf 118759605084296) (lf 118759605084296)) (lf 62127843418185) (lf 139654823035114) (lf 79173159174160)) (node (node (lf 128104984289417) (lf 104464745218086) (lf 128104984289417) (lf 128104984289417)) (lf 14564368537) (lf 3473689) (lf 819742001921966110))) (node (node (node (lf 1122437) (lf 927841586850152502) (lf 1122437) (lf 1122437)) (lf 12416524441) (lf 66528037642313) (lf 3490145)) (node (node (lf 1187857) (lf 9371900862525073948744) (lf 1187857) (lf 1187857)) (lf 128107132035269) (lf 62129722695761) (lf 13087244346)) (node (node (lf 1351843) (lf 97865662087176) (lf 1351843) (lf 1351843)) (lf 132505178579145) (lf 8523849793) (lf 927820696397660176)) (node (node (lf 12819243179) (lf 97868346441776) (lf 12819243179) (lf 12819243179)) (lf 8389402717) (lf 3309863) (lf 900806795214782494))) (node (node (node (lf 13356032135) (lf 112158508154938) (lf 13356032135) (lf 13356032135)) (lf 69823216672799) (lf 1080992018976014504) (lf 3342701)) (node (node (lf 3422724115) (lf 1008919574550937678) (lf 3422724115) (lf 3422724115)) (lf 13893214411) (lf 16846332147) (lf 109964249989192)) (node (node (lf 8486322021408760414342) (lf 129751902421006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 102762974726248130400632900) (lf 7584096321) (lf 83571205570584)) (node (node (lf 62126769446929) (lf 114361557975096) (lf 62126769446929) (lf 62126769446929)) (lf 123709958062288) (lf 3424567) (lf 819747499211669544))) (node (node (node (lf 84122371432581) (lf 1144024264971190336) (lf 84122371432581) (lf 84122371432581)) (lf 97926681079912863791333380) (lf 59930162339885) (lf 3473785)) (node (node (lf 10671562903) (lf 1144037459111116896) (lf 10671562903) (lf 10671562903)) (lf 61028331806735) (lf 7986798647) (lf 123158389555296)) (node (node (lf 101716168335525) (lf 91270471270436) (lf 101716168335525) (lf 101716168335525)) (lf 2023623) (lf 3293449) (lf 900803496679899160)) (node (node (lf 1515685) (lf 134155988795496) (lf 1515685) (lf 1515685)) (lf 7852597349) (lf 3375433) (lf 109955995140140)))) (node (node (node (node (lf 1335431) (lf 131949717749804) (lf 1335431) (lf 1335431)) (lf 1515577) (lf 7047274535) (lf 3359063)) (node (node (lf 1187973) (lf 123153624596544) (lf 1187973) (lf 1187973)) (lf 44535120437257) (lf 140203907735759) (lf 107212987432990)) (node (node (lf 10551960982613777399830) (lf 14161576004) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 62127843385361) (lf 8523735103) (lf 954842291477413904)) (node (node (lf 32438613270539) (lf 129753513033766) (lf 32438613270539) (lf 32438613270539)) (lf 761939) (lf 3440927) (lf 86869740568606))) (node (node (node (lf 1613957) (lf 1080963974449463350) (lf 1613957) (lf 1613957)) (lf 32439015923739) (lf 108807751456828358694338600) (lf 3228003)) (node (node (lf 10035389090457605750792) (lf 1080973870054113352) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 128107668971721) (lf 132507192107217) (lf 116561319460928)) (node (node (lf 1351717) (lf 127552476479496) (lf 1351717) (lf 1351717)) (lf 132506252353737) (lf 8523751521) (lf 1008885489690476560)) (node (node (lf 16040468647) (lf 127555160834096) (lf 16040468647) (lf 16040468647)) (lf 794719) (lf 3195179) (lf 927828392979054622))) (node (node (node (lf 22541666230281) (lf 123153624596538) (lf 22541666230281) (lf 22541666230281)) (lf 17114325151) (lf 7449960491) (lf 3285391)) (node (node (lf 46730922074117) (lf 113258020143182) (lf 46730922074117) (lf 46730922074117)) (lf 59928820162629) (lf 68727329415253) (lf 112163273277516)) (node (node (lf 57727112241189) (lf 11140382740) (lf 57727112241189) (lf 57727112241189)) (lf 134154915848402) (lf 3227907) (lf 83570937249816)) (node (node (lf 1466419) (lf 107764890763326) (lf 1466419) (lf 1466419)) (lf 1892581) (lf 3350935) (lf 92367298756648))) (node (node (node (lf 110511187435657) (lf 112158239719488) (lf 110511187435657) (lf 110511187435657)) (lf 8412670172896167502018) (lf 110016382146554406048989228) (lf 3391869)) (node (node (lf 12282159251) (lf 1144046255204171888) (lf 12282159251) (lf 12282159251)) (lf 8781650092566125297862) (lf 1144050111280365750) (lf 10939760760)) (node (node (lf 97318121824393) (lf 101166076067876) (lf 97318121824393) (lf 97318121824393)) (lf 6510288981) (lf 3326223) (lf 927825094444171288)) (node (node (lf 134152768077988) (lf 6272640672762163413028) (lf 134152768077988) (lf 134152768077988)) (lf 7315693605) (lf 3375437) (lf 123151745286188)))) (node (node (node (node (lf 1597579) (lf 927841584031465526) (lf 1597579) (lf 1597579)) (lf 31339772715033) (lf 16577798375) (lf 3539287)) (node (node (lf 43432789811215) (lf 1144046255204073536) (lf 43432789811215) (lf 43432789811215)) (lf 99135164195684672269221896) (lf 17114718439) (lf 1144021518340046878)) (node (node (lf 122056462221454) (lf 16376291444) (lf 122056462221454) (lf 122056462221454)) (lf 123709085573325) (lf 140204310388927) (lf 79173159223312)) (node (node (lf 10994736881380117200906) (lf 97867943788586) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1007699) (lf 3178789) (lf 954849988058808350))) (node (node (node (lf 2617319431) (lf 113254932676666) (lf 2617319431) (lf 2617319431)) (lf 1564735) (lf 132506789388489) (lf 3228009)) (node (node (lf 9731956873) (lf 1008918474770874444) (lf 9731956873) (lf 9731956873)) (lf 8560262142083443769540) (lf 132506789224625) (lf 131954482479168)) (node (node (lf 1368103) (lf 9529622542) (lf 1368103) (lf 1368103)) (lf 8265082710607389065360) (lf 8389599329) (lf 79173159682064)) (node (node (lf 1071961176731369638) (lf 107764085456946) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1827023) (lf 3522861) (lf 1008893186271871006))) (node (node (node (lf 79791760533807327459983364) (lf 139646433427514) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 565315) (lf 15906726059) (lf 3195253)) (node (node (lf 10182981044251920580612) (lf 1080980466855444564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12249124497688531386436) (lf 13724918087124272316500) (lf 116561319755860)) (node (node (lf 57727649128485) (lf 12348489748) (lf 57727649128485) (lf 57727649128485)) (lf 679959) (lf 3293443) (lf 954846689523925016)) (node (node (lf 11289920815357025861650) (lf 129755526299716) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1925351) (lf 3506497) (lf 1008898683830009896))) (node (node (node (lf 7379382255801213173892) (lf 1008919572671742016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8412670172895966150788) (lf 1080994218402152652) (lf 107212047908880)) (node (node (lf 31337759285257) (lf 11006533668) (lf 31337759285257) (lf 31337759285257)) (lf 8781650092016033906830) (lf 66528306077753) (lf 711647914283483152)) (node (node (lf 101716705222821) (lf 127554355527716) (lf 101716705222821) (lf 101716705222821)) (lf 6510288969) (lf 3522833) (lf 1080947481506611224)) (node (lf 30239992635415) (lf 15906709733) (lf 3490125) (lf 139646432968748))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113257751363628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 135802102669491) (lf 15906676933) (lf 3539279)) (node (node (lf 2885804043) (lf 1008922871206674496) (lf 2885804043) (lf 2885804043)) (lf 13893181639) (lf 13503584177088541573222) (lf 1144021517400522768)) (node (node (lf 101165338640520) (lf 14966636582) (lf 101165338640520) (lf 101165338640520)) (lf 44535523123217) (lf 8523833459) (lf 79169132642320)) (node (node (lf 128104447385737) (lf 96768163708966) (lf 128104447385737) (lf 128104447385737)) (lf 8120901657) (lf 3326229) (lf 86869472018462))) (node (node (node (lf 2483200005) (lf 900819989085880374) (lf 2483200005) (lf 2483200005)) (lf 12416639145) (lf 1908841) (lf 3318163)) (node (node (lf 10671480971) (lf 918844283468480584) (lf 10671480971) (lf 10671480971)) (lf 128107132035271) (lf 62129856946257) (lf 1144021519950659638)) (node (node (lf 319523) (lf 91268592222216) (lf 319523) (lf 319523)) (lf 123709085573265) (lf 8523849849) (lf 918813496874467344)) (node (node (lf 59926672416805) (lf 129753781469226) (lf 59926672416805) (lf 59926672416805)) (lf 137453853360330) (lf 3162407) (lf 1144001175226941470))) (node (node (node (lf 11208302727) (lf 109959216431162) (lf 11208302727) (lf 11208302727)) (lf 34638576148511) (lf 8855486620552901755048) (lf 3195245)) (node (node (lf 14027202705) (lf 1144026463994839116) (lf 14027202705) (lf 14027202705)) (lf 8560262142083443753096) (lf 1990771) (lf 10939760704)) (node (node (lf 10847144912192639614982) (lf 101164599672846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1728659) (lf 8121098337) (lf 7379454317788934766616)) (node (node (lf 35737416605713) (lf 134152364916786) (lf 35737416605713) (lf 35737416605713)) (lf 123709958062288) (lf 3326259) (lf 92363272060968))) (node (node (node (lf 84122371432583) (lf 1080973869248479296) (lf 84122371432583) (lf 84122371432583)) (lf 1663171) (lf 1941613) (lf 3252619)) (node (node (lf 3691241495) (lf 1080987064193646688) (lf 3691241495) (lf 3691241495)) (lf 130306155323589) (lf 134706416615636) (lf 123153624596515)) (node (node (lf 57728185999369) (lf 15838576660) (lf 57728185999369) (lf 57728185999369)) (lf 1777815) (lf 3178761) (lf 1143997876692058136)) (node (node (lf 1466533) (lf 130855843250256) (lf 1466533) (lf 1466533)) (lf 8929278100447367282850) (lf 3260741) (lf 112155286781996)))) (node (node (node (node (lf 1597573) (lf 123153356161068) (lf 1597573) (lf 1597573)) (lf 135802102669479) (lf 15369543845) (lf 3424597)) (node (node (lf 13624500363) (lf 1144030862041055296) (lf 13624500363) (lf 13624500363)) (lf 1646665) (lf 16175194347) (lf 107212585271320)) (node (node (lf 3959676955) (lf 14966718512) (lf 3959676955) (lf 3959676955)) (lf 44535388905489) (lf 8389566573) (lf 900799095143661584)) (node (node (lf 128105521160329) (lf 107763280150566) (lf 128105521160329) (lf 128105521160329)) (lf 15101272265) (lf 3522841) (lf 86865714036766))) (node (node (node (lf 11074084997) (lf 1008906380142968886) (lf 11074084997) (lf 11074084997)) (lf 101717040758936) (lf 108807751488355205487820872) (lf 3514795)) (node (node (lf 26939175854089) (lf 1008916275747618888) (lf 26939175854089) (lf 26939175854089)) (lf 114912455598217) (lf 62129722695729) (lf 109964249595968)) (node (node (lf 1368227) (lf 101164197019656) (lf 1368227) (lf 1368227)) (lf 132506252353741) (lf 8523817073) (lf 954842293893496848)) (node (node (lf 16040468651) (lf 101166881374256) (lf 16040468651) (lf 16040468651)) (lf 6241820749) (lf 3326247) (lf 918821193455861790))) (node (node (node (lf 1122313) (lf 113257751363642) (lf 1122313) (lf 1122313)) (lf 12819292319) (lf 1925227) (lf 3162479)) (node (node (lf 12013723795) (lf 9371954909019137376334) (lf 12013723795) (lf 12013723795)) (lf 15772278987) (lf 16846348531) (lf 109964250021960)) (node (node (lf 1384489) (lf 134149948997646) (lf 1384489) (lf 1384489)) (lf 102762089264516544363790356) (lf 3162371) (lf 8264961083723387158552)) (node (node (lf 16174686377) (lf 127555697705016) (lf 16174686377) (lf 16174686377)) (lf 843877) (lf 3178809) (lf 900812289283194920))) (node (node (node (lf 92919001325701) (lf 927853678659469376) (lf 92919001325701) (lf 92919001325701)) (lf 97926681115941660810297348) (lf 68726792233005) (lf 3187075)) (node (node (lf 10268893319) (lf 1144037459111149664) (lf 10268893319) (lf 10268893319)) (lf 100948774286038799349235726) (lf 17114783987) (lf 1144037463741677664)) (node (node (lf 92919941079177) (lf 93469494558756) (lf 92919941079177) (lf 92919941079177)) (lf 2023575) (lf 3326217) (lf 918817894920978456)) (node (node (lf 2007225) (lf 130857722298476) (lf 2007225) (lf 2007225)) (lf 7047258181) (lf 3408201) (lf 112155286831148)))) (node (node (node (node (lf 1597575) (lf 8322482220) (lf 1597575) (lf 1597575)) (lf 35737953558569) (lf 7449927719) (lf 3408215)) (node (node (lf 1679505) (lf 1144037459110920256) (lf 1679505) (lf 1679505)) (lf 57729259970569) (lf 17114734831) (lf 918841536971112478)) (node (node (lf 10551960982613777399822) (lf 14966882372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 62128917192721) (lf 69826975227967) (lf 1008885487811166224)) (node (node (lf 58827831877675) (lf 130853024677926) (lf 58827831877675) (lf 58827831877675)) (lf 761931) (lf 3473695) (lf 900806791725056030))) (node (node (node (lf 13221798021) (lf 100063880609846) (lf 13221798021) (lf 13221798021)) (lf 67623924949035) (lf 108807751488355205487591464) (lf 3309923)) (node (node (lf 1225023082331250702) (lf 109959485259848) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 119311039013001) (lf 132507192074417) (lf 123151745286179)) (node (node (lf 10773348921001831055364) (lf 129751499767816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 123709085524113) (lf 8523751489) (lf 9371954874934276915216)) (node (node (lf 12819243151) (lf 129754184122416) (lf 12819243151) (lf 12819243151)) (lf 778319) (lf 3244331) (lf 954849990474891294))) (node (node (node (lf 40133852274697) (lf 131949449314362) (lf 40133852274697) (lf 40133852274697)) (lf 139650796011678) (lf 16040960235) (lf 3342703)) (node (node (lf 1243006692703223812) (lf 1144027563506466894) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 59929625468997) (lf 68727597867093) (lf 1144026468625399884)) (node (node (lf 31338833174537) (lf 11408850964) (lf 31338833174537) (lf 31338833174537)) (lf 134154714497220) (lf 3252619) (lf 900803493190172696)) (node (node (lf 32439284424723) (lf 129755123646526) (lf 32439284424723) (lf 32439284424723)) (lf 1925349) (lf 3375425) (lf 918826691282436136))) (node (node (node (lf 110512261177481) (lf 112158508154944) (lf 110512261177481) (lf 110512261177481)) (lf 7822338331541218279556) (lf 132507057873101) (lf 3416479)) (node (node (lf 10671546503) (lf 139646433460344) (lf 10671546503) (lf 10671546503)) (lf 8191291231262545068174) (lf 8121131113) (lf 13087244408)) (node (node (lf 128104984289447) (lf 104464611000356) (lf 128104984289447) (lf 128104984289447)) (lf 5973385289) (lf 3375377) (lf 954846692208443416)) (node (lf 1499191) (lf 7852564549) (lf 3391821) (lf 131948912050220)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008906378532094006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 66524279136281) (lf 15638257863) (lf 3359067)) (node (node (lf 9961593089371192508422) (lf 8322482240) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 99135754527527676485877768) (lf 17114718415) (lf 1008913530189774888)) (node (node (lf 122058542669974) (lf 16376389748) (lf 122058542669974) (lf 122058542669974)) (lf 132505178595533) (lf 1148555360443678942) (lf 1143993478645547024)) (node (node (lf 128654337392778) (lf 101166478721066) (lf 128654337392778) (lf 128654337392778)) (lf 614427) (lf 3227941) (lf 1008893184392560670))) (node (node (node (lf 2617368583) (lf 123151745286202) (lf 2617368583) (lf 2617368583)) (lf 35738356244535) (lf 132506789388457) (lf 3260777)) (node (node (lf 11879456911) (lf 1008918475039309900) (lf 11879456911) (lf 11879456911)) (lf 7969930299079227113608) (lf 1085498367919587536) (lf 8053588003)) (node (node (lf 56628540137479) (lf 90169483231246) (lf 56628540137479) (lf 56628540137479)) (lf 8855446076609772716176) (lf 8389599297) (lf 1143993478646005776)) (node (node (lf 1071953479747289230) (lf 114361155321906) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 2089183) (lf 3162419) (lf 1080950780041494558))) (node (node (node (lf 79791760605864921497911300) (lf 918844280247222336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 581699) (lf 16846282987) (lf 3228021)) (node (node (lf 1243039678052057092) (lf 1080980467123880020) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12249124504285802504266) (lf 13724936101522781798484) (lf 116561319788628)) (node (node (lf 31338833158153) (lf 12751192084) (lf 31338833158153) (lf 31338833158153)) (lf 581655) (lf 3318163) (lf 1008889885857677336)) (node (node (lf 12282388627) (lf 130855037943876) (lf 12282388627) (lf 12282388627)) (lf 1892547) (lf 3547567) (lf 1080956277868068904))) (node (node (node (lf 7379454313395251101828) (lf 1080977167783411776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1630279) (lf 131957302051020) (lf 918841536031588368)) (node (node (lf 10330573028832560988180) (lf 14161313828) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1712209) (lf 8121032761) (lf 79169132527632)) (node (node (lf 97318121808009) (lf 129753378816036) (lf 97318121808009) (lf 97318121808009)) (lf 8120967257) (lf 3178773) (lf 1080947481775046680)) (node (lf 65424633258023) (lf 16443580645) (lf 3539277) (lf 109959216431148))))))
set_option maxRecDepth 524288 in
private def p15008 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc232ac3b71469193e1fb8a148c8f104c5174643864229122f9c3b5148d177e0938a2688f7116423d41d982560762232c15b0be504960928464822f0ee408b41db8256076a0eec12b03b9050e0938142828f049c0a3419b8252066a0cec129033909b612e826c84df0974137427184ba09c2177c3b705dd0d361a0834c82370ee408d41138772044a08cc3b902310bce1db82f285e30edc1784137824a04da2dec5df0b79155633385548c4319c4310408f8ce2023a31bc6710cb9178e33885e28b0319c42c046338ce2191a2fdc6590bf515ee32c857a8b6319642d844cb8cd6132a30bc66b0c2d18c633586688c3719dc30d45f78cee17da30ec67b0c3917562ea86568c4f175432145eb8baa17aa2b9c6270ae515b6313856c8ba319542e845838caa160a1e9c66f07a5153e337854e8c4b19bc32744cb8cb6132a1e9c63107a5188e31b83d28c4318cc1e943a18c4a0e8230fc6230741187630f83a08c3718841d043618c360d8230cc61d06c1185e30c83608ac3185c1b040078ac2001a2acc559000d15562aa8006945310540a2c1270289045607383b90229286e1c083c3876a0f0a1e5c0ed023d0ef61df8a36868f00a450d427b825228a2050c3c1014109d613182748277098c13d40d1868e0342096c12d02750536097814c86af0eec1e5434386860d5a1a9c34306a509de131827684f3098c13c42f7877a0bda1e6c3bb07990a36132828c833f04c40cf42f9877a0be217ac3bd05e90bee1de82fa85fb0ef417e451f877e147a291c3bf0a45078609981e0823b0f0408e411f8782047a090c3c1024114861df85208a4b0efc292432b871e0caa534c0950122299e00f80eb0211293e1dd8a4e94cb1fe43fb853b0ff5048e1e0812294a30efc24b82510a4928fe1df8a50946b044c1cf82ee8c570e041da81010c5628d2129c3bf04a628fa531c02d00f51ff63fa87fd0ff129860728202946f13c451b47fd8a7a1fea33cc52b0ff918be2e485928bfb19e431785fc94930eec5244a5f85020b6c14e85ef8bde17da2f8c3b901c604522eec66b0be116662cc85dd04b5283612a8a0c8b87199c2e14a4b877e125428f836d014a292a52ec6010bd90d3e1a0834e94b718042bb455d800e189c2ae4a5980ea0ce40644a5780aa0402528c2ff06120c443f88a510fdd29161438a448afb177c2be46018cf61802506c3bf141929562c585d894670d0c5194a0d892e148a21cc32108710e460788229021501b61dd839080cf01b4033801e8f970d0c50645d38726042a2e5c2010472172c2e4c6770ba50f2633d85c887230e441e4449b89361f2230ac67b0c2a0d823e4c4ef09e20f9a1e2c3bb066a0e3c1e246058cb218123e3c7c90f8e14fc3e54a5380ae0402528c495050e0b3417a4a4f86760f2a223c421088d293602b892a94970ca417d4a49865e0f12523c37d06260f0a2cdc5df0b35173633585cc8c5718ac2c5c66b0b15197e333865e948b125417a4a438a1614241f3435586860d52520c0e7147528fe07c811e81ff043407f449d81c628ea041c3bf04aa125c2924081810200240414491893612741f3448d891a12441f340a181ee0282316c62d0bbb18bc2ee4a3d87760f2233ac6770ce928ee1dc8241021e0452306c60d0bdf19dc2f7460f8cd6183a51cc0ed021528de20d851e8b23164433d85d6878f0eec1e34a3587020f0a519c27306a5109611083870201108e212842306e101360978425009928c61fe84448547100415184488b7f04c42df4199824a08c40d28198945f14542548486945b12ec1fe842102ee1112515c1f709fa0892514c455144f021c0cd4a25941e16722f4c6270bd1288e2d3859c88fb0ff423e83dd088904e6092813885cb0b941d3466584ba0d2c137404d809a05322b1c5630cc918f6333863c88af115c23d45538a26121a2a7c54f000d023e2a980068117022c047819f08c60e9a510c65d0ce218ea50fc45b0901287604683a708b2120250dc25d07ee0d2c13845bf8116067a2c7c66f0b7d15962b2858e9433137c06f855f8abe198a50bc5c30cce16da13ec26304f9285612e827109be19862f3864d8caa19822adc41b0889154606684c9025617842f385510ab616fc2c1866103b6137410f80dc8b6716cc33785e08b57158c32645a78cde169a2abc5570b550666229819888b7116422d83a68b6b19c42da4a11825a103450841d9819a07622e7c5bf0cde173a2c2c263006e103c13c4141824e05022afc55f0b09284e0968403142300cc09d4a0f8cde16ca2e0c6710b810b1e095815903f60b1c00281da941b0e2c1aa45e58cce179231ac12d006e103c09d459f8cce167a232c3f5004e04e2047c465011e067a241c5570c6a0f4a1e3c389078d11fe23f83d70905282e094803f028528262bb8a078cf61642502c3610b2a19ac30c4a018a7621aa4fac53b0a4e14fc44e45f3807a10540a144618cb217ca226c3bb071e0cdc1e340a181420472225c44d07aa112a21cc3bd14010ac60938125025227d2151c2b105460dc2163c41502890b061638363058110de230845f074d0f3e21c83cf086d0b6e16582da8a330efc1b88519074d280e1de8287059a0c6c17b4a01850e0bea195c3bb06560f124ffc101021b164433d8588820f04341b3810693fb104c22a848893f70ffc22149f980f20b0a4fbc08d074d) (q (ReplayFast.packedGroup 6 0x8c1fa81368e9f086c110874e93ff103c09d462f8baa16ba1a9c353144e0d5202cc05908490a1e14382fa85370a04180829c847710b4165829a8227038c4ff8112812718bc11d406f845a041c037806901a2024a562c023026d01be037810695672acc08b4149829213cc12882129587163c0ec4aad84e62ab2523ca470bad2b061358379075e0d3255fc59b0bfd2af623384c28ce32ab4131867086bb027416583b30772043c1208505022e0d6c2c9835d0c350a6e140829a95770c141774a2f861e0b2c5174ab986d2147a55bc30f017529462798a509567282405b435b87720b2c04e8305087e044c1ad8a638c36164a335c2cb00c5139627283548abb15742d644f58bd209ba221c42302990e5e1ef83e309ea0f72133c3e307c2099c55942e187b60f7c221409182fe2842033c09100cd0b7616e839705c10ab6156866a948b010c03d4679881619e23fec0e30ff928fe2028407068518761dc861c85f31f2c52242cf892a0b3a052c499014a0be2190c4d701810b3e2918321074a0b3c21e8a3e89df13bc29242df88de0b7a52bc04700fd29162c28342858b0e341aa428985120b1221fc2cb013a044c52282ee884b090407185f1021a109221dc43b087e290a1eec265068a0dc2075c3d707ba1122068c0eb01a11fc61b287f08193074419480c88cd304cc0978210858b0b1415f840104f915c6021802d00fd0196556838d06aa102c2b8827880c70d041d7861a8003018c00080648c3b043c30e422b84a213cc078822b0cd101ce116807280d703bc035810880f301e4116810685f7029424f82fa849f0e241aa40f981f2093c08f434f875e0d3a124c38714ad022e098808a848b09141244a35870e28d2321c17514c5148e1df864289e30e241a944ef89e213bc521848d0a452ad61318352866f0cdc2a2853d0d890cde364854b0ded01de131826507be0f6c1c78337057a0afc03b8444956714341d34ab186ee0e0c36e4aaf82fe04b2555c339155527e61c9826304ca11044fc4aa789e62a9a556c38d06a52aae131826500ea0e4c15f4aa584ce099453343e787ce1ad455285410ded2aa60c08a12954f03c41b84aa587ce1b9435ac5490a8e1aea249c6b104d61ad2247c32706ad117e20d845f07cd1196249848f07cd049e09384649447288c09b4a638186298a550caa112052a8e2c0863a9543243c0d0890a953f13240ee45f1821e17c254cc403030e00bc096417b82f62a6254ec4bb03a52a6e29588928d971b2c35d85310d8916de210814c8b3f09ec2db859f02492a66210804702992a5e2288474952b0bb44fe478f8076017a30fca230c3d09361fc84c909b5092612682490f1d2a46043819a828b00f40a248ef8a9614fc477461f807e2a42265c4cb0c3d2a4e01f81429523105c0a14a8f882a050a538c62906eb0dd45384a8d82862a2e2198a898c4e16ba543c2af0b0900c61598401006204ea060c377018119c61c6835306aa102c04a8097012209e403a867102112a164b9898902aa2702541c4f713050f3618e83cc950306944b34617872e0f0a1cdc5970c0a16541dc809d0502185c1cd82ee9467125c292852306ca13c41a983550816290a1c5c38b146515c601a83528a431f24292449b8a42126c2914321864212542624007800e10ca090c5e30ae103de1d2852281e703dc07940a38146048253fc0a302450d861db828106c10cc6198835681830ebc13580c081ff038c07f85f08193029406442b581ce03943a142a7856a0a9c1b8441f883e10741b84a7d89ee0f3a1a7c26b069d0c96192835694f70cbc1ab4a79801601f22fdc5fb0869295e1118a5694ef126418f82f894c7011c5314a75892e1492003c627000d29c61d483c294cf125417a4a659486147a161c40705850e7e02a82230c550bc604e839f05e11ff604e81128497043c12543178ffa01b418b4a2f813a28ba060c34d01820b8230ec5050c39291e50381168ff7102c13a47f981de01fa3fbc28705e91fd6165861c8fe700d413b47f186de042a3a4c639086101ce03981068dff103c13e467b86220f0a33cc03504f90456123810f022919c60778a66873f0e7c089466f86da0bf2125c24b0be1197601a8278862f1fec32e83170fee0bfc33783570fe919be33d86790dfd0c5e17f867b0dfe0c5c18a866f0fe919763a4865d06e60e0451e87f48cbb1fec33887f30cba1fd43f7c389147919562c586548fdb022404c46718ff6299453883b10ff2291c3f687fd06ae0cbc19287ef0fe209ac1408671069929ce1b7811e85ef0c8417b47f989ae1fe2538c67b0dfe1d2402b87ed148f0f145234a6f8502027432a85dd053d29b61c78a3c94d70d7c0804a478cba1fd2522c6050b2d18364fb809886c30d84230829e83bf0a84306834c81eb03d40ef46558b2a180c32a4a3f8f92147a51bc02d0132004403e42f7850e0bda049c093003d19e618987ed147e19e251ac0e5043e0402517c28105dd17ee310863a818317ec30840a1814203040488095145d19ee33d87fd0676299216dc5f705b50a6e14d85ef05b128be08e80f381e6007a337c66f0fd9077e0ef80d0944f102c13c4a15859a0bd233dc3570ff919de1cf82ee8ce3183414e46238aba188a337c38f079919ae20082788cd305241094667885a0a8232ec53d0ff1196e2a7857e8cb30a1c15e46578092) (ReplayFast.packedGroup 6 0x153c04381ab13550a9e0bd820903560daa103c4bd054e112a0cdc19f099206cc06681b10356081c0cd89091216108402682a31342009c287834b07e2083626480cd143101361b3820d0099066e56f8453034a167450781990336021c4a44207927e25dc4b78453040d0dae4c189d913562b7c512819886d3171c2b182918a1e136a0cfc19f036603341ff83fd13e2253426481b1035606d44eb89a713de1154103c0870462067450b81dc833f06cc2108a2d129a111422484b7097a0f1421c89ef13ca0bb40d88a7513ae145446b88850a96233a045c17903e2022c0b4c99507fa12ec23d8a5f033e11f419583bd040d022e04581ef1331022e0bc81f1142625b40138169132e11441fa82910b4a16ac252850f08e606940454291942625b456f808b930a2414483808a840f14d447489c90a8e14bc44b4169883605a20f8c0eb02f225644c38207052208140f889ac852310842018449029a01ae035822e83e3100c2108449051e243c48681f7041a0a8c4d88029019a07c44dc85b907ee0d2c27a85c4809b01340a6804b06e1081e4ac8971004e261c210890f121a03ac0bc8207029a08bc02580fb00d60a8c22483e907fe0ff414881e313590a460ea8ada840f1084487890d03ee083410282a3135a26c410381ef1371081e1fd80cd004e0d2c26485b90b8a171c2c785e90ac616741a3826f09be04e4147846f08920ff44db40eb82f20d941b780eb041e2b5c084822e837f168c1a584f481d710741b6836f06ca05e44aa8987033e26540758109124e00840b4899708a20a4425084bd08ba263c0df863512da0fd411781f7040e262409c80cd0b3a07bc2c785b9133106fe1b583690c6a06fc4b6445d9322249c13483f3052a0b5415f826d089217a41ff864b13320ac62878470852310741b683650896111420082bf035f031c0e94169833e265425b844b088a0a3c1f4840308020ffc4b6898f13320d2c13785e90b462b7c0d7898481d705e420e8987033e26544aa80eb131e05a40dd84b7035e25042258445130a0ae420183ff08a626444b6899905aa06941a385b3152105a60bc89870186074c0bc841d130e067c4ca899708a200ac4c680eb131e00a406183f3009e13a410a8427094212f44c88a9905aa14544b682b1152e1f1c322864902d218942f285b1091609b41a3866d060e0a44280870085630dac1b481bf834a022c4c2419f897628c2015c1b7037200aa0bcc18b02f2261a0c7c33702631aec376853f0dc903ae1598acc80e3187c09b402b95ae10740c7819f005611141eb85bf03a606fa015c19f031e2b5c105822f03da07bc0f180fb01d60a3c15c82b300e204c40df8a9d1296063c0df8a9d005600a4158897f130625cc1f9845c856300a412e82b107f6177c4f889c3134e26544f7894d0992033401f841708aa021c31145df87f600a42ef899d08ba26aa2efc3fb005206942298adf0b3a168c50785e9033609b404281ad85a20262015c9530056177a098c1ad0262130a2efc93d12aa06fc4ab8a9d0bbe259a075c19f0416063c0f181ef03da08bc07d8ad7083a03ac2248acd00160fa41fe802d0b7e0264168894b0c9e255c4b3895312aa24f401585de8c9f00a456e864f13e2270c1a580cd1405193e014864f15be260c22e897295bf0694092464f805226744d5850f0c9d2b7601485a10b46160c2f4801b068e271a4a5c97913ba252c4b0898f1342009c2efc1a50bbd067e0c78ad7041608bc03a819f01d616fc0df4adb936226e44d68959136e1176287855e833f01d40e8844a80170044005807e826304c41b783fd08ba067c00e811d0f92095a39bc7370a6214f43a047378e6e149c39a4ad98022002c03d45df87ea04e42ce8a0f08a6177a54bc4a7152d2b5e107817a95ab291402183cb01552b4e08282bb01012b4606680dc8b7313240ed457387f2009c09b427b810e09ec04f85730b7105160fd8144959f054409b4acd88021122529c38514a5298e1d5831114351fce3f989308ff3042c3fc810694bf12ec225455f819a0d2c26480dd0abe137a501c0dd14ee09c2327c34b0992193a00dc0cd01ad003600d800d013114d629a8a030a6e15344764a0391ca14e447949c991d22274298889091d314cc2a4854b11d114d629a8892905b0b2c53141458b4e163c0a283d103b519664e4899f046226ea242c3eb082a0a64256843288c70fbc093826d0bc616a21ccc4d70a0106460f6819086b3118c0cf43239306254c1a5897881b3196c06c431b8636196208bc629022d046614b826c822f046408b835907310bc604e8a070c020c8c11e8525090a0bc2295c52b0a8a280a1a7c377069d15c605e857080d70e4c035439b860e0e6a0efc37703bd19be1808a5e8b2f2944416437d8cde1492173c4c505ce1302189c37d062602742cb4a7186122b2c53845978502165a565c3090645280e44f853911ed150644f8541113114d64508535113114ae450852b113d19de50181bb0c09087602a821d02010c8e3008a07013a046408b835f0ced0a1e19182868ccf09ac3334ac9838e02da13fc27f14cd29de2c185e6857b110415e47f7859a29da30bc5e30c750bc6178835f05e51816166831b0fed165e2cb8a070c0a18a430b82ee89330c7c24c84c28cf70eac33d439987320f0a382ca510e09299e166831f14cd05261138148958f))) (q (ReplayFast.packedGroup 6 0x9b20a9c02d01022b6414782b30132100c09bc2d104d9042e061802d026e2b3c0a78161130a26940bd80470c8603c403f82bb0215046620a8413130a06d44d4406b8062063415982c50101008e09a815307f6057c233806b0806008c0d281a713360fd4563859d0b42168c2c185e90ada01344d181ad04da046414789a5097a255c1a389ab07fe07a44ce80cd028a26140bb8446835b057c01183d701fa035c070800504d601820a9c467026a01ac20181a507ea069c0f781e307da0f5c0a9899d0ae60d2c26485a10b4619342f484df08de0d1a035c1a5034e119c0a9806b07ae03f44cf81ad03de26aa0d6c1a7034a119c0a9806b07ae03f44cf81ad08ce069c0d2815307ae15cc2d0864d0b3a163c06685b903ee101c287824c880f119c0d381a502a60f5c4cd806b01fa267c07d822f031613dc1424163819a2a7a035c1a512ae06941fa8467006a008c035813682a7058c0af8153134a012c4cf406b8b42168c2c1856d080a0a3c070834900d609dc142813f85d204fa202c061000a035a201c3d912f10fee4ba81a5133d0fde2f1862704da11ac21943ed935606944f843e99212069448c43d993ba06944d043d79502255a142c9a5034a27aa13ec40104f300d413c87cb04f907760178aae838b25dc0db893e833f067c0dfc1ef1305067e1f684f7085d04fe14c89a281d303a44e984ff13d903a627d84f7139d02ce27e89a480a702bc0298aa101d204fc50f80b3027f24340d088fe816704fc20380b312f206844d8413f92b206844a940b3880a0ff41f48029016626e44b889b5027e24ac0b1819f052e06fa09fc34b005200b404c8011027e15cc0a7800b15b20a3c07d866502bb29dc070413f869600a42d085a30b0617a4070866501f60a3c03e40b388fe28fc203840507fa0fa40d0897d13060c8c08481c5027e249401680b2827f00a425082970cca17a43208a7c816728fc203840503420c8c08481c513060ff44be847f09420fa41ec83d701321834044893f016625ec25a898109ee115420984310c7218942a9850c81d3014c55080af1212266c4b78957004e116c24083e907fa101420389a5135626840ae834b026e16842d185830bd2038433280fb051e0a5c51b892880a702bc01984090132014c48589091439014e0f980af081200cc04c848108b2113c17c86ff00a6245448b89f680a7014c0f38913122227da029c08501d2014c48f891d13ed03a604688f911f60e9a029c4c907ee09740948029019a0d2c06f81090afe161c507858f0a9e0f4c2f58563033a076c074813f09da0a141a3866509ba08c41c18053061e10ac14f85ed079213ec10140af87f6100c4d38129034225fc0198967013207cc04489f105f2079c4a686ff1386277406684c904ba0fdc1a580290212037c057857f0b0e24dc2c785eb0ac62a640ee866509ba27ac0cb842b07a5100e0d381a312de00cc4ab81f305f226ac1f881e7133a100c23781ed133e1bfc4d0834b005215441a3440392ae0be44d5820d0dfe26821fdc99b136e06944b8803312b21074201846d03ce07cc4d689b905f20fec106c34b00520832201c03303ce07b42018877135a26bc0fd8219042e261c3b887d702de041a20ec1f30a1e26e2201c95903ce07cc4d689b905f203342dc85c50bd20d1c1fdc6ff13610fe629f88c887df295412d43bd805a01f210dc2410436166408a437d88de0b72179c281060e0bca16fc2cb05bd03de07b837c8737096c2c8849c86d720d4410853f10650d861b38a3c82330fbc08c431982862a2421842eb92420a5c4a8427388ae09cc17542a78a8214f42a3889a8547112c0c5818d020d0a3627580e7048e0e0c04e810f0736046a13dc6f30a7e1bc2104c255079507c61d982de83cb0efc55341df81de195a0d5c2a900920a320cfc3f91589066602b842482f30c3c13581de82d308942e785b8827300841f68297069609bc30b843482570a041c383610c3213fc2b28a528213042438a41258bfa1442084c7310a7e1cba075c6a10d4613bc40c408b87ee0662035c4010275013616a829504d9012e0bc80eb03e2284c045812b009a05a4210819f02f616dc0d881ab036a0024008804b00d6112c2248acd094212f40e88a7507d20ffc1178109071a049409c8977124a25e4191897b0a2a0a544564139804e04e40d281ad83c6267209cc451027216942d581ad08e904964c089a9127227cc4ef89e7034a0a54092419f836608144b98945035606d44ce89c5034a167a0b4c1e3131104961fa8027037e0492026c12b142601340b441998696199433084e082430d2c332866109b901360d98421145a25fc4e18919123625340138205009a05ec2db8207054624dc0d581b5007227944ee89a713de079414a80b107f6021c17689f1013e0484332412b9426254c4ad8955040a04ac0cf408b82f203ac0f88a130116254c4aa8199033f28b44b3419b894e066a0ccc12b0412257c1fa88f911f6108402681ab036a255c4b481a5033216ec2d588f911f6081c151896312c20b5454b412b836624f447c88fb084201340bd85b7124606ac0da803912ae25a410381a512c602c4176827a811705e407581f11426022c0f7812a83370bb418c412b833e06cc21080cd0256066c48e8983129e247c02682a3004e0fd44f0825d040e27a416a82a7127600ec14a826d0bc2) (q (ReplayFast.packedGroup 6 0x15fc0f4801b12e505f60948a0f0c4a0f4c0ce8487046208cc28b84ca827f0fcc09f826c82db007c011813712da0fcc16881b1036a25dc4c0813f026609b209fc453027317843128646826f007c09b89250217056c0854137826e105400f8023000a109c061813912ea030c068893f03a600b4081813d120623fc1f9811d12a604fc16882d5013225ec046800b09720adc15481c106e20596105851904ad04fe01f8087027a0974094826d0bc2169c2a78a0b019a078c54240d1805a030c0448571037603443028098827300b420a842704d208540ac8151141624fc04485710086291404c839314720c6c0554137803e04ce0148952800b008c00f8005004a00a44a98137034605fc0994137834604fc49540058046068c00f800507a2105409c8971130e05b40b781f3135e04dc4954139800a10541e8801f02aa04e400f8005082a104c4b681b5130104e60be816b131607cc0348998826f01a44dc4005829e008c0d1801f02ca001409b8971027e261c099816d03e626bc4dc84fd0272256209bc165000a053c1f9818302d6057c4a084350066022405f863b0132178c09b4183803e0594002893f02eb06cc4b64165829e05441f9825d004604a400f80871416059431c863b0c82178c2b6826f04da0b440ba8155007601842a780d312aa05ac4a94175829e008c0d1801f12e2261c029816f015a1e3c4954165829e0fcc0b0c4ab0865057e0be816b131613f40f9899882ab0554493816b124905560ba817f12d905461f985a907ee16ba002c14f02160fcc01181a3003e04cc09f817f031204d41fd82d104da17842f385e912a6169c2c186410286050421a8005043e035a09fc971030607cc09dc9af137204844ac413582fe24fc01680c30fd904ce492892b02fa24bc0f9893b1246048627e808a8217105414b802507e6118c093846b1515022e01483f30166022c09085e908d20f44320842e817b05643ec40718c7618dc148406989fa0fcc012816700d209b4237846b09b628841e740698bce17a4326864109b611a41e7402380e226841f98023051e007c034896e816700a4332406980d200a44ab407180460a3c00f896f081e18d40a780b3133e01c44948a9903ba05bc4d2899b130a0fac2578415086618e40f981e70b4e163c4d5899d09920b1a038c0b3133e007c4b7807103e626aa059c01f03da25ba038c01f12de18d40a78023051e01c44c2816b02e2266c4d284af09fa0f3c31d864112ae16042b6802101fa1012038c01f12de18d40a78023051e00f44ab802101fa01842b38071004f03340a24023803e25bc0118929004e02cc0a7818102d605f44d28985133e02f44d08037081e042c4d584fd02761614162895701fa04fc3b5410b806e103c09d834903d6255c4ce802101fa033456881450afd02f6013801f12de02cc0c089a500460fac4948297004a01a60f9806912ad02ce00f896f0166284c4d240b3804624a400f896f0c6a268414b802512ae18d44d083f3142201a64d5834b0cca079c0f6899d0aa2267a013c0231252007c4b7899b004e284c31a89a5134207b414b816512ae267c08380fd0e8d009e0a7801f12de00cc0f989ab07e2008c49489570042009c4d089ff0692079c0f6899d133e033426480fd01ba15fc2c381450ac6261426e81710165009e010801f12de266c0f989ab07e20d2c01385e90c8201a44cf855100e3079c4ce4069829e05b40c28985134a105414b84af0865009e010801f12de07cc4d583f10cca0d1c14b846f134a06144cf81e701fa157c4ce4023803e25bc233802f153226941f58023133612bc0f989ab004e053c0b78183130a267c20a84fd086218e431d85a70bc62a4c4a180bd008602bc03e82c505a227fc4ab83471341009e0f989ab1532269431a89a103ce07b44ce8957133e1324014834b09fa1544090834705260b444d180c5015d008e00f896f005e07740bf840d081e26ac4d080c30016020404c80fb05a2255c1a380290696057200fc46707d2069c1fa81a51216266c0118929005a030c034818903a6040c00f807f010215c401c8049008e04141b8898507ae009c015828502aa10545118142805712dc015401f805a266c06181890206074c250890b07d20a3c03880990cee007c06889851286042c4d28ad30231040e022810300f503460db8ad4803f0624016812f008e190c08181050886081410780d107ba007a038c28f1336062406181d30942242c1f48011011a022456c82f71286040c0828119050a042c4c284430846083c1b881ab00e1046625b82ab00960dc409e802b80560702038c4a1084e01c44c2810b82aa105401f8a8c80e306d425f4069834a01a4013895680d306944ab813507f606940118929034e266c1fa8467021616742d085a30b4a169c2c185e90c4e01c4142816100d20a3c0998119086504ce14781a5004624a41fa846708d612b413689a3055e0f62034c0c3005a05440ba8985082a01a403e8039028501a60ba8985082a00b407d80690266022454989428267006c06b899d01960014099801f14520f8c0fb81e082a3030c016807f0072011c547898480e30fd40d281a71336008c494813507f6042c2d185e9018600b4233818d02a6057c03f8571008e250c4c282a302a201c425b89a882bf0694011892907ea04d4233828f05660ae420189a305aa) (ReplayFast.packedGroup 6 0x190c03f8105054a0dc410784428017062406881d3006a040c25682ff120623fc1f5842708a6119c02586450c72018c1478081001601fc0828099002a077c168802508e2133c25f826308ca102c287898280c710540cf404b927e00fc20a80870b4e283c3128147033a012c54a89808097125c0dc897702460914123823f0f4d011625683eb008a24fc02581b312da013624286390b4e049a025c15b02e90116027809b010e00ec058804480930fac05680c3017e031c492893f12f6021c01d84ad008b01144c082ed13fa012404f4045924a24fc14c802b036a25b2015c41502b610cc5448a0a800f114c00381ed12e225f44bc818b080201144bd81ef03c6260c4a9804b12e600f401580ad017e24fc0438063009a156c4c0404d894e0132031c4a1096e2604026c41705da027c24480498baa15d2015c4c9019a0fc447e890108a604a40e984a1096e260420b850f0052194c32885c30cbe120c31985b902c6136c26f826104be11c40ff81fd046a13e42b0823700c500a6244848705da14540e24025806a0b9430640058046068c00f8005005200ac0f6802507e6114c4b8897d031601144bd82d5052a01342f085e90bca283c32586090092074c05680bf127e021c0cd819d130206e44bb80698462078c4b94049894211c428781be808b12f40d7402b8052013c011801f00560fec083895301fa068c4b8802504ba01140f48973019a00e42bf80d6807300e449f81b312da055c0a2404584d20c8c4c1895301fa0d0c2878776807304a4043803b0a9d00ae0148005007207cc4f689cf004a259407e802b03ce2702015c34b07e600aa01cc0290046068c01283f3142607cc0c081e7135e25644dc89ad01fa0d2c015c0cd0abe11bc5014029800a008c0d1801f000e00a4015892b155224d2015ca99139e07cc4f681e712ca022c4e04029803e008c0d18005000e25c4492897d031a034400f800512fa008c22983f3034625c401582b912f60b54147818d005a030c134825d025224fc0438039008a01ec07d80f112a605ec014896d04da00fc2f085e70a9e160c066897303d20c8c0704039803e00144be8023034625c40c680390186074a01cc005003e25f4011845307e6068c4b8802b057623fc155890306e2107c49f82b912f6063401680c308ce128425b898105da254c3f8810b005225b40a984170bc21894244402b831a00b4061890311fe0974094808100fe15c40098039008e03bc49f896d010e254c3f882a30052081c25084b712f6260417684170912194c2ab85550906051c06684c703ee07844b9400783da23fc4818971124a25f40c4802d0186040c56981d301a20464040807f008e00ac0ef40058046068c00f8005051e0a5c1498007005f07b447f890312e224944bd8069031200b40e98081001601fc2b881030972041404c8047009204740e081df05c60592003c005052e0a3c01181a3003e001c4a9892312ba25640bf802f0122030c040807f03ce25ac3f8804701de256c27e8955042205640fd87cc800f00141498297051e09a412e80230346007c014800712e224941fd8069005a02bc4b981e913060c8c1a184fd016601fc02380bd12d902ce492802d034625c4014814f02aa02cc49f813500860b4403e834701f60572059c41507e600fc50583190b5211ac2f18346815f24940168129019a02bc00d80fb010201f40a781550072010c20a893f1416021c2ae40af819a249401681290afe160c019807f0ae200e449f80870ab100ce2d3814f02aa10540fd8140800f00a40028297051e097401181a3025207cc0f38007137224ec4e3817f005e030c03f8571019a020401c894f01f6021c32d801a800f079c0148005052e0a3c12e8023034604a41a58007125e26bc4dd817f005e030c03f8571019a020401c894701f6021c06c400783ce00141498297051e001c27e834b006601a4045892d02fe01fc04087f9008e0e3405e898881170d2c01483f30aa209c4237820c80d3030c0638932800f0d2c014800505260a5c1f980230346119c49589b3135a03142a880af05a209c2002c0230346007c002897103e607b409d4005800a008c2298129026600cc508812d03ce07b41ea800701a204dc043810b0242105401f806912d6271c4e9802903f605640a8814680d30fcc12e8069005202cc04585e109fa153c06689ba80d3256c4ae84c909fa01a2085c0c3008e190c0a6807f01e2174a034c41502b217ea003c133000a07b40f38a11000e24bc034893a800f04cc00281ed1422001c0858120800f00140998a1103ce07b409c81b1000e04fc4ec89c703f2274a09fc005026628440f381ed02720fcc03480b30cb226ec2f0858f02c504e64b5806912b9001e0028133142207b40d981370076008c04381b5036200940f383f304ba04a409c89c713a627cc06681670946104c0034139826607b40f383f300d202cc32c89bb15861782034c4fd0116248c4ad84c900d104864c589550242266209bc94f127a04844a341338046007c09b896d02da04cc0d9893f010e0fcc22981b1036a25dc4c084a3027e0b5416b82d312f604e406389531302104c4bb813311fa2404134825d025209bc05983230306061431c862507a605f42838486830b24944c084130866059c0f789748307254c20988fd1202240c47f802d0c86183407d850302fa)))) (q (q (ReplayFast.packedGroup 6 0x38c01b4039850209ac165829b14ba0bba00fc3b706020a041a083af04d60b6c2b0401984aa028a009c0570706038c53784ff0075001e1d7802a8007001c1ab8317000e004c192801f065e0114165833b007e0bfc1e287ef00da28f41b38373008e000c40b880b0ffe1fa4135828100ae0d7414e80190bda0474300809b1575000e00387ef008a0c5c001853f044200e2023c3170e9614fc3a64039807220341358800808b0c5c401853f100900fe18b87010a7e1c0a01dc09d060e0a04071865514a500e64e587fb04ea10040744037870a015c5374035813a0c4c565811680670864018c3ef14a500be12a8a73010500ae135866e80530394529401b81ca0872001c0070036000c036822e804f0ebc0bc4025948e096a00dc01b062d008e02a810f0225006e00d8a510025007e404853f100d000e11380028037006c2968533102d000e003806d0005006e40c853f103500663c3853f0f11004e00988150a92205a009c53f0a86204a001c007042a000c18b853f0fca1d342a484eb01ca0e1c40a8a4f078a0c9438188011012015c52983b705020c1c095858d06821184406829d04d213c2001c7e30e960394009880b062e0d041bd88170a5a20642a18813000e000c10a8a4f078a0c9438087ff100e294c1db82810b1218542748a748027205c35186a1000e000c1c483170a8614b41aa84e510262064271848d01d5002e1db830700ae04aa003c3170016001a006c25b0c5a0dd2005c5450a7e203a003c8110a96205a002c3ab0785000e11682150006089c18b85430a8a14b429f88130e96206440787e3039e125c12a82b50fd21e1c51d85950b1600141e384c5101611041bd87ff0202015c5278700800b0cec19a870114a61ffa001c74d102e0c5c2a4854b0a662054408881b078a095440087eb0f12109402b8a4f0e05000600f8023000200144bc800707f6068c4b8802712f6000c06180bf124a24fc01d80ad012e254c07e80210016016c02e8167051e25f4200865c8017254c01080fd0ad215bc2c08627003625cc0f4898304fa25f425684fd0532059c1e74003803e008c000800512f2001c1fd81a312e2000c013897b006a098c48188ff08a600941d284ff12fa100400981e9099a139c258800b130212dc20d845f13f609cc006401389f6260a005c95312f625cc0fa84cd09ce0f1c0058411082e25b409781770366290c085893f0e6e02c4492400b8052194c2ab801312ee14540054013836206dc4b6893f03f600fc0a3400b83f208c40ec84870baa171a001c001003e008c0d18971000e0fec0028979004e25ec01a890311fe000c4b9801312fa0fac256802512a607d426680191302104c005829901fa00842178aa30035006648188ff086e143428d897704b208c4421400b924a104c00c893f01a2053c00540198826249400c815512da2a54023865300fe18f4147842e803310540ac803f0631004e00f8023000e00041fd800512f2068c4b8800312e600d40fa8013124a0acc0c6803101020d443fc401392a603340d18971009e03f40108107003615fc3458038800707a44a98983000625f40358925020e03f428787808007009c4bd84ad03d2260c1f88953006a240c47f84530252009426880130056000c31c863b01f603f42d38633124a190c4b68415141624fc044809905a20ac2009c90311fe053c0b38159124a25b4023810b0c8601fc0a5839303c2033c2214003895a0fc44a9802b0c7618fc31985810ba208940fb81e100260064065809901ae036c1688003004211c426a8621082210540aa814d12d900ae1e784310532104420a892502aa042c4b64027806a240c47f80c705d20ab404c897d0032023404489f712a6011449f828f055e249407e802102ce00ec03085690ad616042e880e100360d244b9867909a2260c51581e08003001c0028023034600044d889cb03e6278455489db09fa25840f389bd019a13241f8802706d2076a013c1f903f627540d8898e8003001c01181a3003e00dc31a81f3029e079c01589af137225644d683f10992033400089b3005e26d40c381711256261c07e8021004e00f42b3857f00c20374147834913fd00be06684c907e2053c25684fd005e24ac0b78987082a07ec21881db0b8218ea017c4fd019a0a6407e8021079e18ec2c080d6800300dc31a814f05d20ab42c286ff150e014c4da828f069224ac05684fd09ba03f4000856d0cc500ae20781e70c6a053c0f981dd030205ac015802f13c627344df89e91266258c4c881fb09fa03f40668168805f0ba413c402b8c6a05ac0c0840f03ba079c0a781f308a600ac4b289ed138224d44e7899301fa008406683f1004e00f40fd86450ace15fc02d816900c2037418a830f09ae11c2015c63502d6103c0ee81e7029e07cc1f584ad005605540af899913120a641e784c900e100ae25683eb029e1054026892f127624b427e800b80661d22003c0050046068c00f81ed000e0fac229897112f200d4024800b12f60ba404c8085011a022449f802f0056053c0b9896d082a049c2d78627008a0a3c0b0404584ee289c1278353067e0cf41b184b905f900ae0e984a109722604209804512ee06c44b6803f0056056c1478319144e2a0a017c97b124a0abc01740458c8e19442da80690339002e0248035120623fc02289250312040c005896d008e) (q (ReplayFast.packedGroup 6 0x2184431886b1076027426b83b1009a141401185930f9e125c33a81cf0275051e5248365027e050419583250006071c0a3802500ae02e4023853f109e00c42cb404791aa10944284025838e0c94023853f108e22a40878241013a00945288219104d011e45b88ab1092088402341478006071c0a3814b0a7e1e4c0188a510f15052e0e38795006229443c641478f5614fc3d640b9813a0c1c17885770171051644f888300261e920a1c86b117614cc45b4141947a0d9c08f8255027d022e0458866827f0d5c197809882772af428840318432039411f8030817b02ec05e8578826b14ec3b240f3913e14bc44d405590ea015444040438656002201cc0f70f01005e09a877e802b1f0c39e88b7118a235401c88e080231ee43d687b10f6a0de400340098012005c1de4009877a00440048015008603ca025c10f009504e63d580570df504de2758a60826b14fc3be41338a6601f2098c7ab108e22941ae88a8825f071c526412b91720c3c46341298e3621a41878874819b0ff423b80cd007d045e3af821f103d00460088a78811b0bd4046828b14c903363e48116813f033404f41178876147a074c0e9142a0db453a402d805a295a066c12b022e033444941178a92045a048c0910a9614fc458407b825201ec29f85330e8104b646a88810a8a232a095c54d054d045e29d889481e703cc08e40d781ae045a094c71f0e3a149c38d4121892e00fa04fc121013e23942a288f0820304643e881190faa14f43e940db81b60d8c1e6409f8a96040204cc09f013202a429f88f482471c6407dc0fb0e7100e604e80388057015c0154121854e224208cc1130fb615143f040d781ae1cf42a5873481af14fc06b41178e3a1c6c29e8716822714fc2a587dc821b08643bc4041883201040a1401f86ee007a065c255092e032a03ac33900e903663d780d90f6d042e0f982f8820b0414234846b10ed041644d846f10e5040e20b81430c5e121a080c5490a7e239a07ec5490e7503ee29f873a81ef15243bf40b384aa02ca077c255146503b62a188c081d714b43c040e9893206dc3fb40e18f02086441b40b38166126a01cc377060200e206ec3b70fe9036e18e8a1481b309ac3d540c78386031a06bc5450e6503462a1877c819f150c3c040cd8a8623aa065c52506de048a063c21704b502e602b83070171029619480a4812b043451a4037862a0e1402b809d006e12a418a828105e6180c30385dd0afa0a7c25980b880270c1c0094075812a01d41c98a690ce20a22061c3b70cd502fe186826b05b9024e0878093022902f61c285dd0b1629ac14e40b38a12142c2488520816321d4057c53b10e5028e1b68524813f227444d85271131026629980a2810b0e8c55c403f807e027a03ec07d10f100fe01f80850a620262055c0a9113e228429488988153028c479854311ed028e296853711e1027e04288a11536227a04cc5271129024645b8545115d02361b6851d05e9022e29f88b2811314fc3df4085807e14e4299852d11d501f61fc88c680f71cf4296873e80ef21ac135888c80e3149c43b406b90ea21c429e887680c7135c560406186f20e6202dc30d00b501561d98054806b0c1c01a405d954a003a02dc3790ccd015618282de80771e7426b87a2803b095424f80a901ed003e00e800f0d5214fc356401d8d56003e02a800f003a00ec53686e0807701842a4803a801f018401d854b003a016c007813080b7017401d801d00c20d141328393078a079402d405d80760074030805500ba0e4c1e289f915561a9434f86810396018c10d869880c70f0407683cb04aa0e5a02ec00f0a7e1bb2007c44d04c6003c1328017071e018c19a806a80b714cc377404581da011202ac03b0a96018201dc07700c2007401d83c50de1011e120810f013a0092022c25514fd0076030801d04f600ee2a185490ded00a612a8361023d00760308045003a005c03d8085149e00a402e80ab00da02340388ab1001e005c036807d04c600ec341869b008e0c1c02b80e3013a0cbc1758a6e807714fc007801700da01f413186850dbe015453d893104d61b52014ca7b005201b4048868c805301140148047044200ec180805a807719fc01d869680b70224140805b0a661a72023c2810da21a0c34d830100b500a61c2804501f228f41ab87ef06ce0bfc08e809b00521b4434180470db900a6140802905de0b2c04540298442180c2c585330d0e00a435340918a661a42046c68d0a7e1a3a045c5330dad02262998686810b1b34030853f0d9d01fe120810f013a071c559407b80ee01842a5813080ef0cdc372406b80f60afa011c3870446008a030c0610cfa01ac35e8337149e1aea035c0610cfa098c1f083e307ca0f7c1ed84a100d60f9c03b82e10d5e1fbc198849313b501ae25080610cfa1b1421686af00ee1ad2030c0610d7a01ac362407187122ad2035c53b0d91018603086cb07760d141334069839e06f2031c26304ca018a030c33700c21aea031c38f066a0af2030c06114f61ac2030c045078a1abc183828100da1a2402d869500bb28f41b2808280b7043c071843e80ab1a3c02b86ce809b043c3fe404986020122025c0e306b501261d9834104d60ddc30e85f50c160b64287834c800b0c0c002404780ae00e2022c6b30db214fc36d403f807e14ac476403f91de228c29e8896806f) (ReplayFast.packedGroup 6 0x4601c88e111aa23c445b885b0f860ebc165846b04d6127455f82d88013008c013802906ae0bfc51e8373091e293c22687ef00120414008853b0f42210443f8889006e219a008c88d00ee21ac441889b075e08ea004c0270052293c51e837306ce123c22687ef00da14fc01c85490f82216446f88b511a601641a082810fbe02040a4836a800f000c00380310026002400887190a761c6a008c031000e0024009846f00da1fbc1ab8a6d147a0bfc1b98011111621a435f86c310861d8c44c80bf00ae09ac06081c90bf217fc26c84d50bba183c2be85bd05420a741a780b5035210a414180d501a6021c0cb862280230d5c17f8a6d0fde0024009846f0a76222419088668013004c004854301f50026009806d004e071c536853f0012150c00b4009947a0d9c536806d04a6002408e811f002206dc09780d0802f1efc00b8857004a0132009c06d00461fbc53680130e3a226c0828765111a21ac44f8057017e17bc02d4013802603f439e401394da1fbc0368023038e004c4708781116e015c13580630055004e0368033002603da019c06d013200e2015c7c310b61e0445b80258096127200ac7c310b601fc46a40138442071c2a487c110b209041cd4007800600c451e8373004e1fbc1e2832500da008c00383b300260054445888110d21d8c015871a802b11bc1ab82ff0fde0f14192801502121c3c383871309ae09ac024401588de0d5c17f87ef078a0c9403680a10086005403e8070802b00ec060879c80270ecc3f783c5064a01b40098111077214fc0448095021201ec385401387660f14192853f147a0dcc3f7806d005203643d587430f6604e4337401180da1dac41382190115001e01887ef00da004438e80070ec90046018835705fe009c3f783c5064a01b401180a10022004c00a88b680270c9400981090e4a011c3964013864a0094019801300ba1dda050c029004d012628282cb0091027601b8842812b071c04a875506ba1dca04ac0950aee281c300849d145e213a044c723026221a203ec53f08de004c190887a80870ecc387883b0eae1414021407b8e561be41a0810f0a0a20b424e40718ea21d6c01b875c802b1cf400a80570f0101760238a2f013a296c564404786ee0d04140870d01021c12012c0250ed900463a286fd0f5a1f0c02b80108067220c3ba872d00ae011a018c02700460d5c018803306760174058853f01d90176462805d10ed00ce536806d00661c44038885e806701ec29f8727114a00cc3b7407b8e5201f44534031804e0d5c0118031064e003c044802900f5022636980a10f6100c651e8367004e29b40368023011200c43cc8255023d00c603680a90156000c29f87270f5e1dbc0e38253006220a2055ca6d00da1c843d480030ed2026445240a980da212c3c887090ea61f9c04cc2210115022643b87290f6221340018771114e094c0e38031105501c6036807d00e21d6443a801310de0c94057407180da01f4019853f0edd00ce03881c7006614fc414854314a2230203ec8c510ee21340cc877080f71e6429f87ae80e30c5c29f880280bb1524461404b94120252024c3b3024a0b62021c83b10c2012c3cb4007878a21ac1c28006806f0b2c0244027806e009c52780aa804f009c03d4037804e01ec52780990a92010a013c06d0fde00dc0138a6d1086228444f802310ea222c434826b0ec6015c056812900c61e8c12585930bee0df418b4027806e009c02e876680c700243f94027806e1fbc0118071008602641e2838700fa149c447886d09ae018c02b830f04d6009c308861309fe11842b2829d06be294a03ec02300e2010c04c83c5070e050c003c057111a001c192888280e301c403e4037811200da04ac057156d0226044802301520f1404a812b1172000c02b885d038e00c405d88390aee281c24e80f90f89025605480230a5a216c29688c5078a22dc18780570006071c01880bb106e15dc503824b01f21f0a044c089006d022e0e38a3d01160d9c2bd811f0bb608f412d408b86ae28f417f8367023a026c05b40898fde008c09982210a7e1524299800311c602640e383c50286015c187826b0179008e036802281030ee407384eb140a0452021c53b0a5e228a011c3310046010c38d871d14f614ec38c404386ae0cbc01181230a86152439e40238046010c3b181350046010c53d876080bb149c3b240438086008c2a480ce8087008c53d8016806f00dc3c1853f0f0900de29980ea8047022404580430046017404081450a761e8c01b888080bb008c021805c811728f41b3811f0086008c12a805d894201744fa852911410226021802306562804434405d81e6228a021c0430046128402e85490a8602a404087c3006e235202ec02306560172021ca3d06ce047c12a804280bb15242a188b6808728f41b3811f023a010c01181cd00ba015c0db892a80bb0cac2a1814280470cac0a0813f0046017443387a1010221fc00988988103127c06d405d804604fc0a0832b0006071c026805d06ae0c74019836b09e60202019c0e3048600ca040c0b911a214fc469405d81121f02026c08b1169008e09f814106560cbc5248365028e0f1c192802300ae01740268881107a29d4528823d103a02542f8404d80ae004c18386c1009901763cd8693060e013602e84971266147c040843b039e1312011c79710d2))) (q (q (ReplayFast.packedGroup 5 0x22543b2837f012e294443b8825022a1654503858b0c5228d4002804f0192220a008c001000e22543d2871d06fe027c0088765000e225438e88450d921b1c00b8825048e045450386290cf621dc0048883006a29c4435838b111900463d2884501c6294424b8825022a087c2ca8a070b1618a41248a3514a6298c3ea804f10d621dc0e7832d08820b9c1604001800e0004017809e8003008c2a28007013e004c42185050f46043c01183ad076a009c38d8a511046045412380930b26281c0c986750c520004288809709a601ac0088763058a222c01280c30592029444040118702286c002830b0021009e003809f075a004c0908a51104604541238593140e17dc31485f310d2009c302838b110229c44454023800e004c01187ba8053292c1d280a48047001c04f801310a6043c449824107721414014882f022a024c2c98a070b36064c2e485d7092e08e406381d50232073c01580d7012e01cc45e87790766086412d81a1004600941d088d9021623f2015c0070dc61b9405681c700a6096c037810c8053001c528809e804f224c04f806b00aa0c4429182c903e100961a083b10c35008e042809f03a21b8c0c783bf059202941d3812d08760b2c26283331179003e114810707220d8c07884f30cd2008c00780c505f5008e07a822900ce041a00bc39109e603c4114825104560e4c083802d0425004e003809f0a7e14f40098025000e20fc282801914a207443cf881f021e091c07380170236026c04b8a5910e201940138886802f001c00b85930cea008c04b8870804b14f429f8024804f0ecc0878505000e0d0426b80230ce6187406e82c9014a21f2012c007107e009400c879e804b001c3af83870a0a1adc35c810f01c6294440f811709d6091c08a85cb012603fc2ca81d7032a18c42c585cd146a04dc010803d0a9e023c2bf85a901be049c0304009892e0024166831f011a11e40744013800e035c29e853f107e004c01282090f3d0096003853f0a7a005c282809f14a2207c12381150126164c33a802310e2009428883950762221c556886507060a34040827f10f900960c98000804711bc1d98510802f134c26b82c5110d004e003809f005e004a005c0e509d6002a009c53f0a7a001c3af838701ae20fc282853b013e144c3cf80e30242294440f8117048e04540498595032e162c2e68a350036294c09b804f00a20404432813d020611040e7819113a10046440828710d1002624a80a314cd001e01880070006123c22687ef004e00a40048011111621a43d18881013a227a008c009004e00a41ab82ff149e123c22687ef00da00442a187bf10ae237446880371165) (ReplayFast.packedGroup 4 0xd445b400f91d61bdc37a83ab062217cc00a82cf0121003600580010e7a003c0038001001623ac00e88d50612227c0e3885b0dee1bd404f8a5101de038441b88e1047e0032007c781113e1cf40e3800710b61f0c120809f07362944070400b8026004400580010a96011400386e90dda1ef4007809f1062025c27580e7117e01d4458806511b6007c01488cc8027002c2a5801100160004003877b0dce1bac1c38221003221543de809f021e038c24e84250482294407f8595140e008441885cd0bae13ac10180c7040200f40eb801301020d041ce80df012615fc0ca854e802700f400388550dd61b9c05680410b5216b4047856d032a017c04982810a06292c46640118026002c00082090021004e009800b00020954003809f0a96035c50680cb14a2125c3bd8855038e029c3a78831070e0d6411f825b0bae17641e4858b026e006c09e80690225004e00580010023001c04f854b01ae294442a88310f7a071c10d400b802200640088209000e027c000871d002222543b286c90d8e007404180ef0166294424b888306ca0db4446882506120d041d4821f01ca18ac005839f009e21ac3ea843d039e0b0c26040118002001c3d28011013e004c36486c7001e025c412887700ea13ac073886b00ca223400f80291105004e42287a5000e)) (q (ReplayFast.packedGroup 2 0x1c47580090dee1bd404f8a5103a2125c41b8a41140e175c31480c70fc201cc3c08381001a23141d580051436235418582870121003619984c5019a130a004c00d04120004005889f10b61f0c120800711d61cf42a688f1001a1bdc37a8a51106e290450385d70c52031c3f081cf001e231400488d500f2) (ReplayFast.packedGroup 0 0x8007007d000600180090032002c00087c30002002c44f885b0482)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15008 : (runProg 6 (evenMask 217) (s15008,get4 s15008 0) p15008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5479 u86 86) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1383,(R u113 Z2551 113),Z3680⟩,⟨⟨Z192,(R (R Z5771 u96 96) u124 124),Z192,Z192⟩,(R u43 Z1789 43),(R (R Z2785 u86 86) u126 126),Z4032⟩,⟨⟨(R Z590 u16 16),(R (R Z6235 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2050,Z3076,(R (R Z4810 u86 86) u124 124)⟩,⟨⟨Z1028,(R (R Z7304 u16 16) u80 80),Z1028,Z1028⟩,(R u43 Z2249 43),Z3413,(R (R Z5054 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5668 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1432,(R u113 Z2605 113),Z3735⟩,⟨⟨Z331,(R (R Z5787 u96 96) u124 124),Z331,Z331⟩,Z1863,Z2840,(R (R Z4358 u86 86) u124 124)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6742,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2081,(R Z3260 u128 128),Z4868⟩,⟨⟨Z1096,(R (R Z7325 u16 16) u80 80),Z1096,Z1096⟩,(R u45 Z2312 45),Z3493,(R Z5273 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5713 u93 93) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1575,Z2673,Z3799⟩,⟨⟨(R u70 Z383 70),(R Z5832 u124 124),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1886,(R Z2888 u128 128),(R (R Z4578 u96 96) u124 124)⟩,⟨⟨(R Z958 u23 23),(R (R Z7054 u16 16) u80 80),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u64 Z3278 64),(R Z4903 u126 126)⟩,⟨⟨(R u87 Z1200 87),(R (R Z7348 u16 16) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3555,(R Z5308 u126 126)⟩⟩,⟨⟨⟨Z165,(R Z5754 u96 96),Z165,Z165⟩,(R u49 (R u1 Z1697 1) 49),(R u113 Z2719 113),Z3847⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5860 u124 124) u126 126),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,(R Z1969 u6 6),(R Z2972 u26 26),Z4696⟩,⟨⟨Z1004,(R (R (R Z7181 u16 16) u74 74) u80 80),Z1004,Z1004⟩,(R u43 Z2225 43),Z3327,(R Z5017 u96 96)⟩,⟨⟨(R Z1306 u93 93),(R (R Z7381 u16 16) u80 80),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u113 Z2516 113),Z3632,(R (R Z5415 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5492 u86 86) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1391,(R u113 Z2555 113),Z3691⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5775 u96 96),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R u107 Z1819 107),(R Z2810 u23 23),(R Z4084 u96 96)⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z6242 u16 16) u80 80),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z2058,(R u109 Z3143 109),(R Z4851 u93 93)⟩,⟨⟨Z1032,(R (R Z7309 u16 16) u80 80),Z1032,Z1032⟩,(R u107 Z2269 107),Z3432,(R (R Z5220 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5684 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z1442 90),Z2634,Z3758⟩,⟨⟨(R u87 Z346 87),(R Z5799 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1870,(R u64 Z2845 64),(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6766 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2085,(R u64 Z3266 64),(R Z4881 u126 126)⟩,⟨⟨(R (R Z1119 u6 6) u30 30),(R (R Z7329 u16 16) u80 80),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,(R u45 Z2330 45),Z3500,Z5277⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5723 u93 93) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1585,(R Z2678 u124 124),Z3813⟩,⟨⟨(R Z404 u80 80),(R Z5837 u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1890,(R u49 Z2902 49),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u87 Z967 87),(R (R Z7060 u16 16) u80 80),(R u87 Z967 87),(R u87 Z967 87)⟩,Z2155,(R u64 Z3282 64),(R (R Z4956 u86 86) u96 96)⟩,⟨⟨Z1217,(R (R Z7354 u16 16) u80 80),Z1217,Z1217⟩,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3572,(R (R Z5324 u86 86) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5758 u96 96) u124 124),Z175,Z175⟩,Z1731,Z2749,Z3860⟩,⟨⟨(R u43 Z532 43),Z5865,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u70 Z1982 70),Z2999,(R Z4702 u126 126)⟩,⟨⟨Z1014,(R (R (R Z7185 u16 16) u74 74) u80 80),Z1014,Z1014⟩,(R u107 Z2233 107),Z3352,Z5021⟩,⟨⟨(R u94 (R u90 Z1340 90) 94),(R (R Z7386 u16 16) u80 80),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,Z2522,Z3639,(R (R (R Z5461 u86 86) u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5501 u86 86) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1410,Z2575,Z3712⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z5779 u96 96),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,Z1848,Z2818,Z4120⟩,⟨⟨Z724,(R (R Z6250 u16 16) u80 80),Z724,Z724⟩,Z2064,(R Z3183 u30 30),(R Z4860 u96 96)⟩,⟨⟨Z1038,(R (R Z7314 u16 16) u80 80),Z1038,Z1038⟩,(R u107 Z2275 107),Z3460,(R Z5260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5700 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1477,Z2650,Z3765⟩,⟨⟨Z360,(R Z5809 u126 126),Z360,Z360⟩,Z1877,(R u64 Z2854 64),(R Z4560 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6772 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2090,(R u64 Z3270 64),(R Z4892 u126 126)⟩,⟨⟨(R u87 Z1179 87),(R (R Z7336 u16 16) u80 80),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u45 Z2335 45),Z3512,(R Z5290 u126 126)⟩⟩,⟨⟨⟨Z146,(R (R Z5736 u93 93) u126 126),Z146,Z146⟩,(R u87 Z1616 87),(R u49 Z2682 49),Z3820⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z5847 u124 124),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,Z1943,(R u113 Z2937 113),(R Z4640 u124 124)⟩,⟨⟨Z991,Z7152,Z991,Z991⟩,Z2195,Z3318,(R (R Z5002 u93 93) u96 96)⟩,⟨⟨(R u87 Z1237 87),(R (R Z7359 u16 16) u80 80),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u49 Z2496 49),Z3585,(R Z5377 u96 96)⟩⟩,⟨⟨⟨Z182,(R Z5763 u96 96),Z182,Z182⟩,Z1756,Z2755,Z3868⟩,⟨⟨(R u107 Z548 107),(R (R Z5869 u124 124) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,Z2020,(R u107 Z3042 107),(R Z4712 u124 124)⟩,⟨⟨Z1019,(R (R Z7295 u16 16) u80 80),Z1019,Z1019⟩,(R u107 Z2241 107),Z3384,(R Z5034 u126 126)⟩,⟨⟨(R u90 Z1348 90),(R (R Z7393 u16 16) u80 80),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u49 Z2527 49),Z3654,(R (R Z5466 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5507 u86 86) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1419,(R u49 Z2591 49),Z3719⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z5783 u96 96) u124 124),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,Z1856,(R u87 Z2823 87),Z4236⟩,⟨⟨(R Z749 u16 16),(R (R Z6278 u16 16) u80 80),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2072,Z3250,(R Z4864 u96 96)⟩,⟨⟨(R Z1064 u23 23),(R (R Z7318 u16 16) u80 80),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u45 Z2301 45),Z3465,(R Z5269 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5706 u124 124),Z88,Z88⟩,(R Z1489 u30 30),Z2654,Z3793⟩,⟨⟨(R Z378 u16 16),(R Z5815 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1882,Z2876,(R Z4571 u96 96)⟩,⟨⟨(R Z908 u26 26),(R (R Z6776 u16 16) u80 80),(R Z908 u26 26),(R Z908 u26 26)⟩,Z2094,(R u64 Z3274 64),(R Z4898 u124 124)⟩,⟨⟨(R u87 Z1183 87),(R (R Z7341 u16 16) u80 80),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3524,(R Z5301 u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z5748 u93 93) u126 126),Z161,Z161⟩,(R u64 Z1632 64),(R u113 Z2712 113),Z3830⟩,⟨⟨(R Z481 u14 14),(R Z5854 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,Z1964,Z2963,(R Z4664 u124 124)⟩,⟨⟨Z998,(R (R (R Z7176 u16 16) u74 74) u80 80),Z998,Z998⟩,(R u43 Z2214 43),Z3323,(R Z5013 u96 96)⟩,⟨⟨(R Z1275 u26 26),(R (R Z7375 u16 16) u80 80),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u113 Z2508 113),Z3616,(R Z5405 u124 124)⟩⟩,⟨⟨⟨Z187,(R Z5767 u96 96),Z187,Z187⟩,Z1780,Z2772,Z3878⟩,⟨⟨(R u107 Z557 107),(R (R (R Z6170 u16 16) u74 74) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2046,(R u64 Z3064 64),(R Z4748 u124 124)⟩,⟨⟨Z1024,(R (R Z7300 u16 16) u80 80),Z1024,Z1024⟩,(R u43 Z2245 43),Z3394,(R Z5048 u124 124)⟩,⟨Z1361,(R u49 Z2531 49),Z3674,(R (R (R Z5470 u86 86) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5485 u86 86) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1385,(R u113 Z2552 113),Z3683⟩,⟨⟨Z193,(R (R Z5772 u96 96) u126 126),Z193,Z193⟩,(R u43 Z1793 43),(R (R Z2786 u86 86) u126 126),(R Z4040 u124 124)⟩,⟨⟨Z599,(R (R Z6236 u16 16) u80 80),Z599,Z599⟩,Z2051,Z3105,(R (R Z4811 u86 86) u126 126)⟩,⟨⟨Z1029,(R (R Z7305 u16 16) u80 80),Z1029,Z1029⟩,(R u43 Z2250 43),Z3417,(R Z5055 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5669 u96 96) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1433,(R u113 Z2616 113),Z3737⟩,⟨⟨(R u87 Z334 87),(R (R Z5788 u96 96) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1866,Z2841,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨(R Z776 u77 77),(R (R (R Z6748 u16 16) u74 74) u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,Z2082,(R Z3261 u128 128),(R Z4873 u124 124)⟩,⟨⟨Z1099,(R (R Z7326 u16 16) u80 80),Z1099,Z1099⟩,(R u109 Z2323 109),Z3495,(R (R Z5274 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5714 u93 93) u96 96) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1578,(R Z2675 u124 124),Z3800⟩,⟨⟨(R u70 Z391 70),(R Z5833 u126 126),(R u70 Z391 70),(R u70 Z391 70)⟩,Z1887,(R Z2890 u128 128),(R (R Z4579 u96 96) u124 124)⟩,⟨⟨(R Z959 u23 23),(R (R Z7055 u16 16) u80 80),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 (R u107 Z2129 107) 109),(R u64 Z3279 64),(R Z4934 u124 124)⟩,⟨⟨Z1212,(R (R Z7349 u16 16) u80 80),Z1212,Z1212⟩,(R Z2457 u16 16),Z3557,(R (R Z5310 u124 124) u126 126)⟩⟩,⟨⟨⟨Z166,(R Z5755 u96 96),Z166,Z166⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2725 113),Z3848⟩,⟨⟨(R u43 Z519 43),(R Z5862 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u70 Z1973 70),(R u90 Z2982 90),(R Z4698 u124 124)⟩,⟨⟨Z1005,(R (R (R Z7182 u16 16) u74 74) u80 80),Z1005,Z1005⟩,(R u107 Z2228 107),Z3328,(R (R Z5018 u96 96) u124 124)⟩,⟨⟨(R u94 (R u90 Z1334 90) 94),(R (R Z7383 u16 16) u80 80),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u113 Z2518 113),Z3633,(R (R Z5451 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5496 u86 86) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1393,(R u113 Z2556 113),Z3707⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5776 u96 96) u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u107 Z1827 107),(R Z2811 u23 23),(R Z4111 u124 124)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z6244 u16 16) u80 80),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z2060,(R u109 Z3145 109),(R (R Z4856 u93 93) u124 124)⟩,⟨⟨Z1033,(R (R Z7310 u16 16) u80 80),Z1033,Z1033⟩,(R u107 Z2270 107),Z3434,(R Z5255 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5685 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1447,Z2636,Z3760⟩,⟨⟨Z348,(R Z5800 u126 126),Z348,Z348⟩,Z1873,(R u64 Z2851 64),(R (R Z4544 u93 93) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6767 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2086,(R u64 Z3267 64),(R Z4886 u124 124)⟩,⟨⟨(R u87 Z1175 87),(R (R Z7330 u16 16) u80 80),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 Z2331 45),Z3501,(R Z5282 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5729 u93 93) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1588,(R Z2679 u124 124),Z3816⟩,⟨⟨Z406,(R Z5844 u124 124),Z406,Z406⟩,(R u45 Z1892 45),Z2916,(R Z4588 u96 96)⟩,⟨⟨(R u87 Z980 87),(R (R Z7061 u16 16) u80 80),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2175,(R u64 Z3283 64),(R (R Z4963 u86 86) u124 124)⟩,⟨⟨Z1218,(R (R Z7355 u16 16) u80 80),Z1218,Z1218⟩,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3574,(R (R Z5325 u86 86) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R Z5759 u96 96) u126 126),Z176,Z176⟩,Z1742,Z2750,Z3861⟩,⟨⟨(R u107 Z542 107),(R (R Z5866 u124 124) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1990 u110 110),(R u43 Z3009 43),(R Z4703 u126 126)⟩,⟨⟨Z1016,(R (R (R Z7186 u16 16) u74 74) u80 80),Z1016,Z1016⟩,(R u107 Z2236 107),Z3355,(R Z5026 u124 124)⟩,⟨⟨(R u90 Z1342 90),(R (R Z7388 u16 16) u80 80),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2523 49),Z3641,(R (R (R Z5462 u86 86) u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5503 u86 86) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1411,(R u49 Z2576 49),Z3715⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5780 u96 96) u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,Z1849,(R u87 Z2820 87),(R Z4214 u96 96)⟩,⟨⟨(R Z746 u16 16),(R (R Z6252 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2067,Z3211,(R Z4861 u96 96)⟩,⟨⟨Z1042,(R (R Z7315 u16 16) u80 80),Z1042,Z1042⟩,(R u107 Z2277 107),Z3462,(R (R Z5265 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5702 u124 124),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1480,Z2651,Z3767⟩,⟨⟨Z363,(R Z5811 u124 124),Z363,Z363⟩,Z1879,(R u64 Z2858 64),(R Z4564 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6773 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2091,(R u64 Z3271 64),(R Z4895 u124 124)⟩,⟨⟨(R u87 Z1180 87),(R (R Z7337 u16 16) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 Z2337 45),Z3517,(R Z5295 u124 124)⟩⟩,⟨⟨⟨Z148,(R (R Z5744 u93 93) u124 124),Z148,Z148⟩,Z1617,(R u49 Z2688 49),Z3821⟩,⟨⟨Z463,(R Z5848 u126 126),Z463,Z463⟩,Z1949,Z2946,(R Z4642 u126 126)⟩,⟨⟨Z992,(R (R (R Z7173 u16 16) u74 74) u80 80),Z992,Z992⟩,(R (R Z2203 u74 74) u110 110),Z3319,(R Z5004 u93 93)⟩,⟨⟨(R (R Z1253 u86 86) u96 96),(R (R Z7360 u16 16) u80 80),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,(R u49 Z2505 49),Z3591,(R (R Z5379 u96 96) u124 124)⟩⟩,⟨⟨⟨Z184,(R Z5764 u96 96),Z184,Z184⟩,Z1768,Z2756,Z3873⟩,⟨⟨(R u107 Z551 107),(R Z5870 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,Z2021,(R u107 Z3044 107),(R Z4716 u126 126)⟩,⟨⟨Z1020,(R (R Z7296 u16 16) u80 80),Z1020,Z1020⟩,Z2242,Z3388,(R Z5039 u124 124)⟩,⟨⟨(R u94 (R u90 Z1351 90) 94),(R (R Z7395 u16 16) u80 80),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u49 Z2528 49),Z3656,(R (R Z5467 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5508 u86 86) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1420,(R u113 Z2602 113),Z3721⟩,⟨⟨Z300,(R (R Z5784 u96 96) u126 126),Z300,Z300⟩,Z1858,(R u87 Z2828 87),(R Z4244 u124 124)⟩,⟨⟨Z750,(R (R Z6280 u16 16) u80 80),Z750,Z750⟩,Z2076,Z3252,(R (R Z4865 u96 96) u124 124)⟩,⟨⟨(R Z1065 u23 23),(R (R Z7320 u16 16) u80 80),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u45 Z2306 45),Z3467,(R Z5270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5708 u93 93) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1490 u30 30),Z2661,Z3794⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z5816 u126 126),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,Z1883,Z2879,(R Z4572 u96 96)⟩,⟨⟨(R Z932 u86 86),(R (R Z6777 u16 16) u80 80),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2095,(R u64 Z3275 64),(R Z4899 u126 126)⟩,⟨⟨(R u87 Z1184 87),(R (R Z7343 u16 16) u80 80),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3525,(R Z5304 u124 124)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5750 u93 93) u124 124) u126 126),Z162,Z162⟩,(R (R Z1646 u16 16) u30 30),(R u113 Z2713 113),Z3837⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z5855 u126 126),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,(R Z1965 u6 6),(R Z2968 u26 26),(R Z4668 u126 126)⟩,⟨⟨Z999,(R (R (R Z7177 u16 16) u74 74) u80 80),Z999,Z999⟩,(R u43 Z2216 43),Z3324,(R Z5014 u96 96)⟩,⟨⟨(R Z1278 u26 26),(R (R Z7378 u16 16) u80 80),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2509 113),Z3617,(R Z5409 u124 124)⟩⟩,⟨⟨⟨Z188,(R Z5768 u96 96),Z188,Z188⟩,Z1781,(R (R Z2782 u86 86) u126 126),Z3881⟩,⟨⟨Z565,(R (R (R Z6172 u16 16) u74 74) u80 80),Z565,Z565⟩,Z2047,(R u64 Z3065 64),(R Z4781 u124 124)⟩,⟨⟨Z1025,(R (R Z7301 u16 16) u80 80),Z1025,Z1025⟩,(R u43 Z2246 43),Z3395,(R Z5049 u126 126)⟩,⟨Z1362,(R u49 Z2532 49),Z3675,(R (R (R Z5471 u86 86) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5486 u86 86) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1388,(R u113 Z2553 113),Z3684⟩,⟨⟨Z194,(R Z5773 u96 96),Z194,Z194⟩,(R u43 Z1804 43),Z2787,(R Z4044 u126 126)⟩,⟨⟨Z611,(R (R Z6238 u16 16) u80 80),Z611,Z611⟩,Z2053,(R u45 Z3115 45),(R Z4847 u126 126)⟩,⟨⟨Z1030,(R (R Z7307 u16 16) u80 80),Z1030,Z1030⟩,(R u43 Z2251 43),Z3418,(R Z5056 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5670 u96 96) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1437 u26 26),(R u113 Z2617 113),Z3741⟩,⟨⟨(R u87 Z336 87),(R Z5793 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,Z1867,(R u64 Z2842 64),Z4496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2083,(R Z3262 u128 128),(R Z4874 u126 126)⟩,⟨⟨Z1102,(R (R Z7327 u16 16) u80 80),Z1102,Z1102⟩,(R u109 Z2325 109),Z3496,(R (R Z5275 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5715 u93 93) u96 96) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1579,(R Z2676 u124 124),Z3810⟩,⟨⟨(R u70 Z392 70),(R (R Z5835 u124 124) u126 126),(R u70 Z392 70),(R u70 Z392 70)⟩,Z1888,(R Z2891 u128 128),(R (R Z4580 u96 96) u124 124)⟩,⟨⟨Z960,(R (R Z7057 u16 16) u80 80),Z960,Z960⟩,(R u109 (R u107 Z2139 107) 109),(R u64 Z3280 64),(R Z4935 u126 126)⟩,⟨⟨Z1213,(R (R Z7350 u16 16) u80 80),Z1213,Z1213⟩,(R (R Z2482 u110 110) u128 128),Z3560,(R Z5311 u124 124)⟩⟩,⟨⟨⟨Z167,(R Z5756 u96 96),Z167,Z167⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2726 113),Z3849⟩,⟨⟨(R u43 Z522 43),(R Z5863 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u70 Z1976 70),(R u90 Z2992 90),(R Z4700 u124 124)⟩,⟨⟨Z1008,(R (R (R Z7183 u16 16) u74 74) u80 80),Z1008,Z1008⟩,(R u107 Z2229 107),Z3339,(R (R Z5019 u96 96) u126 126)⟩,⟨⟨(R u90 Z1337 90),(R (R Z7384 u16 16) u80 80),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u113 Z2520 113),Z3635,(R (R Z5452 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5497 u86 86) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1394,(R u113 Z2557 113),Z3708⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5777 u96 96) u126 126),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1833,Z2815,(R Z4112 u124 124)⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z6246 u16 16) u80 80),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z2061,(R (R Z3153 u93 93) u126 126),(R (R Z4857 u93 93) u126 126)⟩,⟨⟨Z1034,(R (R Z7312 u16 16) u80 80),Z1034,Z1034⟩,(R u107 Z2272 107),Z3436,(R Z5256 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5690 u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u90 Z1453 90),Z2645,Z3762⟩,⟨⟨Z353,Z5806,Z353,Z353⟩,Z1875,Z2852,(R (R Z4548 u93 93) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6768 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2087,(R u64 Z3268 64),(R Z4887 u126 126)⟩,⟨⟨(R u87 Z1176 87),(R (R Z7332 u16 16) u80 80),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u45 Z2332 45),Z3505,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5730 u93 93) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1591,(R Z2680 u124 124),Z3817⟩,⟨⟨(R u1 Z414 1),(R Z5845 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u109 Z1918 109),(R u113 Z2924 113),(R Z4612 u124 124)⟩,⟨⟨Z986,(R (R Z7064 u16 16) u80 80),Z986,Z986⟩,Z2176,(R u64 Z3284 64),(R (R Z4964 u86 86) u126 126)⟩,⟨⟨Z1221,(R (R Z7356 u16 16) u80 80),Z1221,Z1221⟩,(R (R Z2486 u80 80) u128 128),Z3575,(R Z5360 u124 124)⟩⟩,⟨⟨⟨Z178,(R Z5760 u96 96),Z178,Z178⟩,Z1754,Z2753,Z3862⟩,⟨⟨(R u107 Z545 107),(R Z5867 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,Z2006,(R u43 Z3019 43),(R Z4704 u126 126)⟩,⟨⟨Z1017,(R (R Z7293 u16 16) u80 80),Z1017,Z1017⟩,(R u107 Z2238 107),Z3357,(R Z5027 u126 126)⟩,⟨⟨(R u94 (R u90 Z1344 90) 94),(R (R Z7390 u16 16) u80 80),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u49 Z2524 49),Z3652,(R (R Z5464 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5504 u86 86) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1413,(R u49 Z2579 49),Z3716⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z5781 u96 96) u126 126),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,Z1850,Z2821,(R Z4216 u96 96)⟩,⟨⟨(R Z747 u16 16),(R (R Z6266 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2068,(R u64 Z3220 64),(R Z4862 u96 96)⟩,⟨⟨Z1050,(R (R Z7316 u16 16) u80 80),Z1050,Z1050⟩,(R u45 Z2298 45),Z3463,(R (R Z5266 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5703 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1483,Z2652,Z3769⟩,⟨⟨(R Z376 u6 6),(R Z5812 u126 126),(R Z376 u6 6),(R Z376 u6 6)⟩,Z1880,Z2869,(R Z4568 u96 96)⟩,⟨⟨Z883,(R (R Z6774 u16 16) u80 80),Z883,Z883⟩,Z2092,(R u64 Z3272 64),(R Z4896 u126 126)⟩,⟨⟨(R u87 Z1181 87),(R (R Z7338 u16 16) u80 80),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3519,(R Z5296 u126 126)⟩⟩,⟨⟨⟨Z158,(R (R Z5745 u93 93) u126 126),Z158,Z158⟩,(R u87 Z1618 87),(R u49 Z2694 49),Z3823⟩,⟨⟨Z474,(R (R Z5850 u124 124) u126 126),Z474,Z474⟩,Z1955,Z2952,(R Z4644 u126 126)⟩,⟨⟨Z993,(R (R (R Z7174 u16 16) u74 74) u80 80),Z993,Z993⟩,(R (R Z2204 u74 74) u110 110),Z3321,(R (R Z5009 u93 93) u124 124)⟩,⟨⟨Z1254,(R (R Z7370 u16 16) u80 80),Z1254,Z1254⟩,(R u113 Z2506 113),Z3613,(R (R Z5380 u96 96) u126 126)⟩⟩,⟨⟨⟨Z185,(R (R Z5765 u96 96) u124 124),Z185,Z185⟩,Z1778,Z2757,Z3874⟩,⟨⟨(R u107 Z554 107),(R Z5871 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,Z2043,(R Z3047 u124 124),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨Z1021,(R (R Z7297 u16 16) u80 80),Z1021,Z1021⟩,(R u43 Z2243 43),Z3390,(R Z5040 u126 126)⟩,⟨⟨(R u90 (R Z1357 u74 74) 90),Z7398,(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,(R u49 Z2529 49),Z3671,(R (R Z5468 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5665 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1421,(R u113 Z2603 113),Z3724⟩,⟨⟨Z309,(R Z5785 u96 96),Z309,Z309⟩,Z1859,(R u87 Z2831 87),Z4252⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z6286 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2077,Z3255,(R (R Z4866 u96 96) u126 126)⟩,⟨⟨(R Z1068 u23 23),(R (R Z7321 u16 16) u80 80),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u45 Z2307 45),Z3488,(R Z5271 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5710 u93 93) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1572,Z2666,Z3795⟩,⟨⟨(R u70 Z380 70),(R Z5829 u124 124),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1884,Z2885,(R Z4576 u96 96)⟩,⟨⟨Z936,(R (R (R Z7037 u16 16) u74 74) u80 80),Z936,Z936⟩,Z2097,(R u64 Z3276 64),(R (R Z4901 u124 124) u126 126)⟩,⟨⟨(R u87 Z1196 87),(R (R Z7346 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3534,(R Z5305 u126 126)⟩⟩,⟨⟨⟨Z163,(R (R Z5751 u93 93) u124 124),Z163,Z163⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2714 113),Z3843⟩,⟨⟨(R Z483 u26 26),(R Z5857 u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1966 u6 6),(R Z2970 u26 26),(R Z4684 u124 124)⟩,⟨⟨Z1002,(R (R (R Z7178 u16 16) u74 74) u80 80),Z1002,Z1002⟩,(R u43 Z2218 43),Z3325,(R Z5015 u96 96)⟩,⟨⟨(R Z1279 u26 26),(R (R Z7379 u16 16) u80 80),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u113 Z2511 113),Z3618,(R Z5410 u126 126)⟩⟩,⟨⟨⟨Z189,(R Z5769 u96 96),Z189,Z189⟩,Z1782,(R Z2783 u86 86),(R Z4012 u96 96)⟩,⟨⟨Z579,(R (R Z6233 u16 16) u80 80),Z579,Z579⟩,Z2048,Z3067,(R Z4782 u126 126)⟩,⟨⟨Z1026,(R (R Z7302 u16 16) u80 80),Z1026,Z1026⟩,(R u43 Z2247 43),Z3399,(R Z5051 u124 124)⟩,⟨Z1374,(R u113 Z2549 113),Z3677,(R (R Z5472 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5491 u86 86) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1390,(R u113 Z2554 113),Z3688⟩,⟨⟨(R u1 Z206 1),(R Z5774 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u107 Z1815 107),(R Z2809 u23 23),Z4048⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z6240 u16 16) u80 80),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z2056,(R u45 Z3117 45),(R (R Z4849 u93 93) u96 96)⟩,⟨⟨Z1031,(R (R Z7308 u16 16) u80 80),Z1031,Z1031⟩,(R u43 Z2252 43),Z3420,(R (R Z5219 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5677 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z1441 90),Z2628,Z3756⟩,⟨⟨(R u87 Z340 87),(R Z5794 u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1869,Z2843,Z4512⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6765 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2084,(R u64 Z3265 64),(R Z4880 u124 124)⟩,⟨⟨Z1108,(R (R Z7328 u16 16) u80 80),Z1108,Z1108⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3498,(R Z5276 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5722 u93 93) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1584,Z2677,Z3811⟩,⟨⟨(R u70 Z395 70),(R Z5836 u124 124),(R u70 Z395 70),(R u70 Z395 70)⟩,Z1889,Z2893,(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R Z962 u23 23),(R (R Z7058 u16 16) u80 80),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u109 (R u107 Z2141 107) 109),(R u64 Z3281 64),Z4943⟩,⟨⟨Z1215,(R (R Z7351 u16 16) u80 80),Z1215,Z1215⟩,(R (R Z2483 u80 80) u110 110),Z3561,(R (R Z5317 u86 86) u96 96)⟩⟩,⟨⟨⟨Z172,(R Z5757 u96 96),Z172,Z172⟩,(R u113 (R u65 Z1723 65) 113),Z2734,Z3854⟩,⟨⟨(R u43 Z531 43),(R Z5864 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1981,(R (R Z2993 u124 124) u126 126),(R Z4701 u126 126)⟩,⟨⟨Z1009,(R (R (R Z7184 u16 16) u74 74) u80 80),Z1009,Z1009⟩,(R u107 Z2230 107),Z3351,(R Z5020 u96 96)⟩,⟨⟨(R u94 (R u90 Z1338 90) 94),(R (R Z7385 u16 16) u80 80),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u113 Z2521 113),Z3637,(R (R Z5456 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5500 u86 86) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1395,(R u113 Z2558 113),Z3710⟩,⟨⟨(R u65 Z239 65),(R Z5778 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1837,(R u87 Z2817 87),(R Z4116 u126 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z6248 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2062,(R u64 Z3169 64),(R Z4859 u96 96)⟩,⟨⟨Z1035,(R (R Z7313 u16 16) u80 80),Z1035,Z1035⟩,(R u107 Z2273 107),Z3439,(R (R Z5258 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5699 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1464 u96 96) u124 124),Z2649,Z3763⟩,⟨⟨Z359,(R Z5808 u124 124),Z359,Z359⟩,Z1876,Z2853,(R Z4556 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6769 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2089,(R u64 Z3269 64),(R Z4891 u124 124)⟩,⟨⟨(R u87 Z1178 87),(R (R Z7333 u16 16) u80 80),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 Z2334 45),Z3506,(R Z5289 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5735 u93 93) u124 124),Z141,Z141⟩,(R u87 Z1615 87),Z2681,Z3818⟩,⟨⟨(R u65 Z446 65),Z5846,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u109 Z1930 109),(R u113 Z2930 113),(R Z4616 u126 126)⟩,⟨⟨Z989,(R (R Z7066 u16 16) u80 80),Z989,Z989⟩,Z2177,Z3317,Z4997⟩,⟨⟨(R u87 Z1234 87),(R (R Z7357 u16 16) u80 80),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u49 Z2490 49),Z3581,(R Z5373 u96 96)⟩⟩,⟨⟨⟨Z181,(R Z5761 u96 96),Z181,Z181⟩,Z1755,Z2754,Z3866⟩,⟨⟨(R u107 Z547 107),(R Z5868 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,Z2018,(R u107 Z3037 107),Z4708⟩,⟨⟨Z1018,(R (R Z7294 u16 16) u80 80),Z1018,Z1018⟩,(R u107 Z2240 107),Z3359,(R Z5033 u124 124)⟩,⟨⟨(R u94 (R u90 Z1346 90) 94),(R (R Z7392 u16 16) u80 80),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u49 Z2525 49),Z3653,(R (R Z5465 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5506 u86 86) u124 124) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1418,(R u49 Z2588 49),Z3718⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R Z5782 u96 96),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,Z1853,(R u87 Z2822 87),Z4224⟩,⟨⟨(R Z748 u16 16),(R (R Z6268 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2069,Z3229,(R Z4863 u96 96)⟩,⟨⟨Z1051,(R (R Z7317 u16 16) u80 80),Z1051,Z1051⟩,(R u45 Z2299 45),Z3464,(R Z5268 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5705 u124 124) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1484,Z2653,Z3773⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z5814 u124 124) u126 126),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,Z1881,Z2873,(R Z4569 u96 96)⟩,⟨⟨(R Z907 u26 26),(R (R Z6775 u16 16) u80 80),(R Z907 u26 26),(R Z907 u26 26)⟩,Z2093,(R u64 Z3273 64),Z4897⟩,⟨⟨(R u87 Z1182 87),(R (R Z7339 u16 16) u80 80),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3521,(R Z5300 u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z5747 u93 93) u124 124),Z159,Z159⟩,(R (R Z1621 u93 93) u96 96),(R u113 Z2708 113),Z3825⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5851 u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1960,Z2958,Z4648⟩,⟨⟨Z997,(R (R (R Z7175 u16 16) u74 74) u80 80),Z997,Z997⟩,(R (R Z2206 u74 74) u110 110),Z3322,(R Z5012 u96 96)⟩,⟨⟨Z1266,(R (R Z7373 u16 16) u80 80),Z1266,Z1266⟩,(R u113 Z2507 113),Z3614,(R Z5395 u126 126)⟩⟩,⟨⟨⟨Z186,(R (R Z5766 u96 96) u126 126),Z186,Z186⟩,Z1779,Z2763,Z3875⟩,⟨⟨(R u107 Z556 107),(R (R Z5872 u124 124) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2044,(R u64 Z3063 64),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨Z1022,(R (R Z7299 u16 16) u80 80),Z1022,Z1022⟩,(R u43 Z2244 43),Z3392,(R Z5045 u126 126)⟩,⟨Z1360,(R u49 Z2530 49),Z3672,(R (R Z5469 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5667 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1423,(R u113 Z2604 113),Z3733⟩,⟨⟨(R Z323 u23 23),(R (R (R Z5786 u96 96) u124 124) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1862,(R u87 Z2833 87),Z4296⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z6288 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2078,(R Z3258 u128 128),(R Z4867 u96 96)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R Z7322 u16 16) u80 80),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R u45 Z2310 45),Z3491,(R Z5272 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5712 u93 93) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1573,Z2667,Z3797⟩,⟨⟨(R u70 Z382 70),(R Z5830 u126 126),(R u70 Z382 70),(R u70 Z382 70)⟩,Z1885,(R Z2887 u128 128),(R (R Z4577 u96 96) u124 124)⟩,⟨⟨Z956,(R (R Z7053 u16 16) u80 80),Z956,Z956⟩,Z2101,(R u64 Z3277 64),(R Z4902 u124 124)⟩,⟨⟨(R u87 Z1197 87),(R (R Z7347 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3553,(R Z5307 u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5753 u96 96),Z164,Z164⟩,(R u49 (R u1 Z1694 1) 49),(R u113 Z2718 113),Z3845⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5858 u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R Z1967 u6 6),(R Z2971 u26 26),(R Z4688 u126 126)⟩,⟨⟨Z1003,(R (R (R Z7180 u16 16) u74 74) u80 80),Z1003,Z1003⟩,(R u43 Z2223 43),Z3326,(R Z5016 u96 96)⟩,⟨⟨(R u90 Z1283 90),(R (R Z7380 u16 16) u80 80),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u113 Z2513 113),Z3620,(R Z5413 u126 126)⟩⟩,⟨⟨⟨Z190,(R Z5770 u96 96),Z190,Z190⟩,Z1784,(R (R Z2784 u86 86) u126 126),Z4020⟩,⟨⟨(R Z588 u16 16),(R (R Z6234 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2049,(R u64 Z3070 64),(R (R Z4803 u86 86) u96 96)⟩,⟨⟨Z1027,(R (R Z7303 u16 16) u80 80),Z1027,Z1027⟩,(R u43 Z2248 43),Z3412,(R Z5052 u126 126)⟩,⟨Z1375,(R u113 Z2550 113),Z3679,(R (R Z5478 u86 86) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15008 ok15008)
