import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s18570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 1035920284480454790) (lf 1008918473160097838) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 936836692819181580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826572574799)) (node (node (lf 79791760605869320014209028) (lf 123153758814243) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941189316623) (lf 1117005965339246656) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 1098969579281874982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1121531563521933528)) (node (node (lf 44531361882121) (lf 83571205570584) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 131949852065904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 7674701315354766327856) (lf 1826971) (lf 1826971)) (lf 3522833)) (node (node (lf 7969822190145161560200) (lf 954855485616783400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681079912863791333380) (lf 1004403883784994864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3375433))) (node (node (node (lf 1335435) (lf 107212585287704) (lf 1335435) (lf 1335435)) (node (lf 57728186064937) (lf 100064014368822) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 738678309348737038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7584161841)) (node (node (lf 1006739467) (lf 9150296708473952649232) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688721) (lf 136347898544192) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038938879508502) (lf 1044931881311469616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523849841)) (node (node (lf 7674566190327676371080) (lf 927825094444171288) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 1004403881369075724) (lf 16711622839) (lf 16711622839)) (lf 794719) (lf 3490079)) (node (node (lf 1810573) (lf 92367433465896) (lf 1810573) (lf 1810573)) (node (lf 13893181639) (lf 7674476113383164837896) (lf 13893181639) (lf 13893181639)) (lf 62129453998121) (lf 3424597))) (node (node (node (lf 11074117765) (lf 109964249595968) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 136347495432250) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750363153) (lf 765699907515662356) (lf 53331750363153) (lf 53331750363153)) (lf 7852679219)) (node (node (lf 81000834017446539126980612) (lf 918813493921579024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920813158002606098) (lf 927853681880711244) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288981) (lf 1062953976402378814) (lf 6510288981) (lf 6510288981)) (lf 8120967233)) (node (node (lf 1220755) (lf 86865713938462) (lf 1220755) (lf 1220755)) (node (lf 69823350956091) (lf 90170691575844) (lf 69823350956091) (lf 69823350956091)) (lf 876647) (lf 3375405)) (node (node (lf 10805829777) (lf 8322023468) (lf 10805829777) (lf 10805829777)) (node (lf 128107668906181) (lf 1098966279136378888) (lf 128107668906181) (lf 128107668906181)) (lf 9150634525732254580904) (lf 3162467))) (node (node (node (lf 11208417415) (lf 1117002671837872200) (lf 11208417415) (lf 11208417415)) (node (lf 128654337392778) (lf 927851479636181056) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178579089) (lf 855774099891798052) (lf 132505178579089) (lf 132505178579089)) (lf 8523800691)) (node (node (lf 81604190059559036492267526) (lf 1008885489824694288) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 2007189) (lf 1117005965608026190) (lf 2007189) (lf 2007189)) (node (lf 16711885001) (lf 7010564478907416199204) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 12282159251) (lf 1116979577060065310) (lf 12282159251) (lf 12282159251)) (node (lf 12819284126) (lf 129756533358700) (lf 12819284126) (lf 12819284126)) (lf 7047258149) (lf 3391803)) (node (node (lf 10773348921001831055364) (lf 136347898544172) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 7674728314962298044424) (lf 15772278987) (lf 15772278987)) (lf 1941613) (lf 3244399)))) (node (node (node (node (lf 155655) (lf 918841536031588368) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 1117015860944044078) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 6272631652368769122316) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422)) (node (node (lf 110511187370119) (lf 1117024662070427760) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 1080980466318344256) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 855777398426681386) (lf 134704470204565) (lf 134704470204565)) (lf 1121531562716496056)) (node (node (lf 79724190736521) (lf 83571339903000) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1004392885984198664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321749) (lf 3227925)) (node (node (lf 3959644171) (lf 1008898681950552104) (lf 3959644171) (lf 3959644171)) (node (lf 117111747289221) (lf 1044957720908464176) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3375437))) (node (node (node (lf 1409359877) (lf 1116999920575774750) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 1008906380411404342) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412365) (lf 801728704132038670) (lf 53331750412365) (lf 53331750412365)) (lf 132507192074417)) (node (node (lf 10403029131) (lf 918813493921415184) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672337) (lf 927851482723237960) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023641) (lf 828760198708920370) (lf 2023641) (lf 2023641)) (lf 8523817057)) (node (node (lf 82814444134824463330082835) (lf 1008889887871205400) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622825) (lf 122606285078542) (lf 16711622825) (lf 16711622825)) (lf 1843423) (lf 3260709)) (node (node (lf 10551960965571011592206) (lf 8321876012) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 720657313366704136) (lf 57729796874309) (lf 57729796874309)) (lf 108807456308923179341512744) (lf 3424599))) (node (node (node (lf 13221798021) (lf 123158389325888) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 954875276826345530) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085573325) (lf 882793497827508244) (lf 123709085573325) (lf 123709085573325)) (lf 68727329415253)) (node (node (lf 9731940485) (lf 1080943082922835984) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 1008918475173527628) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 1098986071956291652) (lf 6510288969) (lf 6510288969)) (lf 3195139)) (node (node (lf 1220741) (lf 819741997895434270) (lf 1220741) (lf 1220741)) (node (lf 69823350956079) (lf 116009618112550) (lf 69823350956079) (lf 69823350956079)) (lf 1925349) (lf 3506479)) (node (node (lf 15100813457) (lf 109959619084332) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906121) (lf 6494019600652427411464) (lf 128107668906121) (lf 128107668906121)) (lf 7449976939) (lf 3178857))) (node (node (node (lf 40133315338247) (lf 1080976073842098252) (lf 40133315338247) (lf 40133315338247)) (node (lf 24741897609229) (lf 109959484866624) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 1062939682751217700) (lf 132506252353681) (lf 132506252353681)) (lf 16712130791)) (node (node (lf 113810124972175) (lf 1116971880747565072) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772796967) (lf 1008922873220038740) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 7010591501604692099110) (lf 1007709) (lf 1007709)) (lf 3293449)) (node (node (lf 1253401) (lf 900806795349000222) (lf 1253401) (lf 1253401)) (node (lf 12819284126) (lf 1004393987374891044) (lf 12819284126) (lf 12819284126)) (lf 7852564549) (lf 3375425)) (node (node (lf 1026913085091496068) (lf 4295442478) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 9002947931467330224136) (lf 44535388872717) (lf 44535388872717)) (lf 59930162339885) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 107212048400400) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 136347898544174) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 8560054939110678544396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7584211053)) (node (node (lf 110511187435657) (lf 136352529105016) (lf 110511187435657) (lf 110511187435657)) (node (lf 61027123585039) (lf 1080987063388209216) (lf 61027123585039) (lf 61027123585039)) (node (lf 9002984002601856041108) (lf 1062942981286101034) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389615675)) (node (node (lf 114908697059465) (lf 1008889885857677336) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772715033) (lf 1004407179635572744) (lf 31339772715033) (lf 31339772715033)) (lf 8389369941) (lf 3375385)) (node (node (lf 10671579275) (lf 92367298756648) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 1004410481794383934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257863) (lf 3359055))) (node (node (node (lf 2483134469) (lf 10939269164) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 1116992771468492854) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523123217) (lf 1098966279539032078) (lf 44535523123217) (lf 44535523123217)) (lf 132507057660081)) (node (node (lf 11476787339) (lf 79169132544016) (lf 11476787339) (lf 11476787339)) (node (lf 132503030800529) (lf 1008916276150272072) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827015) (lf 1062947379332612146) (lf 1827015) (lf 1827015)) (lf 8523620417)) (node (node (lf 46730922074117) (lf 1116976278928293912) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638576115755) (lf 1004399483456716814) (lf 34638576115755) (lf 34638576115755)) (lf 12986944728738600517712) (lf 3211559)) (node (node (lf 86441664369572064459407374) (lf 8456192044) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135164195684672269221896) (lf 765699906710355976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905372803303) (lf 3391835))) (node (node (node (lf 1543577607) (lf 10939760704) (lf 1543577607) (lf 1543577607)) (node (lf 25841543503883) (lf 123153624596538) (lf 25841543503883) (lf 25841543503883)) (node (lf 132505178595529) (lf 1071944682177413140) (lf 132505178595529) (lf 132505178595529)) (lf 13724936101522781798484)) (node (node (lf 25839664226315) (lf 900799098767605776) (lf 25839664226315) (lf 25839664226315)) (node (lf 2007219) (lf 1117004866230616140) (lf 2007219) (lf 2007219)) (node (lf 8120901657) (lf 1062977066146562152) (lf 8120901657) (lf 8120901657)) (lf 3260675)) (node (node (lf 3691192343) (lf 1116979577060016158) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705591) (lf 116010289201200) (lf 69823216705591) (lf 69823216705591)) (lf 1892547) (lf 3309875)) (node (node (lf 352291) (lf 1080977167783411756) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 6789194527430081380360) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603) (lf 3309929))) (node (node (node (lf 40133852274697) (lf 113262784921678) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 1008918473160097856) (lf 59926672416805) (lf 59926672416805)) (node (lf 942163) (lf 792724804620124198) (lf 942163) (lf 942163)) (lf 8121131113)) (node (node (lf 927828394321764490) (lf 711652312329994264) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101717107957927) (lf 116556689277012) (lf 101717107957927) (lf 101717107957927)) (node (lf 679963) (lf 7010555475006696325162) (lf 679963) (lf 679963)) (lf 3293453)) (node (node (lf 10330573028832560988168) (lf 1008893186271871006) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 1004403882979688484) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16443580645) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 113254932676654) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827885064449117683724) (lf 738678309214519308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 110016382146554406048989228) (lf 3342709)))) (node (node (node (node (lf 1204359) (lf 1116976278525206552) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 927841584031465526) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 7674674273965792755724) (lf 131405666967695) (lf 131405666967695)) (lf 7584210993)) (node (node (lf 7379454313395251101828) (lf 9150269686876188377104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189365801) (lf 1117024657037197376) (lf 26941189365801) (lf 26941189365801)) (node (lf 679959) (lf 828759099197292592) (lf 679959) (lf 679959)) (lf 8523800687)) (node (node (lf 114908697043081) (lf 83571339952152) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279021593) (lf 1004392886252634124) (lf 66524279021593) (lf 66524279021593)) (lf 1843421) (lf 3359007)) (node (node (lf 1319053) (lf 927833890671411240) (lf 1319053) (lf 1319053)) (node (lf 6912811079) (lf 1099000917376532542) (lf 6912811079) (lf 6912811079)) (lf 15503777959) (lf 3539279))) (node (node (node (lf 9463472261) (lf 107214598553654) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222821) (lf 113254932676666) (lf 101716705222821) (lf 101716705222821)) (node (lf 62127843418185) (lf 7674611224670521081870) (lf 62127843418185) (lf 62127843418185)) (lf 8892402629997261095088)) (node (node (lf 1155085) (lf 1116971880478621712) (lf 1155085) (lf 1155085)) (node (lf 131953274978448) (lf 1117002667073142856) (lf 131953274978448) (lf 131953274978448)) (node (lf 1630359) (lf 936849888300892216) (lf 1630359) (lf 1630359)) (lf 8389533793)) (node (node (lf 10182981044251920580612) (lf 86869740453918) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 1062972117136277518) (lf 1564735) (lf 1564735)) (lf 1013431976714764448) (lf 3162411)) (node (node (lf 8191210140627843104910) (lf 116553870213164) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035271) (lf 882793497022201864) (lf 128107132035271) (lf 128107132035271)) (lf 136904835670185) (lf 3440993))) (node (node (node (lf 9597689991) (lf 13087260736) (lf 9597689991) (lf 9597689991)) (node (lf 11476942986) (lf 136347764326458) (lf 11476942986) (lf 11476942986)) (node (lf 123709085556937) (lf 765702107344224292) (lf 123709085556937) (lf 123709085556937)) (lf 16712114389)) (node (node (lf 43433863553039) (lf 927820696531877904) (lf 43433863553039) (lf 43433863553039)) (node (lf 2007225) (lf 1008919574550937678) (lf 2007225) (lf 2007225)) (node (lf 14564368537) (lf 8781397866791225835556) (lf 14564368537) (lf 14564368537)) (lf 3326211)) (node (node (lf 10671562903) (lf 927828389891932190) (lf 10671562903) (lf 10671562903)) (node (lf 34638307647519) (lf 122608298491966) (lf 34638307647519) (lf 34638307647519)) (lf 1876069) (lf 3424567)) (node (node (lf 1400995) (lf 123153758814252) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 8781442887394336833544) (lf 5302231115) (lf 5302231115)) (lf 16040943819) (lf 3244397))) (node (node (node (lf 79791760533807327459983364) (lf 123153624596515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941189349415) (lf 112158642372672) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728659) (lf 936839992696242214) (lf 1728659) (lf 1728659)) (lf 136905775554793)) (node (node (lf 26939175854093) (lf 83567179038744) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 1117015861346893920) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 7010591503803715354666) (lf 1827037) (lf 1827037)) (lf 3375377)) (node (node (lf 7969714099905612644488) (lf 1116979577328959518) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 1004407181648838694) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3260741)) (node (node (lf 88859811120685952352403462) (lf 8322023470) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 801728703997820940) (lf 114912724033677) (lf 114912724033677)) (lf 131957302051020) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 1008919572671741998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898132620) (lf 1044923083876270092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856700463)) (node (node (lf 84122371432583) (lf 123156242088032) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060967) (lf 113258019799104) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 792727003643379754) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1121531563521933496)) (node (node (lf 10035389090457605750796) (lf 83571339788312) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651925142) (lf 136347898577016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 8560145035292481929272) (lf 2056395) (lf 2056395)) (lf 3358995)) (node (node (lf 2080595979) (lf 1116985074618040360) (lf 2080595979) (lf 2080595979)) (node (lf 97926681115941660810297348) (lf 950363986791481392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 3408201))) (node (node (node (lf 1597579) (lf 107212987432990) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 918834387998048310) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 747685508603494414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192107241)) (node (node (lf 2885787659) (lf 711647914283483152) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605737) (lf 8456732736) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 1062946279820984368) (lf 1777875) (lf 1777875)) (lf 8523849825)) (node (node (lf 7674638247921714299016) (lf 927825094578389016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 136901614297257) (lf 950363984375562252) (lf 136901614297257) (lf 136901614297257)) (lf 778319) (lf 3522847)) (node (node (lf 990879889287708812) (lf 4295344172) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13893165191) (lf 8707493781512778776584) (lf 13893165191) (lf 13893165191)) (lf 66527500509225) (lf 3473749))) (node (node (node (lf 13221601413) (lf 112163272884288) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 8322023482) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843385361) (lf 792721505279934484) (lf 62127843385361) (lf 62127843385361)) (lf 16846332147)) (node (node (lf 9887797121270329483268) (lf 927820693310537744) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11289920815357025861650) (lf 954875279510765644) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973385289) (lf 936856485370658884) (lf 5973385289) (lf 5973385289)) (lf 7584096321)) (node (node (lf 10268876933) (lf 1008893184392413214) (lf 10268876933) (lf 10268876933)) (node (lf 35738356211743) (lf 116009483894820) (lf 35738356211743) (lf 35738356211743)) (lf 942183) (lf 3391789)) (node (node (lf 15100813471) (lf 8456241196) (lf 15100813471) (lf 15100813471)) (node (lf 128106595131529) (lf 6272631650169745866760) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579047833768) (lf 3195235))) (node (node (node (lf 13356032135) (lf 109964250021960) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 1008916274136809536) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353737) (lf 882795697656070180) (lf 132506252353737) (lf 132506252353737)) (lf 7986896951)) (node (node (lf 81605370723237347941498886) (lf 9150666003643397701648) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098979476094877844) (lf 1117005965742243918) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 14564270233) (lf 7010591500505180471332) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 10671546503) (lf 86869740617758) (lf 10671546503) (lf 10671546503)) (node (lf 1564854) (lf 129757338665068) (lf 1564854) (lf 1564854)) (lf 7852630117) (lf 3473723)) (node (node (lf 10773348923200854310916) (lf 8456732716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 8560226073697495678984) (lf 1679437) (lf 1679437)) (lf 68727060930637) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 1008913528579162128) (lf 548875) (lf 548875)) (node (lf 31338833174565) (lf 123153624596526) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523106831) (lf 6493992581253686394892) (lf 44535523106831) (lf 44535523106831)) (lf 132507192090831)) (node (node (lf 84122371432581) (lf 131954482577520) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637770743823) (lf 1117009263874179136) (lf 34637770743823) (lf 34637770743823)) (node (lf 9003002018649834406084) (lf 882798996190953514) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1121530463204868280)) (node (node (lf 97316511015053) (lf 900803493190172696) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515577) (lf 1004393985495842824) (lf 1515577) (lf 1515577)) (lf 6510321741) (lf 3277077)) (node (node (lf 1302683) (lf 9150404808059149271080) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 1062972119417978928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927719) (lf 3391821))) (node (node (node (lf 2483101701) (lf 107212987924510) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 1008906380545622070) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434573) (lf 828750301896310798) (lf 62127843434573) (lf 62127843434573)) (lf 132507191877809)) (node (node (lf 11476770955) (lf 1080943082922672144) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 927851482857455688) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777815) (lf 882803394237464626) (lf 1777815) (lf 1777815)) (lf 8523817025)) (node (node (lf 7748434236364146507923) (lf 1080947481775046680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1004392886386851854) (lf 16711622809) (lf 16711622809)) (lf 1827023) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 8456093740) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 7674512142180183867400) (lf 44535120437257) (lf 44535120437257)) (lf 108807751456828358694338600) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 131954482479168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118009301034123428) (lf 113258154016826) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132505178595533) (lf 936836693356052500) (lf 132505178595533) (lf 132505178595533)) (lf 68727597867093)) (node (node (lf 13758505101) (lf 1116971880478670864) (lf 13758505101) (lf 13758505101)) (node (lf 1515699) (lf 1080976069077368908) (lf 1515699) (lf 1515699)) (node (lf 6510288921) (lf 1044949473497514064) (lf 6510288921) (lf 6510288921)) (lf 3219847)) (node (node (lf 1745045) (lf 819742002056183838) (lf 1745045) (lf 1745045)) (node (lf 69823350956063) (lf 122606687879206) (lf 69823350956063) (lf 69823350956063)) (lf 1990885) (lf 3162419)) (node (node (lf 1008894837821472912) (lf 1080976068271767596) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769540) (lf 7010528434717234380808) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742763) (lf 3211625))) (node (node (node (lf 40133852209159) (lf 1117004870861127756) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403964965) (lf 109959619084352) (lf 59926403964965) (lf 59926403964965)) (node (lf 8265082710607389065360) (lf 1071946882005975076) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712130743)) (node (node (lf 711647915559436422) (lf 1116971880881782800) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930791) (lf 1080980467123880020) (lf 34638441930791) (lf 34638441930791)) (node (lf 761883) (lf 7231979452087373643814) (lf 761883) (lf 761883)) (lf 3326217)) (node (node (lf 31337759285257) (lf 918821193724297246) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592313) (lf 1004396186398179364) (lf 4362592313) (lf 4362592313)) (lf 7852564517) (lf 3408193)) (node (node (lf 1368103) (lf 123151745237038) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 6272532573176966791180) (lf 59928551661581) (lf 59928551661581)) (lf 68726792233005) (lf 3195253)))) (node (node (node (node (lf 1335429) (lf 107212048416784) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 8456732718) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 8707628891700623392780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946257)) (node (node (lf 110512261177481) (lf 10939777148) (lf 110512261177481) (lf 110512261177481)) (node (lf 91276186993368266130636814) (lf 1117015860944044096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002017000365523092) (lf 1071950180540858410) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523833403)) (node (node (lf 97317584773263) (lf 1080947480969347096) (lf 97317584773263) (lf 97317584773263)) (node (lf 66524279136281) (lf 950373879711924232) (lf 66524279136281) (lf 66524279136281)) (lf 8389369933) (lf 3424537)) (node (node (lf 10805797005) (lf 92367432974376) (lf 10805797005) (lf 10805797005)) (node (lf 8412670172895966150788) (lf 1004417078864248894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3440975))) (node (node (node (lf 4630618117) (lf 4496818220) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 100064014860342) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412305) (lf 6272631653468280750094) (lf 53331750412305) (lf 53331750412305)) (lf 132506789224625)) (node (node (lf 11476885643) (lf 1116971880478523408) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 9150666034429723279432) (lf 11879645328) (lf 11879645328)) (node (lf 2023647) (lf 1071954578587369522) (lf 2023647) (lf 2023647)) (lf 8389599345)) (node (node (lf 1243006692703223812) (lf 83571340443672) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11584834533905444192282) (lf 1004403881503293454) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123709622460577) (lf 3227943)) (node (node (lf 105014166282383) (lf 109955995140140) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877768) (lf 792721504474628104) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905372803273) (lf 3318163))) (node (node (node (lf 2617319431) (lf 8322048064) (lf 2617319431) (lf 2617319431)) (node (lf 58827831877675) (lf 123153758814266) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912858284177) (lf 1098966279941685268) (lf 114912858284177) (lf 114912858284177)) (lf 13724936103172250566740)) (node (node (lf 25839664226311) (lf 918813497142902800) (lf 25839664226311) (lf 25839664226311)) (node (lf 16443138213) (lf 112158642765900) (lf 16443138213) (lf 16443138213)) (node (lf 15101272277) (lf 1099005863165591656) (lf 15101272277) (lf 15101272277)) (lf 3285391)) (node (node (lf 3691241495) (lf 86869874786334) (lf 3691241495) (lf 3691241495)) (node (lf 34638576082975) (lf 122607358967856) (lf 34638576082975) (lf 34638576082975)) (lf 1925315) (lf 3326259)) (node (node (lf 417827) (lf 113258019799084) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 7674638242969750470664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091) (lf 3342697))) (node (node (node (lf 40134926016521) (lf 1117009268907638868) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416781) (lf 1080976068271767616) (lf 59926672416781) (lf 59926672416781)) (node (lf 679955) (lf 801732003874881574) (lf 679955) (lf 679955)) (lf 8121131065)) (node (node (lf 927828394321764486) (lf 711652312464211992) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802102669491) (lf 1080987064193646688) (lf 135802102669491) (lf 135802102669491)) (node (lf 614427) (lf 7674638261661448142890) (lf 614427) (lf 614427)) (lf 3326221)) (node (node (lf 84122774184073) (lf 1008893186406088734) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 1004407181514620964) (lf 565315) (lf 565315)) (lf 15638241477) (lf 3178821)) (node (node (lf 88859811120685952419553314) (lf 123151745286190) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100344827939109294114947084) (lf 747685508469276684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057873101) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 1116999920173121560) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 1008906378532094006) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 7674728317161321299980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584194665)) (node (node (lf 7379454317793767399558) (lf 684626316519211024) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622125) (lf 131949717749824) (lf 35737416622125) (lf 35737416622125)) (node (lf 974919) (lf 855780696961564720) (lf 974919) (lf 974919)) (lf 8523735103)) (node (node (lf 114910844559501) (lf 900803496679899160) (lf 114910844559501) (lf 114910844559501)) (node (lf 11511308765289750265880) (lf 1004396184787566604) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14832804045) (lf 3408159)) (node (node (lf 1810593) (lf 9150539916047970631720) (lf 1810593) (lf 1810593)) (node (lf 4899528711) (lf 720652915320127496) (lf 4899528711) (lf 4899528711)) (lf 9076870068535266164902) (lf 3244369))) (node (node (node (lf 10000343173) (lf 13086752826) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 116553870213178) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388905489) (lf 8707628892800135020558) (lf 44535388905489) (lf 44535388905489)) (lf 1085498367650955440)) (node (node (lf 42334217707533) (lf 79173159174160) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 1117002667207360584) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 1044936279357980728) (lf 2023575) (lf 2023575)) (lf 8389533761)) (node (node (lf 1243039678052057092) (lf 86869874671646) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356244535) (lf 116009215361044) (lf 35738356244535) (lf 35738356244535)) (lf 1013431976714698912) (lf 3195179)) (node (node (lf 8191210140627843072142) (lf 123151745286188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147913) (lf 936836692550746120) (lf 128106595147913) (lf 128106595147913)) (lf 9150666052579048063176) (lf 3490145))) (node (node (node (lf 10134560903) (lf 918844288233209928) (lf 10134560903) (lf 10134560903)) (node (lf 15704875170) (lf 136347898544186) (lf 15704875170) (lf 15704875170)) (node (lf 132505178579145) (lf 792723705108496420) (lf 132505178579145) (lf 132505178579145)) (lf 1117027414004498644)) (node (node (lf 43432789794827) (lf 954842294161932304) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443187365) (lf 1008919574685155406) (lf 16443187365) (lf 16443187365)) (node (lf 15101272265) (lf 6494019616045590200356) (lf 15101272265) (lf 15101272265)) (lf 3350935)) (node (node (lf 10268893319) (lf 954849988058808350) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672815) (lf 116011631378500) (lf 69823216672815) (lf 69823216672815)) (lf 7315726437) (lf 3178809)) (node (node (lf 1466531) (lf 131949717749804) (lf 1466531) (lf 1466531)) (node (lf 5167996939) (lf 7674647250169005228040) (lf 5167996939) (lf 5167996939)) (lf 16040943787) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 123156242071648) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637904994347) (lf 954876376337989696) (lf 34637904994347) (lf 34637904994347)) (node (lf 1744981) (lf 1044926383753330726) (lf 1744981) (lf 1744981)) (lf 136905775456441)) (node (node (lf 44531361898509) (lf 900803493190008856) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642841255) (lf 123153759043680) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 8707746001783609655338) (lf 1810643) (lf 1810643)) (lf 3408145)) (node (node (lf 7969822190145161576596) (lf 1116979577463177246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 1004399485335765034) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3293509)) (node (node (lf 127005875314855) (lf 8456241198) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886822541) (lf 828750301762093068) (lf 130305886822541) (lf 130305886822541)) (lf 130307833233612) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 113258154016814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 1062937482385784844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438094895)) (node (node (lf 92918464454791) (lf 123153758814275) (lf 92918464454791) (lf 92918464454791)) (node (lf 34637770743847) (lf 113258154016832) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400632852) (lf 801734202898137130) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531563521802424)) (node (node (lf 10035389090457605750792) (lf 819738703387082776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076626847213796245654) (lf 1004380791356112904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1663131) (lf 3178773)) (node (node (lf 3959676955) (lf 92367298592808) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943859833552900) (lf 1004407182319927344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 918841536971112478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 927841587118587958) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 765699907113009166) (lf 1712209) (lf 1712209)) (lf 132507192107217)) (node (node (lf 2885804043) (lf 711647914417700880) (lf 2885804043) (lf 2885804043)) (node (lf 26941055115281) (lf 918844283468480584) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827033) (lf 1071953479075741744) (lf 1827033) (lf 1827033)) (lf 8523849793)) (node (node (lf 1204243) (lf 954846692208443416) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 1004407179904008204) (lf 136901614297241) (lf 136901614297241)) (lf 1040479) (lf 3178789)) (node (node (lf 1302559) (lf 112155286683692) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 6272532570977943535624) (lf 1646665) (lf 1646665)) (lf 108807751488355205487820872) (lf 3539285))) (node (node (node (lf 11074183301) (lf 113262784528448) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 8456241210) (lf 101716705222793) (lf 101716705222793)) (node (lf 101553901350691461298487368) (lf 801728704534691860) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 16846315699)) (node (node (lf 9731940491) (lf 954842291477413904) (lf 9731940491) (lf 9731940491)) (node (lf 92487031319406406267060242) (lf 954875279644983372) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120901717) (lf 1044942876427747396) (lf 8120901717) (lf 8120901717)) (lf 3162371)) (node (node (lf 1253525) (lf 86869874688030) (lf 1253525) (lf 1253525)) (node (lf 69823350956087) (lf 90170691674148) (lf 69823350956087) (lf 69823350956087)) (lf 106994141370981130044981282) (lf 3506477)) (node (node (lf 10805780625) (lf 1080973869248479276) (lf 10805780625) (lf 10805780625)) (node (lf 128107668971721) (lf 7674584199774221926408) (lf 128107668971721) (lf 128107668971721)) (lf 9150666052578913616040) (lf 3228003))) (node (node (node (lf 1122313) (lf 109964250038344) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1080973869248479296) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 936838893184614436) (lf 123709085524113) (lf 123709085524113)) (lf 8523800631)) (node (node (lf 87420906365067) (lf 1080943083728535568) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 113258154393678) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 7010528451209908797478) (lf 16711884953) (lf 16711884953)) (lf 3227913)) (node (node (lf 12282224791) (lf 86869874835486) (lf 12282224791) (lf 12282224791)) (node (lf 12819284126) (lf 134154579869812) (lf 12819284126) (lf 12819284126)) (lf 7315693637) (lf 3506491)) (node (node (lf 11342749829) (lf 100059450884142) (lf 11342749829) (lf 11342749829)) (node (lf 59928551710789) (lf 8707800026287440527368) (lf 59928551710789) (lf 59928551710789)) (lf 68727060930605) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971122617221136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 123153758814254) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806735) (lf 8707601870102859120652) (lf 61028331806735) (lf 61028331806735)) (lf 131957436268774)) (node (node (lf 92918464454789) (lf 131954482593904) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049810447) (lf 116556554731584) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117540287063797563540) (lf 936842191719497770) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056315)) (node (node (lf 88520417992841) (lf 918817891968090136) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737953558569) (lf 950356287525617672) (lf 35737953558569) (lf 35737953558569)) (lf 8389402717) (lf 3293461)) (node (node (lf 1269907) (lf 927833887450071080) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 1004407182454145074) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3490125))) (node (node (node (lf 4630585349) (lf 107212987940894) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 1080963974449463350) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523155985) (lf 936836692953399310) (lf 44535523155985) (lf 44535523155985)) (lf 132507057856721)) (node (node (lf 13624254603) (lf 79173159059472) (lf 13624254603) (lf 13624254603)) (node (lf 62125695639569) (lf 954873080487510088) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023635) (lf 936846589766008882) (lf 2023635) (lf 2023635)) (lf 8523751521)) (node (node (lf 1220629) (lf 1080947481909264408) (lf 1220629) (lf 1220629)) (node (lf 136901614182553) (lf 1004393985898496014) (lf 136901614182553) (lf 136901614182553)) (lf 1826975) (lf 3326245)) (node (node (lf 10551960982613777399822) (lf 100059853537324) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 738678308946083848) (lf 57729259970569) (lf 57729259970569)) (lf 108807751488355205487591464) (lf 3539287))) (node (node (node (lf 1105927) (lf 136352529055808) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 116556554731578) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858316945) (lf 1044923084413141012) (lf 114912858316945) (lf 114912858316945)) (lf 13724936103172250681444)) (node (node (lf 918813498284261508) (lf 79173159223312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466533) (lf 1080976069211586636) (lf 1466533) (lf 1466533)) (node (lf 8120901705) (lf 1062963872007028816) (lf 8120901705) (lf 8120901705)) (lf 3227907)) (node (node (lf 1237015) (lf 86865714036766) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 116009886548010) (lf 34638576148527) (lf 34638576148527)) (lf 1876131) (lf 3195187)) (node (node (lf 303139) (lf 112158508154924) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 7674611221371986198536) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449960491) (lf 3228009))) (node (node (node (lf 40133852209157) (lf 112163273293900) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403964941) (lf 927853678659469376) (lf 59926403964941) (lf 59926403964941)) (node (lf 8855446076609772716176) (lf 1098968479770247204) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16577781943)) (node (node (lf 7600770206283894702214) (lf 79173293932560) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855638) (lf 1080980467258097748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 8781532975879558823974) (lf 778267) (lf 778267)) (lf 3195149)) (node (node (lf 10330573011789929414664) (lf 918821193858514974) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592305) (lf 950356289404665892) (lf 4362592305) (lf 4362592305)) (lf 6778560549) (lf 3440961)) (node (node (lf 30239724216359) (lf 8321974318) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947140) (lf 720657313635139596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016824881924623630630988) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 107212584779800) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 100059853570102) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 8707655913298387664908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946225)) (node (node (lf 6198790635083801870468) (lf 13087260796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 91277957943850287122169870) (lf 123153624596544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 729111) (lf 1098971778305130538) (lf 729111) (lf 729111)) (lf 16846307562)) (node (node (lf 114910844559503) (lf 1116976278525181976) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953443865) (lf 1004417075240370184) (lf 35737953443865) (lf 35737953443865)) (lf 15101305045) (lf 3473689)) (node (node (lf 1269901) (lf 7527172394363048755240) (lf 1269901) (lf 1269901)) (node (lf 1630279) (lf 1044957721847988286) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3457359))) (node (node (node (lf 2483200005) (lf 13086752812) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 109955995140154) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434513) (lf 8781397854696597929998) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367919587536)) (node (node (lf 13624500363) (lf 79173159075856) (lf 13624500363) (lf 13624500363)) (node (lf 16107577512) (lf 1080973870054113352) (lf 16107577512) (lf 16107577512)) (node (lf 1826967) (lf 1098976176351641650) (lf 1826967) (lf 1826967)) (lf 8389599329)) (node (node (lf 10182981044251920580612) (lf 86865311268894) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957909034) (lf 1004407180038225934) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1013431976714764496) (lf 3309863)) (node (node (lf 8191075032088930599054) (lf 112155286831148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485861384) (lf 801728703729385480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905372803241) (lf 3375457))) (node (node (node (lf 4764803079) (lf 13087244352) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 131949717749818) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 7010528441314304147476) (lf 132506252353743) (lf 132506252353743)) (lf 16712114419)) (node (node (lf 25840603766799) (lf 918813497277120528) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515685) (lf 954876379022393422) (lf 1515685) (lf 1515685)) (node (lf 14564368585) (lf 1071986464424575084) (lf 14564368585) (lf 14564368585)) (lf 3293443)) (node (node (lf 3691175943) (lf 900806791725056030) (lf 3691175943) (lf 3691175943)) (node (lf 69823216705583) (lf 116010423418930) (lf 69823216705583) (lf 69823216705583)) (lf 1990851) (lf 3359031)) (node (node (lf 1351843) (lf 113258154016812) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443753096) (lf 8560081958509419560968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726059) (lf 3178861))) (node (node (node (lf 40134926082057) (lf 1080987068958376032) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 1117004865827602496) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 828753601639153702) (lf 1745107) (lf 1745107)) (lf 66528306077753)) (node (node (lf 1187857) (lf 7379454317788934766616) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1080987064327864416) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007643) (lf 8707655929791062081578) (lf 1007643) (lf 1007643)) (lf 3293455)) (node (node (lf 101715631349897) (lf 1080950780309930014) (lf 101715631349897) (lf 101715631349897)) (node (lf 581699) (lf 1062972118612672548) (lf 581699) (lf 581699)) (lf 15638241445) (lf 3195205)) (node (node (lf 88859811084653856798556166) (lf 131948912050222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114897932) (lf 765699906978791436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057823949) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 83571205759000) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 1080963973643763766) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 8707745985290935238668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129722695761)) (node (node (lf 7379454317793767399556) (lf 684626316653428752) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189365777) (lf 131949851967552) (lf 26941189365777) (lf 26941189365777)) (node (lf 581655) (lf 882802294725836848) (lf 581655) (lf 581655)) (lf 115457101795695841518534718)) (node (node (lf 97317584773257) (lf 918817895189413912) (lf 97317584773257) (lf 97317584773257)) (node (lf 12416639145) (lf 950356287794053132) (lf 12416639145) (lf 12416639145)) (lf 1810645) (lf 3440927)) (node (node (lf 1220749) (lf 1008898683830009896) (lf 1220749) (lf 1220749)) (node (lf 6912794631) (lf 6051162634893771505672) (lf 6912794631) (lf 6912794631)) (lf 1908841) (lf 3375445))) (node (node (node (lf 11074084997) (lf 13087244346) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 123151745286202) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750395921) (lf 738678309751390228) (lf 53331750395921) (lf 53331750395921)) (lf 1085497268139327664)) (node (node (lf 9887652990688889487364) (lf 79173293391888) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 63225610002451) (lf 109959619510344) (lf 63225610002451) (lf 63225610002451)) (node (lf 9076798002143725928598) (lf 1062950677867495480) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8389402689)) (node (node (lf 1243039678253408260) (lf 819741997224280094) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738356244527) (lf 122606285127700) (lf 35738356244527) (lf 35738356244527)) (lf 1013431976446263456) (lf 3244331)) (node (node (lf 8191210140077751713934) (lf 131948912050220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 1044923083607834632) (lf 128107132035269) (lf 128107132035269)) (lf 9150666052579048063144) (lf 3514795))) (node (node (node (lf 11208302727) (lf 1008916280780783688) (lf 11208302727) (lf 11208302727)) (node (lf 128654337392778) (lf 8456732730) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353741) (lf 801730904363253796) (lf 132506252353741) (lf 132506252353741)) (lf 2023543)) (node (node (lf 43432789794823) (lf 954842294296150032) (lf 43432789794823) (lf 43432789794823)) (node (lf 1351829) (lf 1080977168588996686) (lf 1351829) (lf 1351829)) (node (lf 16711950553) (lf 8707628904894762926116) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 12282175639) (lf 1008893184392560670) (lf 12282175639) (lf 12282175639)) (node (lf 69823216672799) (lf 122608701145156) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349) (lf 3277113)) (node (node (lf 1351717) (lf 131949851967532) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 7674674271766769500168) (lf 13893214411) (lf 13893214411)) (lf 16846250155) (lf 3342701))) (node (node (node (lf 79791760605869319544422404) (lf 123153624596547) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189349391) (lf 1008919572671742016) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972254741) (lf 1062940782262845478) (lf 48933972254741) (lf 48933972254741)) (lf 136905641238713)) (node (node (lf 26939175854089) (lf 927825091356885016) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841239) (lf 1117024657305698416) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810635) (lf 7010564485504485965872) (lf 1810635) (lf 1810635)) (lf 3440913)) (node (node (lf 7969822186296669536392) (lf 86869875327006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 1004407181917274154) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3342661)) (node (node (lf 819747502366670982) (lf 918844280247222318) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8707854109071898132676) (lf 855771899526365196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131957302001868) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 107212047908880) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1008922871206674478) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 1098966279404814348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110621361578709332567834702)) (node (node (lf 92919001325703) (lf 123158389571680) (lf 92919001325703) (lf 92919001325703)) (node (lf 25841409253391) (lf 1008922871206674496) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771141) (lf 828755800662409258) (lf 134704738771141) (lf 134704738771141)) (lf 9187586568371679461560)) (node (node (lf 10035389090457605734408) (lf 83567179153432) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9076653869361651826838) (lf 122606285029384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9224371956932425629850) (lf 3195157)) (node (node (lf 3959644179) (lf 92367432810536) (lf 3959644179) (lf 3959644179)) (node (lf 117111747322053) (lf 1044951123838697520) (lf 117111747322053) (lf 117111747322053)) (lf 7986815079) (lf 3457353))) (node (node (node (lf 872488965) (lf 1008913529518686238) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 927841587252805686) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535523156041) (lf 792721504877281294) (lf 44535523156041) (lf 44535523156041)) (lf 132507192107185)) (node (node (lf 9597722763) (lf 79169132527632) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 918844283602698312) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777863) (lf 1098975076840013872) (lf 1777863) (lf 1777863)) (lf 8523817073)) (node (node (lf 3422724115) (lf 1008889887736987672) (lf 3422724115) (lf 3422724115)) (node (lf 12416524441) (lf 1062972117002059788) (lf 12416524441) (lf 12416524441)) (lf 778271) (lf 3227941)) (node (node (lf 34636696838159) (lf 136347495284780) (lf 34636696838159) (lf 34636696838159)) (node (lf 40136939708425) (lf 7674485120582419595272) (lf 40136939708425) (lf 40136939708425)) (lf 108807751488355205487820840) (lf 3359063))) (node (node (node (lf 13221666949) (lf 123156241842240) (lf 13221666949) (lf 13221666949)) (node (lf 128105521225897) (lf 109959619084346) (lf 128105521225897) (lf 128105521225897)) (node (lf 101553901283135817486237712) (lf 828750302298963988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007157)) (node (node (lf 112709673787531) (lf 1008885487811166224) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 1008918475039309900) (lf 12282388627) (lf 12282388627)) (node (lf 5973385241) (lf 1062957274937262148) (lf 5973385241) (lf 5973385241)) (lf 3187075)) (node (node (lf 14295441557) (lf 819741997492781086) (lf 14295441557) (lf 14295441557)) (node (lf 35738356146207) (lf 122606553661476) (lf 35738356146207) (lf 35738356146207)) (lf 1892581) (lf 3457327)) (node (node (lf 15100813465) (lf 109959484866604) (lf 15100813465) (lf 15100813465)) (node (lf 128107132035209) (lf 7674593206973476683784) (lf 128107132035209) (lf 128107132035209)) (lf 1925227) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 1008918479804039244) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926672416811) (lf 1117002666804314176) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178546321) (lf 1044925284241702948) (lf 132505178546321) (lf 132505178546321)) (lf 7986798647)) (node (node (lf 87420906365063) (lf 1080943083862753296) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638441930803) (lf 1008922873085821012) (lf 34638441930803) (lf 34638441930803)) (node (lf 761931) (lf 7010555472807673069606) (lf 761931) (lf 761931)) (lf 3260681)) (node (node (lf 12282159239) (lf 900806795214782494) (lf 12282159239) (lf 12282159239)) (node (lf 1564830) (lf 134155385176180) (lf 1564830) (lf 1564830)) (lf 7315693605) (lf 3350935)) (node (node (lf 15369314469) (lf 100059853537326) (lf 15369314469) (lf 15369314469)) (node (lf 59928820162629) (lf 8781587002582412951560) (lf 59928820162629) (lf 59928820162629)) (lf 62129722466349) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 1116999919636250640) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 136347764326446) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465414) (lf 6494019602851450667020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974385)) (node (node (lf 92919001391241) (lf 136352529088632) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049777679) (lf 116556688949312) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 1044928582776586282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523849851)) (node (node (lf 97316511015049) (lf 927825091357048856) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737953558553) (lf 1004399483054063624) (lf 35737953558553) (lf 35737953558553)) (lf 6241820749) (lf 3326229)) (node (node (lf 1269899) (lf 1008898681950699560) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 1004407182856798264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3539277))) (node (node (node (lf 1409392645) (lf 4295327779) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222823) (lf 1080963974583681078) (lf 101716705222823) (lf 101716705222823)) (node (lf 62127843434569) (lf 1062937482520002574) (lf 62127843434569) (lf 62127843434569)) (lf 132507057856689)) (node (node (lf 10403045515) (lf 79173293277200) (lf 10403045515) (lf 10403045515)) (node (lf 62126769446929) (lf 1008916276016054344) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728663) (lf 1044932980823097394) (lf 1728663) (lf 1728663)) (lf 8523751489)) (node (node (lf 46730922074131) (lf 1116976278794076184) (lf 46730922074131) (lf 46730922074131)) (node (lf 1116994424628641944) (lf 1004396184921784334) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1843297) (lf 3162407)) (node (node (lf 10551960982613777367054) (lf 4295442476) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874249) (lf 747685508200841224) (lf 57729796874249) (lf 57729796874249)) (lf 108807751488355205353373736) (lf 3359067))) (node (node (node (lf 1006706695) (lf 8322023459) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 116556688949306) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573321) (lf 1062937482922655764) (lf 123709085573321) (lf 123709085573321)) (lf 13724918087124272316500)) (node (node (lf 1171471) (lf 79173293441040) (lf 1171471) (lf 1171471)) (node (lf 1466517) (lf 1117004866096398412) (lf 1466517) (lf 1466517)) (node (lf 5973286937) (lf 1098992669026058320) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 2080579607) (lf 1080950779504181278) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148511) (lf 122606956314666) (lf 34638576148511) (lf 34638576148511)) (lf 1925351) (lf 3227955)) (node (node (lf 319523) (lf 112158642372652) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 8707628889501600137224) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235) (lf 3260777))) (node (node (node (lf 22541666230281) (lf 113262784905294) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055082509) (lf 954875276826345536) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 765703206855852070) (lf 696403) (lf 696403)) (lf 2039929)) (node (node (lf 927820697673220230) (lf 711652308303462424) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104730989123407757334) (lf 1117009264277127252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 6789194546121779052586) (lf 680011) (lf 680011)) (lf 3244301)) (node (node (lf 10330573028832560988180) (lf 954849990743326750) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543153) (lf 1004399484933111844) (lf 4362543153) (lf 4362543153)) (lf 15906709733) (lf 3506497)) (node (node (lf 56628540137479) (lf 8456192046) (lf 56628540137479) (lf 56628540137479)) (node (lf 100344237589254090412032012) (lf 6272559594774731063308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824881924623630630956) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 1080947480969371672) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 100064014319670) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 7010564465713276665868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584211049)) (node (node (lf 7379382255801213173892) (lf 684626312492679184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450033) (lf 123153758814272) (lf 1450033) (lf 1450033)) (node (lf 680007) (lf 801737501433020464) (lf 680007) (lf 680007)) (lf 8389566573)) (node (node (lf 97316510998665) (lf 83571205734424) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524816023577) (lf 1004380791624548364) (lf 66524816023577) (lf 66524816023577)) (lf 15101305037) (lf 3522841)) (node (node (lf 1319061) (lf 918826691282436136) (lf 1319061) (lf 1319061)) (node (lf 5302198343) (lf 1062972120357503038) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3490127))) (node (node (node (lf 4630683653) (lf 123158389325870) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 112155286831162) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395977) (lf 6494019603950962294798) (lf 53331750395977) (lf 53331750395977)) (lf 1085498367919587504)) (node (node (lf 7453250302387237781643) (lf 79169132642320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107577488) (lf 1080973870188331080) (lf 16107577488) (lf 16107577488)) (node (lf 2023623) (lf 882806692772347960) (lf 2023623) (lf 2023623)) (lf 8389599297)) (node (node (lf 1243039678253408274) (lf 86865713922078) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 11585104751532957843482) (lf 1044957718626762766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8302034753247350751392) (lf 3326247)) (node (node (lf 8191210140627843104918) (lf 113254932676652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 828750301493657608) (lf 128106595147973) (lf 128106595147973)) (lf 132506789159081) (lf 3408225))) (node (node (node (lf 2617368583) (lf 10939777088) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 131949851967546) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595473) (lf 747687708834709540) (lf 132505178595473) (lf 132505178595473)) (lf 16712114405)) (node (node (lf 43432789811215) (lf 927820696397660176) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515669) (lf 954876379156611150) (lf 1515669) (lf 1515669)) (node (lf 16711885013) (lf 1099008062188847212) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 10268893331) (lf 918821190502973470) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705567) (lf 122607493185586) (lf 69823216705567) (lf 69823216705567)) (lf 8929278100447367282850) (lf 3408183)) (node (node (lf 1368227) (lf 123153624596524) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8707655911099364409352) (lf 1663051) (lf 1663051)) (lf 16846282987) (lf 3195245))) (node (node (node (lf 79790579942186610048679940) (lf 1117015865977405536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292748) (lf 112158508154944) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 882796797167697958) (lf 1728707) (lf 1728707)) (lf 8121032761)) (node (node (lf 9346855575561) (lf 756688308603781144) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 1117015861212676192) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 7010564482205951082538) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326223)) (node (node (lf 6789122479188201341064) (lf 1080950780444147742) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 1004399485067329574) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3227973)) (node (node (lf 88859811120682653817520134) (lf 136347495432238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 792721504743063564) (lf 112713566560397) (lf 112713566560397)) (lf 131957302051044) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 107212585271320) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 100063880151094) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 720657313769357326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722695729)) (node (node (lf 1138699) (lf 711647910256951312) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 136347764326464) (lf 35737416622097) (lf 35737416622097)) (node (lf 974871) (lf 936845490254381104) (lf 974871) (lf 974871)) (lf 8523849849)) (node (node (lf 114910844559497) (lf 918817895323631640) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639129) (lf 1004399483322499084) (lf 12416639129) (lf 12416639129)) (lf 1810637) (lf 3473695)) (node (node (lf 1810581) (lf 1008898683964227624) (lf 1810581) (lf 1810581)) (node (lf 98531217785703672605851654) (lf 6272523563778688778248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755017) (lf 3391829))) (node (node (node (lf 13221568645) (lf 13087260730) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 131948912050234) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843418129) (lf 747685509006147604) (lf 62127843418129) (lf 62127843418129)) (lf 1990771)) (node (node (lf 9887797105876965343236) (lf 900799095143661584) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289668611578869858322) (lf 927853681746493516) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777753) (lf 1098979474886524984) (lf 1777753) (lf 1777753)) (lf 8121098305)) (node (node (lf 10268876947) (lf 86865311285278) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244511) (lf 1004407180440879124) (lf 35738356244511) (lf 35738356244511)) (lf 843877) (lf 3309867)) (node (node (lf 10805829785) (lf 136347495432236) (lf 10805829785) (lf 10805829785)) (node (lf 114912455598217) (lf 1062937482117349384) (lf 114912455598217) (lf 114912455598217)) (lf 8855486620552901755048) (lf 3539297))) (node (node (node (lf 11208351879) (lf 1080973874818842696) (lf 11208351879) (lf 11208351879)) (node (lf 128654337392778) (lf 918844280247222336) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556881) (lf 828752502127525924) (lf 123709085556881) (lf 123709085556881)) (lf 8121147507)) (node (node (lf 43433863667727) (lf 1008885489690476560) (lf 43433863667727) (lf 43433863667727)) (node (lf 2007205) (lf 1080977168723214414) (lf 2007205) (lf 2007205)) (node (lf 15101272217) (lf 8707655926492527198244) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 10671546515) (lf 1080950779504230430) (lf 10671546515) (lf 10671546515)) (node (lf 69823216607263) (lf 127558315409512) (lf 69823216607263) (lf 69823216607263)) (lf 7047258181) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 136347764326444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 7674701293364533772296) (lf 13758980235) (lf 13758980235)) (lf 15772246187) (lf 3162479))) (node (node (node (lf 79791760605869320014209030) (lf 123158389555296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61026184060971) (lf 1080977167783411776) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 1071947981517602854) (lf 64327135043605) (lf 64327135043605)) (lf 136904835801273)) (node (node (lf 44531361898505) (lf 1080947480969183256) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 1117024657439916144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 7010591507102250238000) (lf 1827019) (lf 1827019)) (lf 3457297)) (node (node (lf 7969822190145161576584) (lf 92363272060968) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 950360688256548912) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 3293511)) (node (node (lf 1035927981128999074) (lf 1008916274136809518) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8117504253868195217548) (lf 882793497290637324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p18570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa0c36387390f82095400585448507028c003822917ba08b45f186750aba081c3e487e90b5609fe32783a50e1909f63f987cc83e3001c07c8bcd05ce2f4c0ea81f084f3173c2fb4205800e0b9c5e980a3045a18845f141f184fe09f45f38ba70b2a017c102400785aa03e41738279178e2f340e880a3040e2f7400382cd17b60ba40f987310d961d3407c8bcd03a20b745d581270582190469c40078a86028c17380f904f22f1c5e681d1040e101c16682dd17b62eac0f88127000e0a0a203cbc717ba0ba469a41f181f20b9c13c8bc7179a074405f80a3040e15042a1858904aa2f8c39d873d04821b2c3678bdd0e621d3c174840703e10a0e1608d3103e1048e362800c81f3028c10381d505aa2f7416e82df059a2eac5f48bdb024e19040e980f9178e0a0c17482c10e9a1b2c39886c881f30b9c5e980bf01460754116825904b602ac05885d50bb62e840918ba70c2a18e407c88aa8d9307cc0f8858b00ae349a1fdc6c9001902fe1738bd303aa26041738bd303aa2c4c58a82dd175602fc017803717422f841fd8be504ce34f21fdc3fb134902fe1738bd303aa2c4c58a80bf17ca09cc1338ba11a7b2f3412fc0ab0342065405a825f0bba141a4d2cb13162a269269dc7eb0ff21f2a4d2c1a1032a260e17d85fa8e1302a405681a10a0e17442fd40bf817e2e840cc8bba8ddb0dcc2b4847f070902fe16e8bab1a720b9c5e98265179a07542ea80a3040e0b3416a8bdb17ba049c2fd83e304be027c05885f7174e183c07c80bf0e121bb438686cb074a16dc3e58be30cea16b2384c13b017e1c243f986ee84c31b1c3a582c081470b9c5e981d50146260c0f4801100822e84132827304c22f324c1c0a305ce2f4c0ea89818a9215ec5f2827304ce2e845e680ab04bd1c5e3fb874a8dbf1b7c38b47ed8ca204ec399c6d70fdd17363a787f30e790e4e1bb839289231de4200c7e30fd9028e16f8be905ce2f4c0ea8b1305ba0b545d58bdd014601040f48d290aea2f845f1847f044219d44c084911305028e16a8bdd059a2f6c16e8bab05be2fa45d0802f1a522f841b9856908fe1b4c1c283e301460fac5f2857b0baa17ea051cba11a522f8416f8be905ba2eac017847f059a2f6c09381d5179a1ccc200857b03d2003c69d80a305ba2eac1668bdb024e0b7c5f4864103a60b545ee81d50e721d2c12a82c10b9a0ba45f38bc70b2a0802369c1270c82074c3b987790d8e1b4c3a5870b0fda34f4160440197c22e845f2840107d6269269ec64f062604e23eec05f04010a0e1738bd303aa0a0c1408d2684bb07f40ff801704b91cce5e682e717a609e413e873300be2e9a399cbcd05ce2f4c0ea827904fe08042ca8be68e5f1b6c3ee45d38fee1cba1eac6cf0e650bee2e885d30a0d09ee5e68bd304f209ec17d8bde84c309845f242e785ba2eac16a8bdd03aa0f541138d2917c235241738bdf1a7a07a4007820103fa164c17282fb17c62f6c2af812705be2fa423f86750c8234fc16042e787aa35246a282e69a7b0b745d5857f17d20f541138d290aea0f3c38682d517ba2f8c33a85590a8e351c5e68d4917c200dc1b981d503fe0804026805f174e02946a08d4317be0bec5ed81270c8200343278d3d0d89350617282dd175615fc5f483d5044e34a42ba83cf0e1a0b545ee8be30cea15646a482e717be0bec6a04d47844e07546a34d49844e07540e88bcd1a8f351c0f4854904b5351e0078011040209762a7825c9a8b089c0ea8d43179a096c12c8549002207a26a1c3311a6935065ed8641057e34fe327874b1a7b1fdc3f442e785aa2f7469e82e71a6934f616e83d5044e34a45f082df059a2eac5f4847f006e2f6c09382bf0e9634ee363870502750f561ea8d3985be2fa215fc127057d1d6e3a587f70eb534de1bb80490b020e3a386c47b08fe2f841bb80490b020e421eac3d5178d124626b84908daf1b5c38643d587aa34d61668bda9a671fdc39c43d5839e0b745d582d517ba049c32082e905821d2c36387e907aa34a45f0856908fe19cc32743d585aa2f7417481cf0c820b745d5812705821d3436587310e961b1c3e48207047a2f8c2ae86750b120f542d380571776183c5d38113056d34c63988d2f8ff21d3227ec1d304260ba41ea840780120b02200c40709fa1002696c3df08051bc63d986f089ab1354695c51d091d1dde3f987769a530754024858103d11f663ec87278fe61c9a2efc567006a078a05ac5df016a097a3e2c6cf0f8a1512693cba717ce02c440145fd8a2a134c29b45f98bf215242fe4d2583a2015c14381f49a471be4079c7fd0e3103c6078801701e53486359869f0d6e2a7268fc0530b1207d268ec4a50946063c68dc0b50a0d346605882618baa098268bc7e70f0d09e65e38bd304f22f32232c52909b6119429b45c581ce342a2e1c5c50a8e170a68ac4dd0a71344e294844907ba1072685c18b03690f062958d0a876f0f041db84bc96472c8c59284bc9a23064401243d58b1207da1e7c3d5094e0f3a687c377091215f41c945d98bb2175c2834d0d831a063c01245af8ff61e7a2d6c5af0a7e16b23cbc3d907dd1b7636e87969a170e842104d098a52116428b85349007176c13041818e421ef44014177830212ac0bb4d078b0a173430445bb8ae216ea0dbc18b036d18565f38be50c2a2f4a682c0a9015a141a0efc1cd03bd) (ReplayFast.packedGroup 6 0x3636c800c8da31b4400646cd8d9a00323c8c58903ef073c0fb478782a606ae29381aa8e33132c298c5210a611c562728d4a8d970c9436546ed806e1bb2389c1d70fb916660ec85988b8b14b42e246158a5a342a2d1c1d91a3111e60ec880287170ddc1c5439186ee0e42095c479025507a60ea81e88407075c101425983b2096229dc5290a7514e629485388a6b14a429a420183ae08020ffc1d703fd07f60eb81fc892711d4249448d88ea12321c6c37707190e3e1bb838e883b14ac20e453d8a5214f212dc1d904b5107e295841e883714ac20d44238a56108a003c00717890b260ed82c8837714b40dd41b78a5a06da0dac52d036906e629681b888b3136c22c42e783ae0b9a05ac1d90169168626d8d088633009409f815702f108860a188f91ac614a428c8221137e16845e689b30b7e229c18c85390a7612ac2128d4308aa117469a8781136e26d449b87fd0a460e5c1ec8d0b0f22033c20843198b7e229c28c8bcd136601d426883190a52070c6b289370e221c540a78d350ffa1f9c29a87190f0e129c2698d15137226dc30a89b50876168a30ac5271a26033c0d78d3f138516fe28c852903922e9a2d0c221091726fc4de82ad8d4e270a110c5190a5223e40a184dd0fe214e429a88a70386109403789370a4e0ab45e6879708aa26cc4da89b7099e0e5c1ec80d708221e443fe87810df21c441d9810504423592156c8f90a3214a426e8539038624dc0a781430fe2229c0378535137a0ae415686151366026c2d08bd509160c2c18889ad0cd61a142b885bf0a9e16342fb8bd90c222f5a245c1430a3214a426e87f1114e26f415688f900de0ae429a8539038624dc0a7861501362c344d985a117aa133c2128d651a561c4c38a867d0fea1f9c37e8787020a0ed406b837d136e122c2248d3c8c2b149c2128d09089e26d44db83d901ae041437c87fd0e321e440d78615082535960e18d6502e135ae01f83fe9ad316741304d6789c216cc34341bd8a5a06f26b2c14f126d0276296809c891f135c28e84750296123a65ec5f90bc632f26b1c9bb1aa627026b0c45708c226dc4da839706fe0ec26afc51f0196068a4c2c1a909e61042229c3a108a60f4a247c659091d1b16265852102e226143624d5d87ba100a6adc9bd0d5a270a6acc0390129355e68789be9aab03140124d538d46270a3dec7610e351dee296877a8a6f1a844e144598a52145c22c85368f1b1ef43c649a78c8e09823cbc529134d1c361cb879707621c343c540e781ca039c0124d518d6a26ea6a7c527029e06aa3c2c7f50f0935361b88d2702e11d3e3f9874e8c6b16cc31a4d4b8cd60c943444d4981be268a2d1c5a300e60dfc1da4d479a621e02241c46f0905351669886f89a6b10942938bcd08aa11746a189b3136e26d43c080d7072e0f643fe8d349a872f3422a89b31a2a26da6a0c66b064a1a1269fc35f134534f64da837f13711b5600687b30da91dc608387018ee21c0269cc9810df934d63c884109a631ff43c84d2b8286026c5e8806f00e623ea5f4c35b17d1349e4c0876c9a2b168c2668073072e10c41d94d0f8d52270a5f4c1ed05dd0f0622883c08e8f1f9c3a343018282052401242ff85fe12ec18043a3874602625f3c15d063e05140bd4bdb8a522f6a5f2cd0d03452f8e04580830049135623a84d497c3138c0bd47578eae1d863fd876097bb11bc1bf84808eab1ff43aa4bdb89be14e23c1c78302ed1e9e3fe87a709412f4e23a8d2a979b14a423184db0a692f1e40087958fce1e525d5c07102e12e9e234853a962b164c2df4b1380e22eca210c4570841269e28b845d0a6926961bf8cc2930f13242208530850711d414147238ee21c8a3acc7f50eb126163dc89818fea1c4a3cfc521030a14c43da87fd029e0d4c3cf47a18f421c624bfc475091d1136065851f089a0f741ff47f1839214e239dc14f0e7502760e081b68137026c007809c8fd3167418586888287050c4c347cd8caa195c2ab47bb89ca05ea3d0c7fd0f691e7e38c81aa8f07020c0458d0c8d97139436545c582c617123bdc19101ca06d20a1c14313091dbe3dd87bd0edd1d3627085b30d11050e352897e827f050c09f80248e7314a439c474b8a52146468a473b8a4e0cfc0c281aa8e73146429c47218f3e1c363fd87828db71fd43d046cf82b205ea365c15d02f51b263de87208d8f1c643fe87688bfb14a42fe46c5899614c22ccc0ab1005165e2cc859709791a2e2ae86710b4d02fe0eb8599017d1a0e2b785bc876f15cc1db85c08c2b1a6c4e145418baa096a29fc2d10d09101e317856f0b2608cc2de43f785ca19d418d42fd82b20bf41b042e78b2608cc3ee42838a2a123a13fc37307d60e1213dc1a11a0909563d9877a840b174c39241e3839a078a0f8c3f70a0d03e61b9847f070502fe03182028147011c6874007800e150407c82e7017e07c4172827b04aa2f6a005c6db0fe1001e00585430a7e028c003822d17c608a45ee80f9179a074410382cd05ba0b7c5ed8bab17d2049c33a80bf03e20b9410282c10e961b1c3e487e904fe16b205fc0a3000e08a45ee822d17c60b7c5f48675017e269c130c68309521a2a005c2cd17b6002c0f882e504ab03e45e681d105ba0b7c5d58be9024e1904130828280170b345ed80a3000e08b45f180f9179a074405f82dd05be2eac5f486410aba)) (q (ReplayFast.packedGroup 6 0x23e403889b300db0e9c0364453865209821d3c463074d04864e089bd02421212156c39701ae0ab421c412182da1d2c09042ad8f0a0eca0b6c9c111f21c644d984cf00d6229c0388537055a109422989b90a3a1b6c4dd853308aa070c4db8937072e035c0a784390f0a26041d8816d06fa04b424646db88a626e4336c48f0fed142e24e817088a7144422989bf0c96354447c87191366133c29b82ad084a01ac453845d08aa070c4da89b7126e0dfc1cb80d7029e120436d843888a701b429b82210b6a11bc47c87191366133c156842500d6229c29984550386142c4db89370cba148c1cb80d7029e114a2cdc1fb0cda166a38cc9c10a6e0ab4231806c8a6f270429b89bc8d8b1e5438f453d86521a221e8c7eb07a1142e3fe868889af341406643e187c2182c20d42ad9ac6146415689bf13821a7c4e1448b8a322f3201dc03b012d121635989be82c30ed439084808257058409544538db210e638e87930fa510ae28c82ac858f00e40668017012d060e1cb8410812700fc1c6406b80d616fc6b1406b9ac601ac16389b5137a10e44d9842b136e088426d809308a616e40c142c79ac601ac21285170a7607246b142ad89ba14d2088c51f01962f92036cd53137501ae035806d022211a42454183855a26fa088c06d01bb137406dc5190f85028e0af802480db26ec68789bb137e028c47c806b01ba1ee44c084cb01b601b40328111058e05b2036c06d0306200a06ec7190a1603720c1c8f9099601ac11085090ffa14c43db85af090a120c323837d09ae26cc1bf80dd81ba26d2036c06b01b60884418883500da02140468093023234344d981a31abe14744da89b9071a0dfc624406d80da1ff406d88f90996088428485310f6e16bc24284830c8e0df426b89b306fe26d40c18d5e89af13842dc87f107a1028e4dd89bf00da23e44df80a302d6132c03585090a621ee43c28d5b08ce35844d940a380da01ac06d88f90a121ff40518bb70d8a0444163c14d029e185449b40a391f214243fe847b025a028c0c1c18b135e1e7c49b40a380ca01ac06d82211abe028c2da8467056232ec4d98183075a32da051c9b5137a32f44e0406b81b601ac2fe89b9130a312c41989bf058e145c4e089b50c96333c0518cc306fe26cc1d3c4db0a790b1e06d853b00d70b1c06d8c4b00d6200a163c06b137223e41d380db044220c441a812d02d62eec042808d0126135c18989ad0a3a34343eb81a309560314012812b858e04aa26bc22101b623e41d3816b025a2eec049808d010a01ac4dc8831106a26fc26b87d78a3a3434246897f1abe0fee2be838e80d726ec47c84cb130a01ac1d385090a621edc2d787f280d726ec4df806b130a142447c84cb074e0c2c06d8221177614c404987b70f7226cc2d78785130212140b68647093a1f92035c9bf1376142447c84cb00d614c2090c7d7137901ae1108065130a1edc2d7848307f626d43da8d3101e6036c090806b126d261623d83a701b6088447c8831106a04b40b58bbb010a02340498d0d1366357c4c2498787ba106a4c2c9b5071a2692419c4dd0a790e9e06d83a7105f146429d4803829626e2226c4f308210e9e4dd88031aad0e5639083b082431ed43db8d310b5e120c1be83fb074e26d44d9851f019611341ff8395024226dc1eb80cf0821200e06d8221065232e23fec32904411fee2b9838e8ff3145426985348fef1ad44df47f582461c123f9c67309091e7e3cf89a2881f0f6420740db81b626fc0e48d0f13751fc625b86868fd712dc3444395872a0e5c4db80e90fcf0f7420e47e59ad20eca1fdc37d06fe26cc1d3c5b9079d060e1108329030609342dc81e78ae60e2a0c1c1e703ca0e4a06ec4611ab5036e24788f9039226ec0e08937137214244d1879f135d030e37880c280db123c4dc406b91f2036c4d9806d00d6053c07a83e301960374241837d074e11344db8d490fa5037647c814f044220cc417816b025e0ca460c80c30dde1b340c180a10351036e03288f9029e03d41108207106620bc1d284e10b72114c1e983cf136e0e541be87d30906036c06e8029025e01ec1fd86e28fc70e841e547df8a2a14e23eec03b007e12323ebc9c10d7226ea3e9c52313091f1e3328be88f3f132c3cf44218a561082290c521130d1f0e29487f08a83075c2a0425d83b209723e0c1d90a8109fe2b2827e857f074c15f45df842a347a0e6c1cd0bbd06b629381ac858b074c16242c183a60b02161c1d3058507d60e781f483f3073c0fc41f3839e07ca12bc1d104ad0e061b9838087070dcc1c1438586e60e12208c523082112162378484890311bc24041b18a4e06c20d4c527035106be29381ae8d3b149434e44178a46105a20ac5230829103e291840e8827148c20941e1839a0782366c7f30d991b963f986e48f531fe43d443fb8ff20fea3d9c7f90fd51dd63fc87748e0f1fe438347b18ff21f5a37fc7e70dfd1b663fa86d88eff1fec3bf478b8ff61e2a3a1c7fb0e8513de3fe84f682531ff4094475f8ffa1d7a3b3c7670fc91ebe3b387d28efb1d9c3be439f8f660e7a37ac7b30de91ba63d986e88ebb1f8c3ae470b8fc61c2a2a2c7f70a89048e3fb81228f5b1fdc3ef45458f8215123d5c7c70a891ea63e1854489ef1ebc27b477f8f6213da250c7ab09411c0e3d684a08db31ea4250439f8efe0e7a094c7030251) (ReplayFast.packedGroup 6 0x2ce459785410611044e296811312760cfc4d8411386960d0449a410d823a0b540a1831d063e251425884b30a5212d429684a516b22c8c5b9810d03962c4408982170baa2e120a1c2d5023a12c425984b5094a083c086835b16462dcc5888369042e050c13a8269172e168c5be4217843e085c1068b95170a0b9c5bc436986522da2107c11d06b62d6208ec2d509f214ac296820f023a2d1c59580f1822603c208ec4f9041e14b43408b171652047458289b91386050c1068b2d05ea0da24e1c52d138526e613a826916721f04597468189f2083c295852d01e2044c280420f8d0226e41078b53166204345878b1b040e2e241068b7716330bd4583c59303fd083e296820f160e2c6258fc64105852c1e10c821704122cdc5828b251659083e19c8b1b042e083c5e28b5f160d083e296820e963714b458cc9c3028526e62968b4716562dbc107c20f06d10436294852d02ea04340e5420f8a5214b417a831d063e050c0e5810d041d1a0634089b916de09cc1328b750f822daa4dcc27504de09a45c587c116f51a0658f8b1904e2098c59387c116351756137814289f313e428085d50a5a2da419083688bab12c42598529096a14b425282d505b22da419583210d02072c1ad80f516462e645b980a10ad600c405e84b3094a09bc1348275170a2df45cb85d51372347a59fc9d70d62278a08ec5290a5a05d408e81ca964b0bd437844f98a022fa427c4b21830a353a454c575048600f40f446f1846e2f5a27cc4f9164a0dac59044f989f213fe27f8b8506de2e3a27fc36d06d62e0227cc529096a14b42528b3f03961bc40be84ff096613e42528b7116d21a243428659183209244de82df17262f941ff8b9116e603ec5cb83e704ea22a25b8c4b3096a12945c64b3f896612d425280f5023a2dc40188b3f171b0d6c5b4853f8a7e0c0a59fcb71096612945c78b110436013c65e8b11171e0b441708b8d167e049c0b5807702661c1c3714b7196e212cc25282df19792dc65b9836b16e1347e31785f68a03140427c81a305ae0b8425984a5197b1a145b44c19849218cc15c4be58c5e0ae2579cb010d622bca5afc207168e082410c8b4b17ae2d7a549c6a315252f165e282f516b12f165a58209168d02f605e81e297132dbc587821f17112da62948bc516d21af43528af892b7256c1bf895486b714b465e835b18322f944b24d1986ae2852184c4b3096a0c24165830697af164c02e820286b70d6c4a28a2096d314a45b48bc516061ac457b4b698a522a8c54a86a9153d2c2e2ca81fe9613017c0fe494597ae2512107cb0b0412083c5844b0b9616085c5b449ef919e1a8c46349458a5a25144f7834b127d2516296833f0682251268ac6bd0d4a2832688c9f30d4627ea687c05d03f9342e02e8d098b260802147c04f00f50816102828e99ef15ac320864c997b14b465e894786960d141a08946997b14b465e8a17067e252a65ec52d06760d0c4a940bd817a1caa378c5290a5a05140e540bd8de202f260cc35d06a225325f4c52d06cd264e4c889930d46263a5f2c34f14892f6636186af0d762bea5ebc52d06920d1c19e895297ab014c0fb4bc58a521aac5d3c6c10d6e2bea4e1c31d06d10a3e02b828f1385279635189f89387162c0fa435b8a5a0d6a3f8c4c10fe126561f38994938316a43ecc7af0e6d1c4e2ca871283bf159c0ef87d90be1077e01881de937f0efc69b49bd878615cc01f83909377071c1d349b98ade15dc34049b7828e12323d0c4c10f4126d622485349367093c67245db8bb6096a4d7c26b189d13be273853083771f442d4415f8e3e1e5438e852701ae0e5c36c84ef0821039e0af80e702c7057c0dd81b902c63442042c08d010a009249ec0a701dd06de0648d5482bf057c0db40a382c6028a453c517114d20be28b882e914f117c29d43c5914e06c21afc34d049e33da1adc35b078a0d7c1aa8946878b24f41ab89e486b70d6c1a8835d127d0d6e1ac834d06b6254a1dcc3c5077212f22c8c5910b1e12f24d6c6710b5926960a8816e89070dfc24149a388aa14ea417c45d0a750e861d0845107a5195e13084b70cae0f4c41783ca8f431e843f8498589c216cc1e549378022025a47cc77d0019229e3628414906b1d5438848338896107a418c05d1ab120be01f839290071ebc00647fd80e604123fbc48106fa0ffa3f9c64717b91fc628485308fcb0d4c0d647ab8aee173c2ab47398f5609541c0453781ae14dc20945b98b721a2226fc0d7035108860c2822080d7358c03584df0e7201ac0e38d628307035c0c144f78d2213da3efc0f303590e2e2be838a8faf056c04c47d3838a02440bb47c380860e323dbc4bb02f51e7e2be83908f0f035c0d6440f872e103a196c4e50b6a0cb4344474b872215e420147218f92169a047c08f02ed1c6625384b902f91b6e2c083928a670514299466d869e06143c3431982b60c6229bc4f3035114ce1958176890b134c3ef439580ba092a110c3571a9d05b6021838e80d72704035842502da354c41789ba80d705b447c806b097e131c26589b90fbe26ea035c9c102da01ac4dc851d0cda26ec26985388243260421c406d814e0332035c9c1024201ac288816d044201b44d98d630a3214ec22e8455136a26dc1bf8397072a1202036c16d00d9088611086470c9626fc229c5b508a501ae0b6806b114e))) (q (q (ReplayFast.packedGroup 6 0x6ac597835d0f8e139419c866d0e3616bc24a857d0fbe16cc3fe845107420df40ba89a70981125622087f1091e1ff21aec7b501e606ac3f289e513f50ce651086a3143d06ae52286a3148501ce039843303561ac435e843315c906ae54286a3150501ce297833900e61fc40d586b115ae1f7c57284ef155506ae53d87df150613bc53040738a5e0ce41ae84e30f6a1ee407987850992061433681ab092a127429886b1144e1b0c38a8adf0b3a16d42d9899900e62aaa298c0f30cda2a1450c86ad0e2a29fc2ce85b50b6626340398a6089930ce451c86b114950d761ae8357067e2a121aeca390696292a19cc0d70a5e138c19c87f106ba14fc29884c90afa1f7c3fec7fd0d621af457847fd951a1a8c547457d96e61a8c35e8a6a8a7f0d5c19f848f151d0d7619c87f101ae14bc271835d0afa14c426487150a7e16cc3ef86b90d62293a2bec48f149e0d2c51d435d8fe2035c1ae8531099214fc3ef8a4f14761a94526453f948e1a8c5b94531835e06b424a853086731ed4079844d06721f942d1833f13f50ce63da844d0672138c29784e506ba057433583250a7d050669880f302810aae15587fc86bb24d41ae8a4489c714bc5978b710afa10cc271457d965e2a043588ae289c72cbc59b84e30f6a1fc42648aef0d6215f25b8ca5b0d6229023e3c7c70d7a2dc2271c0d7030a168c27181ac966f03cc2d1844d09c70cfc550425f926a097a260c4c1166d11ce261847281030424040408989c602220afc43102bd058626181608e1b109c38644ef8a1a1482264c4c909dd2dd624d869c89df110406b84ee8a5f069429780f503951fae25387ea95df2bbc3ef8aba8afb2a2c3ef8a668353035c0d4841289df0e5c277403f937a00fc1c8857d0d0d2dce53486b115792dc654f86b116052dbe2da86888d732dbc55186b915392dbe35686a315352dae35189168f8f2a843518a9e86230c443e34b6980de0c440b8444d9a6203cc06b81af035a12742264b5f829e06ba18ec31d049928561a98a1496b30f7420f4b398e161de259bc50909012cd61ee844b08050f2e2db83ca90670f7441945378eea1f2a0a0c0d70a6d04ae0a0812a8a6f14dc24e84148fcb06143f2407380e60eca599c07102092cc60388ab689df1c7c07987950f6a13bc208453189d614c23f2c0d50fc92cbe35486c10d6a2a8a0c0c181036129f606785ff084229f2595c02b0ace078219ac047066925fe2c08390891b12341fd897e811f05140474935869624d23c1c33f0696291a2a6c397084e0ec20d4c7990e4606a2217c42f072e037c59543098196147c6af81770f061414045854d06111e0e3c18d5e965b147c2828d6b1a192cae1a9860307892c8e3de8336920b053c0a98904962f00ac0f0474b8e960ffa3fbcb230359168e0c285a2881f109c20747df870e15021ebc3d70fed1e3e3ef876889a70e5c21f435d86ba3462262c37f098a143c240443f81ae0f6426943f3887e02ec3c783f28d8b136c58b44d3835e1b14269449981ae0f642898527030a0cfc34881ad16361c6c24c877e89a710b4208418388760f640c1428389a60a0a594c43b020d1e3e08187010f1d2c9e37c8104964b1be408143f3887e02ec2f383f29647348c0814b1b8a4e0f6406b842d0fc606a424b877f0e352c5e22785348c7316dc31c4b118d1e1a445224b0f9a36096239ac3d900fd1b5636a8734960b09541c145df8bbe28f41a58a528bbf0cfc1ab8a968aa715542a9837b0bbd175e2a883790aa60dec2eb4a17801e03324e1c0a701d526e611d810c81d7016407547fb9a720412273c1fd03fe01842cb43f58bce0aa405d8c1487e30fc427383f4877b0ef43fd49b7895212ac18149b58c861a524d8c059012904362bf810c930b15f40218392894b1294283494b8aee15e424943278a4e0c9a1bac51d09aa252a0ddc375037506360c6824c872b0d4c590418d872a025a095c18d0255254e2f580bb07e5252e69b849289071364241494781aa06b24a2c24f066d24d61a1833f142d097e4a3825f12a520c6007801101d51f8e1ec80d703521b1420847b79276275406b88ae863312ac18c47a1894612bc0bd478789521eda27bc1db03ae0c1212fc33f04bd020602c8039013101fe237850f0efd000603f800101010c9e0c284f6811f0c9c047408982b602240bc4483828e2f4a239c50f0905097e19d83411295077e13a81de83b3076412f439f823e3062094c47302510dd61ba839e866b15f419a42178462085a244c517136902c6058825884ff00cc13f44658a3211921adc4d30911071e0e3835a8b8b07042e2446583921192367c1bf0d9d1a061bb837b0a3e032c23083fe8a8314742a045df8d2a141a2ebc60d0845175611d81e88b470d5c3c3454189b226da280c5010d821ac44484501909a1aa442c44ff86ee0de44c244f9847a0472258c7a10355114622887e289131454246433589120e42199c33509ea0cca1b4c58d0bae155a1adc51917b5083e12c825b0022083a184c39107fd073e0e785de842f045c418420f8a9207a2089c113168d050e38387ca815702ac12c411396a6098c5a740f181e206644a28112823b15d4086c04103d103c6078810d17d213fa078c5010a5614b4078810d09f22ccc5f4836b1669044e5f48b58821b13e408e82d5021a2cd45958b1706b62cd4089827504d2) (ReplayFast.packedGroup 6 0x2bc0c580ec817b09d42b380bc8b2709b466d456b8ad62c5a2c7c9e912820d3c4f3440f935201ac35289aa87430e8425d840e82c310ec1bf8160878b0e5c21880d7078915b618d875b0a7d14de014855d075a11fc1c185370b55155e0ae8302896712cc46244b78d222512259c8db0d4a237223cc51908f1124628c84dd08f3070c29c444782b2103e0a2840786561eea1dcc397099e053c29387110dbe03cc6988d4f081e13c434c8702876f17d42ab43ab8fba1232145c3730e7108d630d868a83a715a420340c18d722a4454b86a1152902fe2b9839081430f9c1d58380811308d4050808905aa03040e983b9088e164c05f81fe839b0b2c64240bf817e0a2c173859305e20bdc5ab8c5d18520bcc1db80350ace32b465583e70402005c02e8bb5075603fc1c082550eee1cac3cd86c3039a321423c8cb287730ee4223c2cb18e5101e23f80f90922194a1e0c47f01f2124432743b9877202fe14580bf05962d5a145c59305162d521dcc593080e32c4145c2f103fd074e6228c3f05e22c1a060c2350142022416a80c1167a2cec61e8c3f0b260f040e98c4f080e19fc25e81e380c608020e9c2e7183e2cec59e85930782159c100805d00c62ea425e802b0cfe0bcc1db8c4b18920eac07f83e707021ddc3cd81cd18a218a42de85490c19073630981d2818308d4050808905aa030416c81cc83b33084630828b18b1074e2068446839b07340ec82e70b26049c0e981e316ca31b46188b6707820edc01a856719920dcc1798ccf07ce342c5e0804f07560e043b98123013e029412c8c9485e718cc1dc85c283c707340ec82e70b26049c0ff820116320b9417b80170a7e1c5c39282590c82049c17986c31842318414581e285e731645a78b4d006a0edc1798c8a87d3190409387ec878312ac17b806085e71a5c2b1847f0fd9078e6108c6118b2172c0f142db8ea6002c148c6970c9907662c9832103fd07360e685930ab215cc2b8856f198e335c0ec8c6883c7029419882570b9a0b0a0ecc47f006e049c0ff820105ca017429f8bbf0ea21c5c12a86d70e4a0e0c2a080750a6107361738593039a30bc0ec85bd0b8218a431983c119aa33342068b1919820a4434d8a0483b32d8c5b080bf8b2602fa060c2350112030463e81cd8c5e0ad2060c0c105b23202060c23501120b5462b803503c6030463f85c90ace0734396872f0c221a5c2f7827504d62fcc0ec8c6e839b0b540e68c5683b32d245a581d883c7159c337867d1902190434b864d08021ca40e6c6c3039a31bc13a80ab17e503062c680c08113028411a8c4318e2022458382f1192e15d42c981e30b820e945a98b5105ca0bdc1db8c9d006e049c16d8ca70a7e15a423f8b050ea1078e2c98b5316a202fa044cc710b262d4c5a880a1046a022405fc67f0642018605f820300c212f2044cc4318b600d4638859316a62d44050823503c6080c197806102d202241db85c10ab215c42b782f30596325a179c2bb0be1078e2c98b5316a20b9417b82f1076e325c64e81e305b2329a0f1c56d024e00d423f86410a7e1d443a9871704aa002c39286ed070619440f183a50bd617042b78ca2814308d42c780a105f207fa0bcc72b08fe2c12050c67b0b1e12dc25d84a9046a30fc638868318fa02840bc8baf0052030463f85c907d2183c319859918ee12cc6948c570ace0cbc17282f318e6078c093872505b21c5c29f8c80896712cc2568d2918ae09d41358bf303b231ba2cccc79175e0df42b283ab07ce0f341c085c104aa15c43ed8c8109df1a5c2f643e9975e00a42c7867b0d0631f425b84a90b8616f41d285590aea15cc2b88c5718ee0f34640847f0706095439581cd04ea2fcc061c11b057103063418c7d0c52170c2de83a50ab215d42b9857118ae31dc640847f0706095439581cd0d8609d4637859917e5028611a858f0cf631c461f84ef18ee00dc159867b0b1e13bc63b868318fa03d40878117023e308c5f98c7901420fa4060860f0c52030c454827518ad03062b285c30b7a0e942ba838118ae1df413a86f301811a0e3178682846b091c11a8c7089df0f0c27746ef8dde1c5450486b713e51c5635e86b513ed1bbe5078a0b0d8227e2102c20503c11b0e13581cc8d5b2fb424f8bf88be332746538c971886328c34b849e8bbb005c00880988ac3005c00880948a83049c09c453f8c820b02298c56b006a0782297c56103c1114617484508a57082c0f044f5861e2692277c5730b81138e2678baa8993070430a41bd831606f2260c17b0fae05da24fc12708fe190409c87330ca1125609c8b39070911d6093813280ab015403e40218042004c06644518ba61c5c5ea8543058106c60c28153069e06c21d3c55b0b120ebc30e85a88747157c0e783810eea1cc21d0c4e50d09030e16a856507d600cc1d085c90be2030c3ed43a18aca0fac01983a10dde1bcc393872f03c617c42e48cd8874333b461a803307d60284060428180ae0a040fa4389831606e21aecc6d187a11fc63143398bba096a09ac7f502690cb62208b32835f12e40da41ad83860e9a0d5c1af035a127424f84f309ea105c5e3869c804f009c2ad83eb02eb0eb41c041478d4a01aa039c52f165e01cc1ae87c709ca14ac07a86b902ea05743358325065a1d342be84410fe21ff423a8541028e12f41c483a302f905d6039852f0d72)) (q (ReplayFast.packedGroup 6 0x16a2054c3a504d600ac5d885670bc2179c30e8381191a0efc13d4087822e00e4105823118de021c04b804d00b2016c3c8861505ca0bac1b08c88810f08c4637803902d2021c10d80a9014e309402b879105ca0ba41758c8519120bf40da8360843711d40998c85024a00240ed80250f22155417282c88417045c15942058ace09ac1388c8304ea2fd40158bb103ba0b0c0bd872b04aa045c01c85e10492083410d80990102130402e8c2509ca31bc2de820b040a18a4649421b84d600ac5d8856703ba17841d283c3078e0b1c64683e70701083601c809b0ac20e941e180cd058e07861f1838082f7045c01c81e10a56081c10e8c6f191e1bc402e821702ba02641e4817a839b160c2c48c6f00ba08c410040af937a09241e18483013500ae0ee81cd0586086c2f080af058e00ac135827517ea09c4641856716561c94394872b0e16095437480a1191a08341c08175074a323c31981550dda32542b882d1190a049c2288c6f04662c52106c21b00560674129816b026604f4004837f00f907362f081dd015e0b1c135856704e20b6416b82cb04fe094c1068c850a6211fc32087290e56100412a86510bd61bb2057c26b04ea2fd413885e1043e02bc0ce825302d6321c0e682d919290736138826b0bc209d45fa821f015e0674129816b190e07342f0827104d609d45fa821f033a094c298872908021c9438b81270a7e0b94197869719ed0cbe2f0827104d609d45fa821f033a094c64180af02d6321c0b4866f065e091c33881ee86eb049c58f421f833a0832057c26b04ea2fd40aa826b04ea2fd42b385e1008600ac05781e0841b087c10d820d191e022464340af8e521cac38586e905de0e9409e847b017e0e340f783f9015d0bbe03e800902650b1e13d8c628587317c1358c86854b1dd43d783810bce16a213fcc9504d6335a13dccc704d6322a129c9af188107be647826b19a1063e2b9817980860e3c26a839282ab0674620403398823214643847f00661b4c13f413b807a1752089c245056503de07b810185b231b207bc55d0ce21692057c3af191901a633a8c8e805f01a407e8c8317ee09a462d857b015e17e42fd860f0b9e329416f8ca7005e34dc69480490db60e942db820708f6328416682d50aba161464b8c990b52190433a87cb0f66193a017c26918b60b74621802f05be329c64e847f0a3a12cc05d86ed0ef21c2c166813b024e325a057cbf704d2316c2bd82dd034617e42fd85cf194a0b7c5fb826918b60b74621802f06ea329c05786db059a0b5464e8c97193211fc2b486d3096602ec37640af994e2fdc1348c5b05ba0dd43078c43001e012401e8c9d176611fc25980bb01ee04043768a49184e327c3b9824f015e18b43d684091a0e3282034c0fd00d2044c0aa818f034206544c1818f034205e20c7cb5104c62d0a0bcc19d031e15e40bc8c6304c632720c7cc4304c630f20bcc5770ade156401b818f194e316c65081ef1766087c2b583ad02f107be23f80370072033400b81ef0a62081c2ee8561074a05a407c8219967204f20f7c47f006e1ca4395870b04aa04f407c8169074a025a0c7c5f9033a252c2bc85770ade15641318c6718da0d7425982a503de2eb401c818e83df00dc30783ad01f209543e889ac831f152c2a4869509ad0556034811301fa2d346418c59033a06840ca8c41006a0bec2fd85590ade15dc2bc8c8f192a322c10c847f03c21ca4395870b04aa04f407c8169074a0eb41638bb080d303f4020857b019a01a45a78b4d0e1101a60ce82df01fa15ec02080cd0bf617442e383750db601a45ad8b5d04f501a603481a1059a2d5c5aa8d0480d301a45a98b5104f501a604f815500d22d9c5b2827a82ab02b40c78b3b167a068428340698c8215a41b981d1006e049c23f813b09661c14387829d1a661c5c09185450efa002c12b82c102aa07bc333839d0dda03e43278331099a01a421d859f07661e043aa867305dd03f62f785cd0bd217c464881d104c631a40ce8041189e033416f80a719ae0dd41668c2f0db632c466381270c820dcc2b4847f006e12cc09d80fd0e0a1c3c5df87170efa002c45482c301f2193c66882530b3e15122f8c27104ce3164020819d18820b7c1ba8c950ac60b3464285f10bd60b5464386db191611fc01b86d30dd917c66208375192a0fa436d8c8a8bd317bc2e68c83194609ac62d8041033a310c30685f50bd20b3416f8c97194e0dd42f883e988fe00dc1f445f5833a010416682d50bea29dc64b8c9905d20c3c1868c71123a265c11581768c1b0b7c34b8ca68beb310c16682df192e329c1ba81270a7e1d4412a86ed0be31b6c64e45ef8bde09cc1368c828bdf32441328ca28b9b2fdc602826717e9172635b8ad28b87349c1b843d189c20f422dcc4e10cd60c8c2dc403b8076025c01c81a28abf02ec2f583f0888f0e5c218841486df0f644a9434789ca0cac0be4319868e251a0bfc3710d8e1cea0abc07109c60dbc082414b837e111a064c0c9145904fe0a58bd2819328743528a2e818b1ef425b408389ca0314064817f01062f8c09f81570f7505fe18c817e8a370d5430286930d390f4e27083d28413338c674820919fd05d62af817487fb07d43ec85a6870f0d2c0a7843e84f309e428d838707f9170621b87f08b7b170c123824902ed03de5fb80f7176516662898952815f) (ReplayFast.packedGroup 6 0xaca02ac10b05650146005826d0b96099c0e8802b0b12014402a8bad042a04240438d2504a20a24142807a80ab00ac005826d17e2002410540518056002c1368bf1006e074a004c00b04da00ac004802d006e0774028826d04ce08ec07c405184da099c0948bb28013002c133802b0012150c2c4805518b631c4114822b05be32640288bb280ab00242c48543005604b4081802b0016099c2e5826d001201542c4812d009e1614103856517e2315c635822f0586017c0508c650c56046c15b405f8efa1bac03e816b03a501562c28589040e159402a812d02f62fc46108c5718d6042c02f893d08121064632861d07ce028412a87770fb61f443cd85ed0b5a1ad4222417b8b12150c081c239044e31d416f8027190101562c4854318b604a463880f904520b7c64c8051804e329a004c207001609b4133802b02f600240288c5b17ee04a463880f904520b7c64c8ca70cea14dc0ce8c4280a305ec00482070aca002c1368051044e05545f98c230b560104053810b0f9603343ba81e080a300ac0bd8009025a081c2b2800b04da172c13381d117e2308462b810b00be08bc161893d00a20e0412a87d10cee16aa028c40917e230845a08b450aca0dcc1f385e7033a31942d48c3d08321f243e587d102d631ac3d685450eea1ba400080550c0e0e0c03e81030cc211f402887a70df105ee10381090aca0dcc005826d03a200ac0528d2502f61f243e587d10eea1ba41c1838107c606ec096804f00fa048c09781cd044e07765f881d3833a30f20e6cbf3033a30fa0ddc2070016099c0158c5b18e200bc11580f5051e2eca0bdc2070aca05d630d85a882ab08e41138c750cea0b7c640412d825a2ebc1138bac825b08c411d8c568213159439882a50e6d00261038109010e1594005826d04ce00ac07c8129047609140368bf105860f8c1c0819d0ee61de412a8c3d0ba61c2c3e881f503e616ac0048313026504a662d8bf7047e0b7c64c819d194e02a46214109840e1594005826d0b96099c0e8802b04a20a1c144828500f603e430d85a90f961dd41c083e307ce01b40178bf70232327a036c23b17e2308401c811700d903e65d68bb3173608e45db82df033a2f045d480a98cea011203dc56506e6014c05487c90f961f442e9854502461dd43748bd508e202840ba838300fa01ec0a882bd0cc6179c1f284c7025e040c37c86ff1a6204a420984ed03761282054c0530aca0dcc2d585a9074e179c0ba828b0ee61df432f85d302461bac5ea807d00f6054415e831302060bb43ac86fc810f16241d6802d0aca0e8c0e785e71381011601b8565008a074c1e082550bca150c3e885a480d3084c4cd40358f961ecc14840278cea15940168225004e0e042f585e70c9a34ec2d640278ef2095420087d10c9a17942d6400b804e322c2b2800b074a00ac01a8c58808b00dc07c4035806a0b7401b8c40804f002c1d2802b18b216046948207008a321c0138bb1115204ec1158c8f190631bc2ad861f0b1216a43e482df059a174c38b8c95190a190427e4027808a321c0158c59004e0b7c64a404580560b5462c402780563164694820700160e940138c6f044e08b46418c8f0c3e19d42d682dd0f961f4462087070dd200a40b582ee804f00ac62c8d29040e002c1d28053004e3104014816b00fa1b840848033824e1142013c02b05ba3162005c02b18b200cc5d8800b004e081c11e82270472323c6378c87008a322c16e8069192a19d4620816b059a321409380a880d301242c0839108f60cd41698c41190a00a40b581270a8211443824045801600ac62c8027047a323c019855b17620eb4016803585ba0b7c0348c40804f00cc5d8802b18b234a46458565005a009c6478575023a07a45fa804505be0fac6208c95006a1bb2013c02b18b20b740198bb1005631646948c8b075a00b42b28c41010e2fd40138d29191600d616f8c9508fe00d2043cd29191615940868069992a11fc07c8035859a0b5464286d3190d002e0198bb1005631642f085ef19061734005811d1a52323c64582dd05aa0eb41118c41190e05dc0b588f4801717842f785cd033a081c0158c590bc217bc2e6804105be32542b18033176231040148035191625fc23d82cd05aa321464381270c8205ac09c87050e1e11440058c6f0c9e08b40344035805200ac62c8c8305be32542b1847f006a09543e88087190e1b4c084c2cd1909021e1038229048231bc6478589075a187c2d44035805200ac62c82df192a158c07c86ed075a17ac6478241190e0b340b5849f190900ce0158c590bc200f44548c8f0ab600cc2f78c830b9a187c16f8c95006a081c115823f18de321c2c486750b4e1f243e585d30eea0a04612810900b203f404b8483033a0f8c4bf8c410dda322a01ac2df192a17bc2e688a9191e34a464582cd05ba0b546428c41190e190401b847f0cea1b4c1e086ed07520f8c646811901f900ce0158c591152323c2ad803d027608ec2bf8581192a322c01a8bf5059a0b7416a8032806b045c2ee809b019a05a40a283e318821bb401b847f043100ae138826b04ea320c5fa802b1762045c089826b04ea2fd4043803502a902a6174856c810f09ac13a8bf502aa0774161826b00562ec413a8bf504e2320c2b385e1025a05ec39287290e561cb42e9870b04aa1ebc10281ef043a021c1d280a9039a)))) (q (q (q (ReplayFast.packedGroup 6 0x320463983af0b5a190401a404d8c3a156c1038589004e2edc5d48bc1176a19d401bc0870e41009e2c483af00a60e9c3e487d10ba61c5c37481cf03ee093c01382e9188e0dd465f4027995231140b5802900f9000e004800b04da099c01582d5004e156c62d8bf118c6010c01b800318ca0fe406681a1033a02b40538c2100a20acc103822f18ae162414381cf0e6e1ebc01e83a502e900f61c683fb05061234236846b094e18ac2114003806e000c0898bac8007187401b8043168e2d0c2ad85cb075e000c61080a7019a06840ca83e3005a00f40268c5700aa0e9c63587cb0bb21ec42f68697136a31b202ac5850b521f242e98289039d01361178054807b081c02a400380ca033c052804f01fe000a01bc55b0b9603d408b810b02362eb46108c65014a013c30e8003800631ac146840d1a0e00dc0714003975a30841d7803d18ae08bc02780a516822d145a38b4306161654585820105ca0be417882f705ea018c62e8c6103b212f419884bf04ae1cf439f874f04fa1b9437a80e301c2102c0d380f70a86161c16287a70006049c388816f00f100f62c482150b521f6469240278b96009c16a8c5b17e2319c123804d18ca0b5c0448053056603d40858c21014a0a1c15a860f0c5231ac2c5840d01c6182401bc7670ded00b602181f109ad0026005826d04ce00ac0048037007a0b5401685650b96316c5f88c67048e013463283e7014209543ed82b50c1e17b434b8100809b18cc061403d806e0194004800b005601341618c67007a05dc61e816b04ce316c016837300ba0b4462e812700ae1c14099405780ae30841738c570422114202ec37d06ba31b461e816b04da2fc403d86971249016e1198c56807b00ac026800b04da00f202bc1d1014a013c091404d806e0024005826d009a300c0ce82df19a632ec0168c4d02d6015c1668cae80af11fc2b28056809b00dc0168565001609b413382dd00b62fec5f6816b05be0b346038bf908fe1ab4093804c80b70b740168565023a0b7c11e82cd1932310c6538c9702d611fc02bc127093e01362f58494806f0024005826d04ce00ac0138037009a2ecc5cd84f9177901364548cbb05be334c16e82cd189a017c65740378056002c133826d0012009c2b285cb18b62fc45d68c67022e00e4124804d079200dc4d8819d0d9e270a01bc02b0012319c00585cb0aca099c62d826d17e201341e38c6507ce0e941248039022e0df41b981d11842029402e805b012a05a40b9815d187a1bc401b8c570702015c3b9877902461c2c0938c5d05a20d7409e405d80560024633800b04ce316c1368bf10492017408b82b880bb00240158c670016172c2b2826718b609b45f8804d07922d0c1dd8b47097a164461083c718ca092401c81170bc2183c3148c6b081a0a340ce8c3d0f0e011401b8c57041a162c3b987ad0c1101361248039022e2d1c5a1837303a2026c04c80810032013402e815b1842067462b87bb014a0a1c61e87870b7a00dc179860f0c523194635840d0b1618243f083d50d9a1f140fc81270c7e0b941648c5c804f0b5462d8bf1175a09141054009801609b4133802b00120eb41d48069004e014616a8c5b17e22eb4028811280d30b7401ec19d17e1009e00483ad074a002c13682670056009c61e8ba9188e2fb4621823b007a26e408b809b013213041668c530f0e01740ad84e5188a19d461f830504260ba44c5402780120ea41d683a506fa0dcc005826d04ce00ac01b802718b62fc45d682c300a200e40548c5d05a231b41ae807b0cea01b404d809909820174272806918ad01b61368bf1175a00e41338c5b006e081c09680f9184201b402c83e3012e1bb40b4821881f316242b2828700ae34941fe87310bce1dd437640a9975a00e40e88127015211d40b4809b012e081c096804d00b216246108d25014a1b52054c127175a00e40e887050e16021c04c8081009a308405286d0810f1c5c2e98207025a162417481f3049e0afa03dc1a10925009e01b8009075a0e941b9800b04da099c0e882df059a009c6538bc1196a301c11d803d022e02640408127013601346188169014a1fd423a4027859a00dc00483ad074a0dcc005826d04ce074423f8027176e32645fd8ca9047600f408b80990102049c04d804d185605a40528134804f11fc166803700120ea41d683a50aca002c136802700f62e6c6008bf90476047c369809b070a05a42f586ac80f719d423f804100a2017c5da823b0132026c260805d02b61eec26c806918e5017e23f80370aca1b4c1c285eb07d1014608b811b1775009e23f803700120ea41d68565001609b413385e117ee2ecc64f8c9702321b4c07e83e30709002600582670056002462d82df05ba0b546538c4301523262004c0090016009c0284045822e017410b8203013205745f0402784da009c16e82df05aa2fb460380a917f5009e2ce856506fa0dcc0e8810d05ba0b3416a82b3022e042c08d817700be0f3c01380a5176e32e46238ca9005a013c050812711f1009e0138c53178205ac11288f4804f19d40228ba9188a1904013405f9862307c0548c2a80a300242ce837d001609b40158bf100a2315c02a8c2100be01ec14681d918d62c2c15982f5022e046c1618bad18ca0f3c112899480f716741be82b3022e046c63283cf07ce27f202fc00b005600241368bf10196) (ReplayFast.packedGroup 6 0xcc0d14063872e0dfc1ec854d1a8e1042029c66b0646014a02fc66b0b6a0c8c344405d838a023a02bc0e90991014e26e8b6e803f01c4266814f055a19dc02a40079742024c60d4005800a007c2488006801701bc5e84005803e0014005814712710016005800709ba015c002879700d61a944e640058016015c02e80530016149400384dd000a23fc4e5814f0a2e16842448535138a2744212845f099e0e5c455807101ae0ab421c859d0d1219740af86d909e2137a02bc05700d6002c35286af13b5015e02f800b00d61a9402b88ac80bf017c0058007085601ac35286af00c6274c22a89da80c7002c003806b0d5e1a9428c805b000e276c5e689c680bf0f8c0058007000a017c031806b000e1abc0e388fe80c713745e684630b661d3428a865680bf001c02f81c711f5017e02f800b000e10ac0e388fd00d6115435788fe80bf060c3cc872300d6035c005834b03561814207405d8d5e01aa02dc397070d015e2df800680ab035c2188397029e04842714053838e001a028c4cf00e20ab2010c1d703aa092a005c06b000e137421581c70a32036c23c89031276053c4f186bb13ba1e5c231845500420dac005404f887a12c2026c2371a15012633485b10d11011e31e87ab0c7501160a88310808701c41cb80d9086204146a2841480830c3c01ec5c309c500de1bf870c8067011c1c6400580d6001c0e380330d5e1a9400f800709ba0c2c4ed89010f2e10ac23c89cd08aa24e44e9834b029e001201ac15109c500ce019801f000e137418589e30d762774248893b038e14640054033800e01ac01989e30d76122c4ee40338d4a1abc24589da800f001c035402f82a22da2016c1ff161207f42a8800f02c500ae287816080531e3c1b8402781ae0504593400b9206053c03589c9034a1e5c29a80db084a115445780210f6e0db40054021915e27244e784d313a9007e00f806b0d6e1aac4f1401f80d6277c35289e0801701c43fd84e280130dc43b787f0800f2cfc35e86a513b1001635789db0d62275c2348463115a271c1dc84e2800715bc31185f6800300ac005826d00022fc40048c6300060b0c1338c5b000e3194002811702162eb4610804f01ea06740658c3d02d600a400f807700f208941d28c670ae605b200fc19d187a00a40b586e30dd61c1c3d7847518ba0b44636818f18ce187433a83af044a16b200cc7af0b590016015800b04da00045f8800918c6000c161826718b60014337800706ee2d1c5a181a1032a067401685030cee319c2b9802705a2190c32d801918d618a42c683690b7609e401040198032007a013c67318d9007e33782e30c86196c2fe86ee80330a2402d82b2800b0004015800b04ce316c1368bf100060b0c0048c63000e31945a38b43000a317400c8c670ab618740d08195033a00b461e82e30c86009c6358585003e0ebc0b580290b4a050c23a4027968e2d0c2ec8694803f16141598207006d0066015800b00060004161800918c6099c62d826d17e2001462e8043033a0b8c00c8bad078609244de809b090e130200ccc3d024e09b45f8804304ce316c032816b005205dc23a870500ae207440c85e50cb219e440b874d017d00160038c6500860ddc5a38b4303b60b3c1688c3d18da0014633857303420654057802d175a05dc322816b06d231ac3098697125e24ac24785b3017d00160038c650c3a0b446368563059e30f40218b471686172c0e881a1032a00b43228019004e00143e487cb02d205ac2e987b1175a085c62b85891a4a308405380cd07c613ba00cc2070565001630e8563187a009c3e587cf0f621c1c3ae831b05ca0b2400c801f024a0334099813707c6001401485ed0c921ea42c18589025a080c62b40278b5a169c1d785830b122eb4096804518ad001e0218b471686046c1fc83bd019a319c0d0819d003e02b40538d05187a00f461083a5077e2eb40b58029044a013c03e86e30dce1c1c3ae813d08ea11ec62e89850c8a31b41fb82c88003000c004800b04da099c0008c9d17fe32dc16f8cc909f2331433a80071986046c0ce8c49059a32ac09386410ac6009c16d82c0804f0ba463b82270565001e1368bff033a099c64e826d17fe13e4662861d00820b7c6648cb70cea158c624800703d20b342a38cab0c82049c0138bb9008a31dc2c482130069009e112802e800f09b45ff82df04ce327427c8cc5040e08ec1138bb918ee0b3401340018006002c13682670056012469482dd05be081c166800717ee32646538c43192e158c32081270002327c0268ca1048608b45d98c7102d600a401980530dc21c1403e8139074a11ec4bf404d824e19042b182070c3a19d40178bb3045631c42c4803585d2169c1608d2f0f9500be33a8127075e05ac01485ad0f961c1c0994001809234a410383f9077a34dc36d89bf005e32841d2847b176603d433a864f02d6000437487ee800f16041668d29040e0b7c16e826d027608f41138035000e01345cd8bfb1806301c5f68bf900a22fca003cccb197232b46678007189631e4028c2e90cea05ac093856c809b0fe40bc40359a52089c11e858102760b3410382df05ba172c01a8c4d19a632bc5de8cbb18f605ac01481270ac600cc02982e90faa1b8438280770ada01f409c84430876192c2f640359a52089c2c0813b059a081c16f82dd0ab61874026812d02aa)) (q (ReplayFast.packedGroup 6 0x2b600a80e9025a02b20bdc349068224fa063c0c703a103060bd80c0832707141844083838a020a03cc19300f100b60eb802c80a310c402841d981ae1fda0bec17d14260cf452e41d58d6e23920e9c6a5125d05b6302816c83a3118469641a58d5e25f2048c0910b661c640d241bb8f9a114a0dcc1bb0371073e35d892c82fb0d240be41cd82ae2b1a0ddc6a50ffa2b9a0dcc7fd15d106be5298a0d049e2762031c4c3084e018a0d3c341069625420d2c09108ce0f4a0d0c315133906760ce86a50d622b1a0cecac90d7a2b4a0caca2b133e07b4506419386920d044f5419192661af4494418f8cd6155a0c0c1810609060e2248986830312f42cb81e282fb0d044f6417b97b22bcc35e86a515e905e6392852e82eb11246ae417380ca0d1a099c1330e3504160388431020905be0a8830f068a35320b6c0d9088d058e0178835008904760c2869306ae0472047c08f0b45057e22184cf00e2035c0af805082c30d5c053c221030a053c053415f8c2e110c1cb84470f261e643c2870107661884082404d89ca0c94343817d009a0c1a08dc0050252093c08d41578be60eda0aac45b0c71051e25d84ab065216d434340dd81ba29ba0a1c519038614ea00fc431003d037606e8ac4827b0ce4587413b932604ec4d086b1133904ee35286bd133d04e648c8b6b122104de3fe8a86826b03a422b841f084214140d7412d86f604b2084c50f021104b61bc812d002904ce2918734825b115c20e411b80023242071c0e3023504a612c80b1016606d2093ca5b049e284208dc11b024e09d42c94127981609ac6074125830a2c8c33641218382062c2e2877b0602068a08ec41b083a17fc06781810d39046e0718cdf19ea09a460a411984be02f605e8119069a0d644a64119942a252208bc4cf0f0a260428583b08227234455580d712d104360af84de821713946a040fd953a2a6c34f8a9881270efc04940f98d5603f2036c06d01f103de25184a481c7038c137827304ca3372071c0e3181a098c60940e384ce09c460440df81be29e2036c66f00da038c35480f68213130c5ee410381fe040654f8aa10d422a6207fc0fd15fe1aec58140fd8d4a1abc57e40f981c62a845498a9e81ef1a7c54a40ef8a3e1d2a076c6b71565038e03686b10d561a9457b40df8b922b4206ec6a51585033647486a511d5031634f8a768187192c26240bd84be163a018c031017902fe19583a0806b144c01a40038b9e000a056c5d7002902a614f829d00d5027615483f2812b06143f2808986a60312040c24f0532320a025c10b021e012a03fccfd19c209bc60b407d816209640c881b8806b10b41b74015806a005441d4035802a20fc00a86a51079008e044809c802b01f401a8023018602fc00a89bb01b9005606e846506ee00541bc801d09b602b42318094806b01fc066807f0186008c28c8035179a2222011c02300fb030c03f807d11121aac446407d818601fc03e86af112101f635f80c2806b1aec35f888e8047030c06f80e30b7e1464294837706f611dc011845d07fe20bc0c98552804701fc01181c701ee206a011c07f00fa008c01a83170152109c04040a990120154412408181da0e5c05486ab105900d61cb886b101e20a421380a88047133c28c807f00fa070c01184790a76121425584250c2a033c01a886b101e02044394035872e00d420883d901dd00d618b879313021aac4098035107103de355882081df1aac43640ed8d56204a071c07f10c2030c355886481c30cf44a240df818601fc06686c101bb1aac44340cd8a0221da04ac0950799030e03f884d10b21a7c42a40bf80fe1402057c185085d02b61bb837909b6118c1e540a9830a053c3f1409d813a2162053c3c5014b1a640af408f81ae1a4c21a808e813b1a8c42a409986c6027203fc09900fe215442486a310b102660e3807f01321244411409980fe01f40528098812f109c04b40a590aa061440a86910a26028406e88068143053c58d4099830a01fc03e80a101ae210c04388151096053c21a84df0e3e1e5437f85a10131028642184dd0a2e0284403409990820e5c03884150c320412047c723100a1c7c3ca860106ae2dd420a407f80fe023c04c81c7103d026603f80990d4a2082050c45f0a6902660e3808e812f144c237837f09860c9c3c4879d07da1a5c240408f8112221c352887e80ff01fc044c6b10d7a225203fc07f0922022443f402382ca008c00e80ef0c29022603f84910d4a221a03fc07d011e20b404b86bb0d7a01f403f88750112109427f885d0862109c405868110cd022604b86bb0d7a01f403f88750e761c7c37f87950e3a260438d81850d2205a4011801d0132219c34080ed1016072c06b8089185a116c42e40998a460f64289877f092e104406f883680ff1cec38f86ff0e3a260438d81850d221aec29184dd0a3210ac06d842501420f6403f80988143028404480a510d22f3442d40a5810e168442f40a19012021c40640998932123c259409780fa2254047c6b10d4a20ac39d871d0e3e260437f887f0d4a1abc26e85190856036c212888b0d4a2f3443188110113053c06b8156810f13743cb408180e2018a03ec84510e21a94437407b91ce25dc06b8ade80f3283419e8a5280db01b43e38af880ef0cfc52b406d974e2a8c35a8a9680a3053c0284069814e285c49e40338f86) (ReplayFast.packedGroup 6 0x1c6c3c5855f00d5015628c84db179a1b1423c8a99010e2a0200fc017003e015448c4033830a076200dc5190386062c00d80331771007e28c80170026009c07c8bcd003e1fe424284550386029434f821a814b0814076401f8026007c28c802701f22f3426880a50d3e2a3c535864b018601c421d837f00561e8c3d286771a2e1b7c1d8849d09c50296009801f0a32009c07c8bcd09a203b4038843b000e02ec0354007951a0dfc28c8bcd002600dc54189a308aa0664003401f818a037a00bc01f002d01a60388b28803f146400f801301fe2f3403480df1606080c55d800500e20a9c2f580bb020e1bec3a1812704ed01a607f80130d4a29643528acf0a322f3455c843b00e203d400282a7017600f40838a310df203cc11089790286070c0c5817b02ca11540da80691735023e267850f08e60dfc084812f02620fbc1d883f1076a0f6c1cc839b100608d200fc01709a2146404787f9090a070c35b86bf0d5629744be80f9067e2f3422a801e811f004c10683170a321adc35f86ab000a2bc407c82a701762f34076807108760dfc08b4013838e004a043ca411542023c4b040278d661a9c55140138392004c0138897014a137423c889f029e168445f842b0892230c04388c9116e02bc45840a58026009c4658897119a22dc05280a7113e061429386910b4222fc267851708ba20bc3fc8199096611bc288864b01522c8438d85af07ae1dfa054c3531161029e0a1845d014b1acc4644027804e021c009807b81fa1abc35d88ec804f004c01388990d562272013c0050026009c03d86b71172228439d8185067e1c6c3b084b7116501ee47488a311760c5c39d833f01e61da41b8829b1169009e0a1845d0026075435d86bf11d1004e013801300f610ac22485a11216021c26e847911de243c06b89131232180422387990e4608640d5407b804e004c48c891500ab1a7c48b4027804e004c35786bb1265009e0098017010e07844964017802e24c435b8932802f1aac0e9401380f6004c00b80a500aa10ac22480a702be2a0c013806a814f10ac224895903e22502052c013002e168453486a114d501ee23c84dd00ab004c00b860f00aa34843508aa080ab03bc5514013802e004c02a842b08921abc35d807b0d761abc4be815f15c901ee2d08abc80ab004c00b80550d7e1aec0d6897902be2b8202ac0170b420152009c017055e183c2d084790386004c26e805500e20adc5d940558d7e1aec55c405180aa1fa40284041829e0d0c0204027947202544f840178152168400b842b010e1094224802680ef035c0a08104804f001403b8027153a299451f895f14fe133c0534027854e009c3528977156e2b7c03d81a6804f25d455a822315b9005e05480f906ce005a00fc00501da01c4102821f0d560a9c4bc8ae1029e035c5af8431014a009a00bc797097e20bc0cc85a1002e00140c1829702ea03ac0b0801f0d6e2b8c52d897b03fe0cfc111c0d7034f1134082c6f90209060e3cb84bf08ba16840d680eb02c2060c00fcaa112ca007c54241838d6e0a9c52d897b03fe0cfc680416195761adc53540eb8d4a1a7c4b08a8114ce058452040178f2e12fc25584a9094e20bc0cc845d0b4200140768223002e05d4075821e82eb145c0c1862702e903ae03882050d562b840d3843117bd005e14b80ed00e2026c00b8245046203ac1838d13040a087c0b786ab1461088e2d080ed08ba06b410282a7043e1aac57081a70862340210fc97d1606007c5724205953e2a0c00f896281db29a455e86ab157102a62d0814308f2070c009845d09ba0adc002821f01da01c41028bb3015227d2076c0ed14c9087e54d8205156905060a0869b089907c61508603008506b624484a71a2611243fc85170a760f742d0883103321d2a01ec30f02a20cec01e4117820e045c37e40ef953e1a9c54d40138a32070c22c801a801f032c6af80130a0a003c077417b8a32070c0d6801a8027357c2828b2d002603ba02cc693066d00ee16f88a90d0d00761a5817a8037062c00d801d0075006e0c5803b002e003c00d805903e1086e5888a7912ca291454285130143061405041db9546076c4b14219920e0d5c477421785ae0b3c181400b862a002a0d1c149034508563528aa6842705941b1421191ce2cc4496420d8d56037a105c07101522f2201bc50f006d08161538b1284072aec21d8ad083ff2aec571843111d507e64658a67087629d20f7cb9d174609ac5cf4137826e06720f1c54703dd04de09b81e283df153c2fd4017802e24da0f1c1e303dd07a6256853c83c715f40fc86a5156106e60f18d1514161ac45094137826e0dfc0dc41e183c21a843578916819b07a406686b70d5623b20fcc57d155d07de30581ba83eb233c35088cc826f07bc1bf813683e719ac190874c83e3028c30a41e9919e233434f88ca807300e412641e192261a94495419d833a07a20c1c183094e12220e4c1c9114d03f60f088c881f303f407c80ff0d6e2c020eac8c903aa238a0f7c57d14c507a653b8a790d4629c20e5c4c70a1e01c401b41b38366072a0f0c1e111c9078e68889f883c31a9447341dd943627cc0f6898e80ef07840ee8077153907864af89770682253a0eec34b06ae28fa0edc3570696290a0c6c95b12ad00e601c818c83af075c2f285e714ed075e54d85eb14e50746532837f14e5))) (q (q (ReplayFast.packedGroup 6 0x21401d40498d4a2442001c6bd0d46291400180048077079418e4003800e000c036402382b2026200dc15d00e9000e00180070296123c01181c50d46006c05181850d7a27bc3fe80bd144201cc0a9804f14f1006e03480030296123c01181c50d46139419580070cd6028c35e89ef0ffa1d340398a6b003629e2011c00309ca0cac247814b028a01a40038be70f0e101c0a684b90d4600ec051818500461af44f787fd017e01243a68857017a12c404e87cc80771a8c0018145029613945f38365065605dc3c3848f00d2001c02e8091007e00ec087811f1a1e046409681930d7a04ec0dc8137144207b4675403b800605140a5840702b61a8c1958177011601a404884e50f0e123c01f805d096a00ec5f383650f42001c05f804905a2018401186bd0276215c05e8a210412020c088807f026e0ba46754003800e1a8c00180a10111028e35e896481431af40dc802b12c90276212843308820f8455540038a5a1a8c034800700060d8c0c5806d0d7a04e40dc8a21049e0d340498197033607044f7829d012e0ce40588b0f095e06f204bc34d049e315467882b308a60ca41688cf906be05ac1748bcb04623392049c07d1911000e351850d00d2001c0b28089004601b435e81b903e60c8442b824f0afa023c4f7829d0882148403887bf0e020cb408380cf01b202e405d8615150a06740cd844b07ba20cc59a841d00061faa047c00700da123c03481c1006a04a4009813719150226351800703222462043c51f016a0ce412c80ab04b600442a48403080a347422d813f072101ee0038a3c80ef07042648213071100060b28129000101d63bd80ad17c501a600380c080c7066c587405b89d613a407040559312281c4ff8a03140201d40314053867e0a8c18a817e809b0574195818f05a20132020c18b03821dec020403b89ca0b7401d8176806b070401a4033830a00ca028c24f0bd602ec13b87410e8a1d7c3c684b709e61662020c1b70346009201bc9110056257201ac18b0a3e032c6af81210292028c07280c707be1f0405b401d869e061406a801d096d00ce1a984b6805706140448394803f096419c8d1c803b1ef40d840178c4a176c07140138716079c1304007802e137406d801f000e071c00981e11232073c4994013802e137428c842b084a11e40e38bcd08aa004c00e8919113a23cc491849912110076352889711de00ac48740139266004c44d401b8216057401382e102e5004e4788917123624841a580d7089a0e5c37c843f0556241402988f6800f007c003801301fa01ec0fa4013800e005c26e85190a7206640cb842b084a11e4009801b003a144c019844f006a2a742f18a6b00e2133c54e80050bf202ec15483f5174601a415c8245073e0eac37d8261151e16bc3f940358d42299403880050bf2075c05d8ba30756024c54481d1183900ce10d86a112be29fc015c03500d5007600d8007002e137428c85390332065c215842508f2004c54d89631546053c00e8a83089e29a40388853109e2a6c00285f903ae02ec15483f5174601a415c83ab0df61bf41038a8d0f1616bc3c2808e803b0f6406b8601035213ac04e806a8037001c00b84dd085611e40b4801b0d4a1aec00e844f04222adc2478aed000a295c01382a7007a032200ec6a50d7625dc56f849914ad006e003801709ba11e4215801d089e006c2478005054e00ac3578abd15e201c40208027146500ae55a8aeb00e2010401380c8803b005c26e8479000e10ac212801b000a02ec153801d14ba2b9419f8032803b1abc00e8add0066295200dc1a512e9001e00b84dd0a3210ac23c8bcd08aa001c01588cd113e22fc461848f0966006c45b402b800e005c21584550a322f3426e8479091e12cc01586a5114a234446c801b117900ae45188ed11ae22ec349873b030a04ca003c0170856115426e8479002600ac003821b1545001e01580170856115428c8bcd09ba109423c8013091e001405d80070a262c4401b84cf00e2014401a8a3914f608841bf871b0f16157a01ac1410f1200d2028c18d0e1a256201bca3514c202844aa40078a322f3453484cf00e2001a015c0170856115428c8bcd09ba109423c802b091e001405d82a7006e014403486fb0f16157c01a837f15ad0146523811312d21e0c0c287f6806f2bc455e81cb15c900ae00b842b08aa14645e684dd084a11e4352848f0056001426380bb054e01440388027006e05bc512405192ce2aa406b8141164900ae4b78aad00b62b52013c66b06421a24342859d0c8e00aa00fc0170026007c24780dc803f005c26e8013003e01540e3842b08f201dc0288455004d01de48686a5123d01462638077118228dc4ab8a6d14be053c0c280510cba043203bc0050d4a085446a8ac112da0a9c02880410cd6288a02ac01709ba004c53b88d315a62a940e3842b08f21abc48e8005084a25ac56582a700ee115455f401f8026007c28c8bcd004f009c53c86bb1599009e35086a514e5007e53b8ad30a321abc5e68aca80370f6404b40178036005c2df8102802f005c066401b802e03342df80f90d7e009a00bc1c70026005c00f8a75122a2a84520805514ce01c400d84cf0ff212140e1819712c20d6c110837d0e3a1e142a68a8108aa040200dc017003e01545208aa1153e004c53a8a8b14ce0dfc48a807101ea07e400d89610442) (ReplayFast.packedGroup 6 0xc551848f15e2052c4998005001e23b41538a5d00d2284c0be8011032e00545198363061e00f404b8009157a1f042ed84250c6900562478af10a120a9c0f98321157a01c429084410f7e00243808315065a041c4d080cf01b202ec2da8ae515a6004e3f5844b0fcd004652e80051426093c551817d054e024c1b1816503e6007408d8129157a18c42208c8c801f000c0058aa3038229740028895112601a45098077006a0a6c12780b101d22b4c6418ae5022a10a4646400b8d62002a006c1bf02b20514011831f025605dc3c384f70035002e003806d0006290c0068693000a002c00181db12c6290c4fc8367049e005c0928a1e801b002c003801080171ac40058003000e0d8c48b8a1f00da000c26589f914860d54002824f001a258c04981c1119a058c4c8829d0336065c0c5852d00d216d404b8339003e00e2005c003000e0014521891713f20d54127800d12c6002c036400d830a353c3de80588017000c2478a8d064227e40028a43049e245c428885500d205940058a7703e629a404785c1086e23343df829d017601c43b8400b8006123c546850913f20014521824f10a2215403480350a3e233414e81f314d2110429080710f6a1efc698870102da0cb40838a83019e02e42258b590066176c67940038016003c00380030026294c4ec8a0d001a238404a8973000e002c008c14b00d9003603c81c500ba267c0068a2b06c6065418686b715f20cac2998d0f19d100360e281450d961adc57c400b80261adc0078007000624a40098af9002a23844ec82a7091e2ba42638a530d22221444080690c1e283403c800b14560d8c1878151007a0dc455887690eda16cc3af898101c200bc27a81710312061c4cf813100ce0ca400680191a05002e003800f0006004c03c8a0d13b2005447082a714a601a40058ac900a210ec01d400b801e001c001801313b224a400a88e114a6283404a897302ca0c843358079035e123c5748883110a220444380690a3e002c15985b50022065c0cc8045005606cc0198adb006e00ee0f98ab0806f0364038802d08622e9461c823b0c6230cc13a8c3a8067112c5ac8627166900b61038bef18222fac5cf8131025e0344069823b024605e4604402b98aa01040b58cf8802316d40b28321000204a464885f30c4e1fac2cd81ba8017003c00380030026147c4ec801511c2294c506809512e6059403c81af054e123c034800b003a066401081b3005602d43e085db04b21014043801102aa1e7a015cc0f186e03ec06c8cf308962b6a012ccef16fe04f2010c1bd016233c200ec1291905002e00780070006004c4ec8929002a23845298a0d012a25cc0b28321054e03c4034899f0066026c0054015801e001c0018929001e001c001801314a6276450681af00f200ac4b985c500ee02c400a8329064206541b181fd19c9005600780070006004c4ec8a53141a00ac4b98077016201e40d7801514560d8c1878cf8802b003c0038003002627645298a0d005625cc03b80e5016217140e081af1106221c034812b004a00ec4cf8315190d004e0078003000e2a5a007c00700da000c01080130006003c00a8367002e1a94003806b143627cc4ae801d118d00560a58012801f004c003800302960d9c00b84e5065601a40a2848f038a01743e984070f0e1e84299814d096a12e4273803f005a199400a803708c2003a01bc36700aa1a9409b81dd19d500561bd8015104e115c08e402d8d4a286a00bc15d0cd6085c02640138d4a005c009800300d2001c035807b122227cc50d88c7006e013c14e83630a5a062c01685b508a60b8404b80b500fa0ce40cd80f7007307a4587402d918e27cc14e82b303ba012c12e8ce6802f000c0108003002601a435283210cd6183c003806b108e212448889f3118e00dc1278355053a14b40b2818b005a081c2da81f308a6017c531865505a20b7c2518071060a07ec3e685c7002e08c401c819b0332007c17d81ef17862f3c05d81de807304a45d84017800e231c4f9829d1092211c01c8047084a005c028863702ae29c2022c51f003e017a020c30704622f2a016c18b02ca14b400388c713e62444159898f0066298c04d802d0416066c0944033864219ac2d984e11ace0b4416f8181170e2db410e8b7e805b231c488898f00de0acc4f98a630136082c586813c8027000c00980218d4a01ea009c013000601a4003804f005a16d41948021000a1a94347800713e6257450d80330cca1d943b086c90ffe1fac0d8869d0a3629f2010c06905620ca42da802106c602b404c81c1028e039c16f808d049900b6003800300260104016800500921a944c7895d143601143ab8032805b001c0278363038201f401686a500d627cc0ee89b2809f0d4403c8a1a8027004c02782d1064219ac0348367136e0c0c17f805f02ce0c843358d090d1101562ef834112b9013e0018007009e01a400180130082114c0038049000a00ac352895c8097093c678829b0532263a024c007081e27cc4c48053128501060038048802704ac24783210cd6000c03480070a5a05940e085c50c2a13dc3bd8057002a00d4020802509f6067c01d801305a20b7c18281811a12080438984e103c60e2c02586368027359c0248013009f1a9451e4013819e01540588005033a04dc09d82610026093c2f580810c5e33ea01dc5b50562)) (q (ReplayFast.packedGroup 4 0x840d98012802b001c03640138006001c0048afb152a00145288a0b001e25c400588df01e20a6c127818b00d200040cd8199002602ec5638321002206840124013981e2c7409e4011800e00240018069002207cc557401180d216d433583210006001c0048afb152a00145288a0b001e25c40b2800b11be093c14d834110fe21ec008833305760c140fd801315b21814021401383ee20ca008c7630f2a05b40098ad88003237c52880051416093c54a829b15f60d0443f887b01260d8c0b280010252007464882b30c4e18c4317806d0652114c2dc8c8d0fd6166c32a8aaf08760732007c6930442061438d876101c1002e0e08003000e002457d8a9514a20d04002887f10f601a45058077006a0a6c12780cf01d22b1c56c860507b20a543a487470dba200420b849b06aa1a4c34e851b0bfe04d456c40098006002c004800f000a004447682a712fa297419f818514260d9c127831901aa1c6c38f80290ec21d1c185833305260aec0f582e905fe28ca008c0f50016000c004897d001e297419f800501e201a45098367049e004449981c500ba322410787c104b202ac6308cc1013e00c45fe401194ba0014509824f05360cfc0c2839500a61c6c4d08761056203846788b8319361a3412c80b300c5003e005800315450026003806d0016) (q (ReplayFast.packedGroup 3 0x1a4505824f000225c41b3812500da005c5144001801a06fc000400b800e00240018927152a2bec5288341002a123c57384c7000a01a4505829b001e25c400588df002228a4187816302de00f41b8899d00ca2abc3b4876b08a60ca42da83d10ebe16bc323837d00b61202008c0070012000c54a806915f6001452889271416003c4b8800b000206640cd819711be093c1a08015064219ac00982b3003206cc00881f3000a2b1c05d85b514a2282c127848f15ce21f443c8aaf00e200b400f8026803305940de80b10055004e001800700122bec54a800514a2249c505800f12e20594034800b0002093c14d8341002a) (ReplayFast.packedGroup 0 0xb0006001c0048afb152a29441a08693000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18570 : (runProg 6 (evenMask 217) (s18570,get4 s18570 0) p18570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h90 h94 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have good : Claims4 f s18570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u87 87),(R Z5561 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1992,(R Z6926 u16 16),Z1992,Z1992⟩,Z2795⟩,⟨⟨Z167,(R Z4705 u127 127),Z167,Z167⟩,⟨Z1154,(R Z5771 u96 96),Z1154,Z1154⟩,⟨Z2176,(R Z7318 u16 16),Z2176,Z2176⟩,(R Z3099 u128 128)⟩,⟨⟨Z366,(R (R Z4964 u86 86) u126 126),Z366,Z366⟩,⟨Z1408,(R (R Z5871 u126 126) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z7661,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3399⟩,⟨⟨Z617,(R Z5321 u86 86),Z617,Z617⟩,⟨Z1754,Z6456,Z1754,Z1754⟩,(R u113 Z2558 113),Z3652⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4120 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1007,(R (R Z5671 u96 96) u127 127),Z1007,Z1007⟩,⟨Z2047,(R Z7053 u16 16),Z2047,Z2047⟩,(R u64 Z2858 64)⟩,⟨⟨(R u1 Z195 1),Z4781,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1211,(R (R Z5787 u96 96) u127 127),Z1211,Z1211⟩,⟨(R u43 Z2225 43),(R Z7338 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3266 64)⟩,⟨⟨Z401,(R Z5040 u126 126),Z401,Z401⟩,⟨(R u90 Z1443 90),Z6064,(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3465⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (R Z5417 u126 126) u127 127),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u107 Z1815 107),Z6725,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2647,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4556 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R (R Z5714 u93 93) u96 96),Z1030,Z1030⟩,⟨Z2067,(R Z7175 u16 16),Z2067,Z2067⟩,(R u49 Z2902 49)⟩,⟨⟨Z270,(R Z4860 u96 96),Z270,Z270⟩,⟨(R Z1278 u26 26),(R Z5822 u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2243 43),(R Z7373 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5225 u87 87) u96 96),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1576,(R Z6233 u16 16),Z1576,Z1576⟩,(R u49 Z2495 49),Z3527⟩,⟨⟨(R u78 Z805 78),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1877,(R Z6777 u16 16),Z1877,Z1877⟩,Z2678,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4612,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5754 u96 96),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2091,(R Z7299 u16 16),Z2091,Z2091⟩,(R u43 Z3011 43)⟩,⟨⟨Z321,(R Z4897 u127 127),Z321,Z321⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z5850 u126 126),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2276 107),Z7436,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3351⟩,⟨⟨(R u107 Z554 107),(R Z5274 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z6278 u16 16),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,(R u49 Z2526 49),Z3591⟩,⟨⟨(R Z907 u26 26),(R (R Z5507 u86 86) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 Z1930 109),Z6863,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2734,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4020,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,(R Z5578 u87 87),Z990,Z990⟩,⟨Z1996,Z6933,Z1996,Z1996⟩,Z2810⟩,⟨⟨Z176,Z4712,Z176,Z176⟩,⟨Z1161,(R Z5775 u96 96),Z1161,Z1161⟩,⟨Z2201,(R Z7324 u16 16),Z2201,Z2201⟩,(R Z3103 u128 128)⟩,⟨⟨Z380,(R (R Z5011 u93 93) u127 127),Z380,Z380⟩,⟨Z1412,Z5972,Z1412,Z1412⟩,(R u45 Z2330 45),Z3415⟩,⟨⟨(R u45 Z638 45),(R Z5335 u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1775,Z6476,Z1775,Z1775⟩,(R u49 Z2579 49),Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4244,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1017,(R Z5700 u126 126),Z1017,Z1017⟩,⟨Z2051,(R Z7057 u16 16),Z2051,Z2051⟩,Z2873⟩,⟨⟨(R u65 Z225 65),(R Z4805 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1217,(R Z5800 u126 126),Z1217,Z1217⟩,⟨(R u107 Z2229 107),(R Z7343 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z429,(R Z5050 u127 127),Z429,Z429⟩,⟨(R u90 Z1454 90),(R Z6108 u16 16),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3493⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5429 u86 86) u87 87) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1849,(R Z6748 u16 16),Z1849,Z1849⟩,Z2651,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4572 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,(R Z5726 u93 93),Z1034,Z1034⟩,⟨Z2077,(R Z7181 u16 16),Z2077,Z2077⟩,Z2952⟩,⟨⟨(R u78 Z284 78),(R Z4864 u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1306 u93 93),(R Z5831 u127 127),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2247 43),(R Z7381 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3319⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5248 u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1581,(R Z6238 u16 16),Z1581,Z1581⟩,(R u113 Z2507 113),Z3542⟩,⟨⟨(R u78 Z818 78),(R (R Z5480 u86 86) u127 127),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1883,Z6806,Z1883,Z1883⟩,(R u49 Z2682 49),Z3793⟩⟩,⟨⟨⟨Z148,Z4636,Z148,Z148⟩,⟨Z1101,(R (R Z5759 u96 96) u126 126),Z1101,Z1101⟩,⟨Z2095,(R Z7303 u16 16),Z2095,Z2095⟩,(R u107 Z3033 107)⟩,⟨⟨Z335,(R Z4901 u126 126),Z335,Z335⟩,⟨Z1362,(R Z5856 u127 127),Z1362,Z1362⟩,⟨(R u45 Z2300 45),Z7523,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3357⟩,⟨⟨Z565,(R Z5284 u127 127),Z565,Z565⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),Z6296,(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,(R u49 Z2530 49),Z3614⟩,⟨⟨(R Z932 u86 86),(R (R (R Z5532 u87 87) u93 93) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1956,Z6872,Z1956,Z1956⟩,Z2753,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R (R Z5585 u87 87) u127 127),Z997,Z997⟩,⟨Z2018,Z6966,Z2018,Z2018⟩,(R u64 Z2842 64)⟩,⟨⟨Z185,(R Z4728 u127 127),Z185,Z185⟩,⟨Z1168,(R Z5779 u96 96),Z1168,Z1168⟩,⟨Z2205,(R Z7328 u16 16),Z2205,Z2205⟩,(R u45 Z3115 45)⟩,⟨⟨Z386,(R Z5016 u96 96),Z386,Z386⟩,⟨Z1421,Z6000,Z1421,Z1421⟩,(R u45 Z2335 45),Z3432⟩,⟨⟨(R u109 Z659 109),(R (R Z5380 u96 96) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,Z6604,Z1781,Z1781⟩,(R u113 Z2604 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4330 u86 86) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,(R Z5705 u126 126),Z1021,Z1021⟩,⟨Z2056,(R Z7066 u16 16),Z2056,Z2056⟩,Z2882⟩,⟨⟨(R u65 Z232 65),(R (R Z4816 u87 87) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1246,(R Z5810 u127 127),Z1246,Z1246⟩,⟨(R u107 Z2235 107),(R Z7349 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z474,(R Z5055 u127 127),Z474,Z474⟩,⟨Z1477,Z6124,Z1477,Z1477⟩,(R Z2457 u16 16),Z3500⟩,⟨⟨Z750,(R (R (R Z5463 u86 86) u93 93) u127 127),Z750,Z750⟩,⟨Z1859,(R Z6766 u16 16),Z1859,Z1859⟩,Z2659,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4582 u96 96) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1045,(R (R Z5745 u93 93) u126 126),Z1045,Z1045⟩,⟨Z2081,(R Z7185 u16 16),Z2081,Z2081⟩,(R Z2971 u26 26)⟩,⟨⟨Z303,(R Z4875 u127 127),Z303,Z303⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5836 u127 127),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z2252 43),(R Z7388 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3323⟩,⟨⟨(R u43 Z522 43),(R Z5265 u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1585,(R Z6246 u16 16),Z1585,Z1585⟩,(R u113 Z2513 113),Z3560⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5490 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,Z6819,Z1887,Z1887⟩,(R u113 Z2712 113),Z3799⟩⟩,⟨⟨⟨Z159,(R Z4672 u127 127),Z159,Z159⟩,⟨Z1108,(R Z5763 u96 96),Z1108,Z1108⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7308 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z350 u87 87),(R Z4935 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1388,(R (R Z5862 u126 126) u127 127),Z1388,Z1388⟩,⟨(R u45 Z2308 45),Z7570,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3378⟩,⟨⟨(R Z590 u16 16),(R Z5305 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6312,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2550 113),Z3620⟩,⟨⟨Z957,(R (R Z5544 u87 87) u96 96),Z957,Z957⟩,⟨Z1966,(R Z6917 u16 16),Z1966,Z1966⟩,Z2757,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z5665 u96 96),Z1002,Z1002⟩,⟨Z2032,Z6995,Z2032,Z2032⟩,(R u64 Z2849 64)⟩,⟨⟨Z190,Z4748,Z190,Z190⟩,⟨Z1202,(R Z5783 u96 96),Z1202,Z1202⟩,⟨(R u43 Z2218 43),(R Z7333 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u64 Z3216 64)⟩,⟨⟨Z392,(R (R Z5020 u96 96) u127 127),Z392,Z392⟩,⟨Z1433,Z6044,Z1433,Z1433⟩,(R u109 (R u78 Z2359 78) 109),Z3460⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z5402 u127 127),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u43 Z1792 43),Z6624,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2617 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4512 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1026,(R (R Z5710 u93 93) u96 96),Z1026,Z1026⟩,⟨Z2061,Z7101,Z2061,Z2061⟩,Z2889⟩,⟨⟨Z247,(R Z4856 u93 93),Z247,Z247⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5814 u126 126),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2239 107),(R Z7356 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3278 64)⟩,⟨⟨(R Z483 u26 26),(R (R Z5220 u86 86) u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1572,Z6156,Z1572,Z1572⟩,(R Z2484 u128 128),Z3517⟩,⟨⟨Z774,(R (R Z5467 u86 86) u96 96),Z774,Z774⟩,⟨Z1869,(R Z6772 u16 16),Z1869,Z1869⟩,Z2674,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4588 u96 96) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z5750 u93 93) u126 126),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2086,(R Z7294 u16 16),Z2086,Z2086⟩,(R u90 Z2988 90)⟩,⟨⟨Z310,(R Z4888 u127 127),Z310,Z310⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z5845 u126 126),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2272 107),Z7408,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3327⟩,⟨⟨(R u107 Z545 107),(R Z5270 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1589,(R Z6264 u16 16),Z1589,Z1589⟩,Z2522,Z3575⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5502 u86 86) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),Z6826,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113),Z3813⟩⟩,⟨⟨⟨Z163,(R Z4701 u126 126),Z163,Z163⟩,⟨Z1149,(R (R Z5767 u96 96) u127 127),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3080⟩,⟨⟨Z356,(R (R Z4956 u86 86) u96 96),Z356,Z356⟩,⟨Z1395,(R Z5867 u127 127),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z7589,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3392⟩,⟨⟨Z613,(R Z5310 u126 126),Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6372,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2554 113),Z3637⟩,⟨⟨Z962,(R (R (R Z5549 u87 87) u96 96) u126 126),Z962,Z962⟩,⟨Z1982,(R Z6921 u16 16),Z1982,Z1982⟩,(R (R Z2784 u86 86) u126 126),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R Z5567 u87 87),Z986,Z986⟩,⟨Z1993,(R Z6927 u16 16),Z1993,Z1993⟩,Z2797⟩,⟨⟨Z172,(R Z4706 u127 127),Z172,Z172⟩,⟨Z1155,(R (R Z5772 u96 96) u126 126),Z1155,Z1155⟩,⟨Z2177,(R Z7320 u16 16),Z2177,Z2177⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z377 u16 16),(R (R Z4965 u86 86) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1409,(R (R Z5872 u126 126) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z7743,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3401⟩,⟨⟨(R u45 Z633 45),(R Z5324 u86 86),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1755,Z6462,Z1755,Z1755⟩,Z2575,Z3653⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4216 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1008,(R Z5686 u127 127),Z1008,Z1008⟩,⟨Z2048,(R Z7054 u16 16),Z2048,Z2048⟩,Z2867⟩,⟨⟨(R u1 Z200 1),(R Z4782 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1212,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1212,Z1212⟩,⟨(R u107 Z2226 107),(R Z7339 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3267 64)⟩,⟨⟨Z402,(R Z5041 u127 127),Z402,Z402⟩,⟨Z1448,Z6070,Z1448,Z1448⟩,(R u45 (R u43 Z2393 43) 45),Z3467⟩,⟨⟨(R u78 Z719 78),(R (R (R Z5421 u86 86) u87 87) u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u107 Z1828 107),Z6727,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2648,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4560 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1031,Z1031⟩,⟨Z2068,(R Z7176 u16 16),Z2068,Z2068⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z273 u14 14),(R Z4861 u96 96),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1279 u26 26),(R Z5826 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2244 43),(R Z7377 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u78 Z496 78),(R Z5230 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1578,(R Z6234 u16 16),Z1578,Z1578⟩,(R u49 Z2496 49),Z3528⟩,⟨⟨(R u78 Z807 78),(R (R (R Z5472 u86 86) u96 96) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1879,Z6780,Z1879,Z1879⟩,Z2679,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4616 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R Z5756 u96 96),Z1096,Z1096⟩,⟨Z2092,(R Z7300 u16 16),Z2092,Z2092⟩,(R u43 Z3015 43)⟩,⟨⟨Z323,Z4898,Z323,Z323⟩,⟨(R u90 Z1357 90),(R Z5851 u127 127),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2277 107),Z7445,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3352⟩,⟨⟨(R u107 Z556 107),(R (R Z5275 u96 96) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),(R Z6280 u16 16),(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1620 u87 87) u93 93) u96 96) u127 127)⟩,(R u49 Z2527 49),Z3594⟩,⟨⟨(R Z908 u26 26),(R (R (R Z5508 u86 86) u126 126) u127 127),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1943,Z6869,Z1943,Z1943⟩,Z2748,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4032,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z991,(R (R Z5579 u87 87) u126 126),Z991,Z991⟩,⟨Z2003,Z6934,Z2003,Z2003⟩,Z2816⟩,⟨⟨Z178,(R Z4716 u126 126),Z178,Z178⟩,⟨Z1162,(R Z5776 u96 96),Z1162,Z1162⟩,⟨Z2202,(R Z7325 u16 16),Z2202,Z2202⟩,(R Z3104 u128 128)⟩,⟨⟨Z382,(R Z5012 u96 96),Z382,Z382⟩,⟨Z1413,Z5976,Z1413,Z1413⟩,(R u45 Z2331 45),Z3417⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5360,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1778,Z6480,Z1778,Z1778⟩,(R u49 Z2588 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4248 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R Z5701 u127 127),Z1018,Z1018⟩,⟨Z2052,(R Z7058 u16 16),Z2052,Z2052⟩,Z2876⟩,⟨⟨(R u65 Z226 65),(R Z4809 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1218,(R Z5801 u127 127),Z1218,Z1218⟩,⟨(R u107 Z2230 107),(R Z7346 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z455,(R Z5052 u126 126),Z455,Z455⟩,⟨(R u90 Z1455 90),Z6112,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u109 (R u107 Z2419 107) 109),Z3495⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5430 u86 86) u87 87) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1850,Z6758,Z1850,Z1850⟩,Z2652,Z3721⟩⟩,⟨⟨⟨Z87,(R Z4576 u96 96),Z87,Z87⟩,⟨Z1037,(R (R Z5737 u93 93) u127 127),Z1037,Z1037⟩,⟨Z2078,(R Z7182 u16 16),Z2078,Z2078⟩,Z2958⟩,⟨⟨(R u78 Z288 78),(R Z4865 u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5833 u126 126),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u43 Z2249 43),(R Z7383 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3320⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5257 u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1582,(R Z6240 u16 16),Z1582,Z1582⟩,(R u113 Z2508 113),Z3553⟩,⟨⟨(R Z828 u96 96),(R Z5484 u86 86),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1884,Z6810,Z1884,Z1884⟩,(R u49 Z2688 49),Z3794⟩⟩,⟨⟨⟨Z150,Z4640,Z150,Z150⟩,⟨Z1102,(R (R Z5760 u96 96) u127 127),Z1102,Z1102⟩,⟨Z2097,(R Z7304 u16 16),Z2097,Z2097⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z347 u87 87),(R Z4902 u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1365,(R Z5858 u126 126),Z1365,Z1365⟩,⟨(R u45 Z2301 45),Z7539,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3359⟩,⟨⟨Z579,(R Z5290 u126 126),Z579,Z579⟩,⟨(R u64 Z1632 64),Z6300,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u49 Z2531 49),Z3615⟩,⟨⟨Z936,(R (R Z5537 u87 87) u93 93),Z936,Z936⟩,⟨Z1962,Z6888,Z1962,Z1962⟩,Z2754,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R (R (R Z5586 u87 87) u126 126) u127 127),Z998,Z998⟩,⟨Z2020,Z6967,Z2020,Z2020⟩,Z2843⟩,⟨⟨Z186,(R (R Z4730 u126 126) u127 127),Z186,Z186⟩,⟨Z1169,(R Z5780 u96 96),Z1169,Z1169⟩,⟨Z2206,(R Z7329 u16 16),Z2206,Z2206⟩,(R u45 Z3121 45)⟩,⟨⟨Z387,(R Z5017 u96 96),Z387,Z387⟩,⟨Z1423,Z6006,Z1423,Z1423⟩,(R u45 Z2337 45),Z3434⟩,⟨⟨(R u78 Z699 78),(R (R Z5381 u96 96) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1782,Z6608,Z1782,Z1782⟩,(R u113 Z2605 113),Z3683⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4331 u86 86) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,(R (R Z5707 u126 126) u127 127),Z1022,Z1022⟩,⟨Z2058,Z7069,Z2058,Z2058⟩,Z2885⟩,⟨⟨(R u65 Z237 65),(R Z4823 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),Z5811,(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2236 107),(R Z7350 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5056 u126 126) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1487 u30 30),Z6132,(R Z1487 u30 30),(R Z1487 u30 30)⟩,Z2479,Z3501⟩,⟨⟨Z758,(R (R Z5464 u86 86) u96 96),Z758,Z758⟩,⟨Z1862,(R Z6767 u16 16),Z1862,Z1862⟩,Z2671,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4583 u96 96) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1051,(R (R Z5746 u93 93) u127 127),Z1051,Z1051⟩,⟨Z2082,(R Z7186 u16 16),Z2082,Z2082⟩,(R Z2972 u26 26)⟩,⟨⟨Z306,(R Z4881 u126 126),Z306,Z306⟩,⟨(R u90 Z1342 90),(R (R Z5837 u126 126) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2269 107),(R Z7390 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3324⟩,⟨⟨(R u43 Z531 43),(R (R Z5267 u93 93) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1586,(R Z6248 u16 16),Z1586,Z1586⟩,(R u113 Z2516 113),Z3561⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5492 u86 86) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1888,Z6823,Z1888,Z1888⟩,(R u113 Z2713 113),Z3800⟩⟩,⟨⟨⟨Z160,Z4684,Z160,Z160⟩,⟨Z1111,(R Z5764 u96 96),Z1111,Z1111⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7309 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z351 u87 87),(R Z4936 u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1390,(R Z5864 u126 126),Z1390,Z1390⟩,⟨(R u45 Z2310 45),Z7572,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3380⟩,⟨⟨Z593,(R Z5306 u127 127),Z593,Z593⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6320,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2551 113),Z3632⟩,⟨⟨Z958,(R (R Z5546 u87 87) u96 96),Z958,Z958⟩,⟨Z1967,(R Z6918 u16 16),Z1967,Z1967⟩,Z2763,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R Z5667 u96 96),Z1003,Z1003⟩,⟨Z2043,Z7016,Z2043,Z2043⟩,(R u64 Z2851 64)⟩,⟨⟨Z192,(R Z4749 u126 126),Z192,Z192⟩,⟨Z1203,(R (R Z5784 u96 96) u126 126),Z1203,Z1203⟩,⟨(R u43 Z2222 43),(R Z7335 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 Z3220 64)⟩,⟨⟨Z395,(R Z5027 u126 126),Z395,Z395⟩,⟨(R Z1437 u26 26),Z6052,(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u109 Z2360 109),Z3462⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z5405,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u43 Z1793 43),(R Z6715 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2626,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4516 u93 93) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R (R Z5711 u93 93) u96 96),Z1027,Z1027⟩,⟨Z2062,Z7103,Z2062,Z2062⟩,(R Z2891 u128 128)⟩,⟨⟨Z263,(R (R Z4857 u93 93) u126 126),Z263,Z263⟩,⟨Z1254,(R Z5815 u127 127),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z7357 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 Z3279 64)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5221 u86 86) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1573,(R Z6170 u16 16),Z1573,Z1573⟩,(R Z2485 u128 128),Z3519⟩,⟨⟨Z775,(R (R Z5468 u86 86) u96 96),Z775,Z775⟩,⟨Z1873,(R Z6773 u16 16),Z1873,Z1873⟩,Z2675,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4592,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R Z5751 u93 93) u127 127),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2087,(R Z7295 u16 16),Z2087,Z2087⟩,(R Z2993 u126 126)⟩,⟨⟨Z315,(R Z4892 u126 126),Z315,Z315⟩,⟨(R u90 Z1348 90),(R Z5846 u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2273 107),Z7411,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3328⟩,⟨⟨(R u107 Z547 107),(R Z5271 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1590,(R Z6266 u16 16),Z1590,Z1590⟩,(R u49 Z2523 49),Z3581⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5504 u86 86) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1899 45),Z6833,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2720 113),Z3816⟩⟩,⟨⟨⟨Z164,(R Z4702 u126 126),Z164,Z164⟩,⟨Z1150,(R Z5768 u96 96),Z1150,Z1150⟩,⟨Z2155,(R Z7315 u16 16),Z2155,Z2155⟩,Z3087⟩,⟨⟨Z357,(R Z4957 u86 86),Z357,Z357⟩,⟨Z1397,(R (R Z5868 u126 126) u127 127),Z1397,Z1397⟩,⟨(R u109 Z2314 109),Z7614,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3393⟩,⟨⟨Z614,(R Z5311 u127 127),Z614,Z614⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6404,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2555 113),Z3639⟩,⟨⟨Z971,(R (R (R Z5550 u87 87) u96 96) u127 127),Z971,Z971⟩,⟨Z1988,(R Z6922 u16 16),Z1988,Z1988⟩,(R (R Z2785 u86 86) u126 126),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z988 u87 87),(R (R Z5571 u87 87) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1994,(R Z6928 u16 16),Z1994,Z1994⟩,Z2807⟩,⟨⟨Z173,(R Z4707 u127 127),Z173,Z173⟩,⟨Z1159,(R (R Z5773 u96 96) u127 127),Z1159,Z1159⟩,⟨Z2178,(R Z7321 u16 16),Z2178,Z2178⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z378 u16 16),(R Z5000 u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1410,Z5960,Z1410,Z1410⟩,(R u109 Z2326 109),Z3412⟩,⟨⟨(R u45 Z634 45),(R (R Z5325 u86 86) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1756,Z6464,Z1756,Z1756⟩,(R u49 Z2576 49),Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4224,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R Z5691 u126 126),Z1009,Z1009⟩,⟨Z2049,(R Z7055 u16 16),Z2049,Z2049⟩,Z2869⟩,⟨⟨(R u1 Z206 1),(R Z4783 u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1213,(R Z5794 u126 126),Z1213,Z1213⟩,⟨(R u107 Z2227 107),(R Z7340 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3268 64)⟩,⟨⟨Z406,(R Z5045 u126 126),Z406,Z406⟩,⟨Z1449,Z6072,Z1449,Z1449⟩,(R u45 (R u43 Z2394 43) 45),Z3488⟩,⟨⟨Z724,(R (R Z5423 u86 86) u87 87),Z724,Z724⟩,⟨Z1837,Z6735,Z1837,Z1837⟩,Z2649,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4564 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R (R (R Z5716 u93 93) u96 96) u127 127),Z1032,Z1032⟩,⟨Z2070,(R Z7177 u16 16),Z2070,Z2070⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z275 78),(R Z4862 u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1280,(R Z5827 u127 127),Z1280,Z1280⟩,⟨(R u43 Z2245 43),(R Z7378 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3317⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5234 u87 87) u127 127),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1579,(R Z6235 u16 16),Z1579,Z1579⟩,(R u49 Z2505 49),Z3533⟩,⟨⟨(R u78 Z814 78),(R Z5477 u86 86),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1880,Z6787,Z1880,Z1880⟩,Z2680,Z3769⟩⟩,⟨⟨⟨Z141,(R Z4620 u127 127),Z141,Z141⟩,⟨Z1098,(R Z5757 u96 96),Z1098,Z1098⟩,⟨Z2093,(R Z7301 u16 16),Z2093,Z2093⟩,(R u43 Z3018 43)⟩,⟨⟨Z328,(R Z4899 u126 126),Z328,Z328⟩,⟨Z1360,(R (R Z5852 u126 126) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2278 107),Z7493,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3353⟩,⟨⟨(R u107 Z557 107),(R (R Z5276 u96 96) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),(R Z6286 u16 16),(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,(R u49 Z2528 49),Z3595⟩,⟨⟨(R u90 Z923 90),(R (R Z5521 u87 87) u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1949,Z6870,Z1949,Z1949⟩,Z2749,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R (R Z5580 u87 87) u127 127),Z992,Z992⟩,⟨Z2006,Z6942,Z2006,Z2006⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨Z179,(R Z4720 u127 127),Z179,Z179⟩,⟨Z1164,(R (R Z5777 u96 96) u126 126),Z1164,Z1164⟩,⟨Z2203,(R Z7326 u16 16),Z2203,Z2203⟩,Z3105⟩,⟨⟨Z384,(R Z5013 u96 96),Z384,Z384⟩,⟨Z1418,Z5982,Z1418,Z1418⟩,(R u45 Z2332 45),Z3418⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5375 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1779,Z6504,Z1779,Z1779⟩,(R u113 Z2602 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4252 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,(R Z5703 u126 126),Z1019,Z1019⟩,⟨Z2053,(R Z7062 u16 16),Z2053,Z2053⟩,Z2878⟩,⟨⟨(R u65 Z227 65),(R (R Z4811 u86 86) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1220,(R Z5805 u126 126),Z1220,Z1220⟩,⟨(R u107 Z2233 107),(R Z7347 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3272 64)⟩,⟨⟨Z459,(R Z5053 u127 127),Z459,Z459⟩,⟨Z1459,Z6116,Z1459,Z1459⟩,(R u109 (R u107 Z2421 107) 109),Z3496⟩,⟨⟨(R Z748 u16 16),(R (R Z5444 u86 86) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1853,(R Z6764 u16 16),Z1853,Z1853⟩,Z2653,Z3724⟩⟩,⟨⟨⟨Z88,(R Z4580 u96 96),Z88,Z88⟩,⟨Z1041,(R (R Z5741 u93 93) u126 126),Z1041,Z1041⟩,⟨Z2079,(R Z7183 u16 16),Z2079,Z2079⟩,(R Z2968 u26 26)⟩,⟨⟨(R Z296 u86 86),(R (R Z4866 u96 96) u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5834 u127 127),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z2250 43),(R Z7384 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3321⟩,⟨⟨Z512,(R (R Z5258 u93 93) u96 96),Z512,Z512⟩,⟨Z1583,(R Z6242 u16 16),Z1583,Z1583⟩,(R u113 Z2510 113),Z3555⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5486 u86 86) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,Z6812,Z1885,Z1885⟩,(R u49 Z2694 49),Z3795⟩⟩,⟨⟨⟨Z156,(R Z4648 u127 127),Z156,Z156⟩,⟨Z1105,(R Z5761 u96 96),Z1105,Z1105⟩,⟨Z2101,(R Z7305 u16 16),Z2101,Z2101⟩,(R u107 Z3045 107)⟩,⟨⟨Z348,(R (R Z4903 u126 126) u127 127),Z348,Z348⟩,⟨Z1383,(R Z5859 u127 127),Z1383,Z1383⟩,⟨(R u45 Z2305 45),Z7549,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3373⟩,⟨⟨(R Z587 u16 16),(R Z5291 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u64 Z1634 64),Z6302,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u49 Z2532 49),Z3616⟩,⟨⟨Z941,(R (R (R Z5540 u87 87) u93 93) u126 126),Z941,Z941⟩,⟨Z1964,(R Z6901 u16 16),Z1964,Z1964⟩,Z2755,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4084 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R (R Z5653 u93 93) u96 96),Z999,Z999⟩,⟨Z2021,Z6978,Z2021,Z2021⟩,Z2844⟩,⟨⟨Z188,(R (R Z4732 u126 126) u127 127),Z188,Z188⟩,⟨Z1172,(R (R Z5781 u96 96) u126 126),Z1172,Z1172⟩,⟨(R u43 Z2214 43),(R Z7330 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R (R Z3153 u93 93) u126 126) u127 127)⟩,⟨⟨Z389,(R Z5018 u96 96),Z389,Z389⟩,⟨Z1430,Z6008,Z1430,Z1430⟩,(R u109 Z2356 109),Z3436⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z5382,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1784,Z6612,Z1784,Z1784⟩,(R u113 Z2614 113),Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4332 u86 86) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,(R (R Z5708 u93 93) u96 96),Z1024,Z1024⟩,⟨Z2059,Z7092,Z2059,Z2059⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z239 65),(R (R Z4824 u87 87) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z5812 u126 126),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2237 107),(R Z7351 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z481 u14 14),(R (R Z5211 u86 86) u93 93),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1488 u30 30),Z6140,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R Z2482 u128 128),Z3505⟩,⟨⟨Z772,(R (R Z5465 u86 86) u96 96),Z772,Z772⟩,⟨Z1863,(R Z6768 u16 16),Z1863,Z1863⟩,Z2672,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4584 u96 96) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,(R (R Z5748 u93 93) u126 126),Z1065,Z1065⟩,⟨Z2083,Z7219,Z2083,Z2083⟩,(R u90 Z2976 90)⟩,⟨⟨Z308,(R Z4882 u127 127),Z308,Z308⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5841 u126 126),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2270 107),(R Z7392 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3325⟩,⟨⟨(R u43 Z532 43),(R Z5268 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1587,(R Z6250 u16 16),Z1587,Z1587⟩,(R u113 Z2518 113),Z3572⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5493 u86 86) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1889,Z6824,Z1889,Z1889⟩,(R u113 Z2714 113),Z3810⟩⟩,⟨⟨⟨Z161,Z4696,Z161,Z161⟩,⟨Z1114,(R Z5765 u96 96),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3067⟩,⟨⟨Z353,Z4943,Z353,Z353⟩,⟨Z1391,(R Z5865 u127 127),Z1391,Z1391⟩,⟨(R u45 Z2311 45),Z7574,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3388⟩,⟨⟨Z608,(R Z5308 u126 126),Z608,Z608⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6336,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2552 113),Z3633⟩,⟨⟨Z959,(R (R Z5547 u87 87) u96 96),Z959,Z959⟩,⟨Z1969,(R Z6919 u16 16),Z1969,Z1969⟩,Z2772,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4115 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R Z5668 u96 96),Z1004,Z1004⟩,⟨Z2044,Z7018,Z2044,Z2044⟩,Z2852⟩,⟨⟨Z193,(R Z4750 u127 127),Z193,Z193⟩,⟨Z1204,(R (R Z5785 u96 96) u127 127),Z1204,Z1204⟩,⟨(R u43 Z2223 43),(R Z7336 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3237⟩,⟨⟨Z396,(R Z5034 u126 126),Z396,Z396⟩,⟨(R u90 Z1441 90),Z6054,(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u109 (R u78 Z2362 78) 109),Z3463⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z5410 u126 126),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u43 Z1804 43),Z6716,(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2628,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4548 u93 93) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,(R (R Z5712 u93 93) u96 96),Z1028,Z1028⟩,⟨Z2064,(R Z7173 u16 16),Z2064,Z2064⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z268 u14 14),(R (R Z4858 u93 93) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1270,(R (R Z5816 u126 126) u127 127),Z1270,Z1270⟩,⟨(R u107 Z2241 107),(R Z7358 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 Z3280 64)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5223 u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1574,(R Z6172 u16 16),Z1574,Z1574⟩,(R Z2486 u128 128),Z3521⟩,⟨⟨Z776,(R (R Z5469 u86 86) u96 96),Z776,Z776⟩,⟨Z1875,(R Z6774 u16 16),Z1875,Z1875⟩,Z2676,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4604,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5752 u93 93) u126 126) u127 127),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2089,(R Z7296 u16 16),Z2089,Z2089⟩,Z2999⟩,⟨⟨Z318,(R Z4893 u127 127),Z318,Z318⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5848 u126 126),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2274 107),Z7419,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3337⟩,⟨⟨(R u107 Z548 107),(R Z5272 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1591,(R Z6268 u16 16),Z1591,Z1591⟩,(R u49 Z2524 49),Z3585⟩,⟨⟨Z883,(R (R Z5505 u86 86) u127 127),Z883,Z883⟩,⟨(R u109 Z1918 109),Z6842,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113),Z3817⟩⟩,⟨⟨⟨Z165,(R Z4703 u126 126),Z165,Z165⟩,⟨Z1151,(R Z5769 u96 96),Z1151,Z1151⟩,⟨Z2170,(R Z7316 u16 16),Z2170,Z2170⟩,Z3093⟩,⟨⟨Z359,(R Z4959 u86 86),Z359,Z359⟩,⟨Z1398,(R Z5869 u126 126),Z1398,Z1398⟩,⟨(R u109 Z2315 109),Z7635,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3394⟩,⟨⟨Z615,(R (R Z5312 u126 126) u127 127),Z615,Z615⟩,⟨Z1731,Z6420,Z1731,Z1731⟩,(R u113 Z2556 113),Z3641⟩,⟨⟨(R Z983 u87 87),(R Z5551 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1990,(R Z6924 u16 16),Z1990,Z1990⟩,(R (R Z2786 u86 86) u126 126),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4012 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,(R Z5572 u87 87),Z989,Z989⟩,⟨Z1995,(R Z6930 u16 16),Z1995,Z1995⟩,Z2808⟩,⟨⟨Z175,(R Z4708 u127 127),Z175,Z175⟩,⟨Z1160,(R Z5774 u96 96),Z1160,Z1160⟩,⟨Z2195,(R Z7322 u16 16),Z2195,Z2195⟩,Z3102⟩,⟨⟨(R Z379 u16 16),(R (R Z5002 u93 93) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1411,(R Z5968 u16 16),Z1411,Z1411⟩,(R u109 Z2328 109),Z3413⟩,⟨⟨(R u45 Z637 45),(R (R Z5326 u86 86) u127 127),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1768,Z6474,Z1768,Z1768⟩,(R u49 Z2577 49),Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,(R Z5692 u127 127),Z1016,Z1016⟩,⟨Z2050,(R Z7056 u16 16),Z2050,Z2050⟩,Z2870⟩,⟨⟨(R u65 Z221 65),(R (R Z4803 u86 86) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,(R Z5795 u127 127),Z1215,Z1215⟩,⟨(R u107 Z2228 107),(R Z7341 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u1 Z414 1),(R Z5049 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1453 90),Z6088,(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3491⟩,⟨⟨Z741,(R (R Z5428 u86 86) u87 87),Z741,Z741⟩,⟨Z1841,Z6742,Z1841,Z1841⟩,Z2650,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4570 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1033,(R (R Z5724 u93 93) u127 127),Z1033,Z1033⟩,⟨Z2072,(R Z7178 u16 16),Z2072,Z2072⟩,Z2946⟩,⟨⟨Z277,(R Z4863 u96 96),Z277,Z277⟩,⟨(R u90 Z1283 90),(R Z5830 u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2246 43),(R Z7379 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3318⟩,⟨⟨(R u78 Z498 78),(R Z5247 u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1580,(R Z6236 u16 16),Z1580,Z1580⟩,(R u113 Z2506 113),Z3540⟩,⟨⟨(R u78 Z816 78),(R (R Z5479 u86 86) u126 126),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1882,Z6800,Z1882,Z1882⟩,Z2681,Z3773⟩⟩,⟨⟨⟨Z146,Z4632,Z146,Z146⟩,⟨Z1099,(R Z5758 u96 96),Z1099,Z1099⟩,⟨Z2094,(R Z7302 u16 16),Z2094,Z2094⟩,(R u43 Z3019 43)⟩,⟨⟨Z331,(R Z4900 u127 127),Z331,Z331⟩,⟨Z1361,(R Z5855 u126 126),Z1361,Z1361⟩,⟨(R u45 Z2299 45),Z7504,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3355⟩,⟨⟨(R u107 Z558 107),(R Z5283 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R Z6288 u16 16),(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1622 u87 87) u93 93) u96 96) u127 127)⟩,(R u49 Z2529 49),Z3613⟩,⟨⟨(R u90 Z924 90),(R (R Z5522 u87 87) u96 96),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1955,Z6871,Z1955,Z1955⟩,Z2750,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R (R Z5584 u87 87) u126 126),Z995,Z995⟩,⟨Z2017,Z6959,Z2017,Z2017⟩,Z2840⟩,⟨⟨Z184,(R Z4724 u126 126),Z184,Z184⟩,⟨Z1167,(R (R Z5778 u96 96) u127 127),Z1167,Z1167⟩,⟨Z2204,(R Z7327 u16 16),Z2204,Z2204⟩,(R u45 Z3108 45)⟩,⟨⟨Z385,(R Z5014 u96 96),Z385,Z385⟩,⟨Z1419,Z5984,Z1419,Z1419⟩,(R u45 Z2334 45),Z3420⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5377 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1780,Z6540,Z1780,Z1780⟩,(R u113 Z2603 113),Z3679⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4329 u86 86) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1020,(R Z5704 u127 127),Z1020,Z1020⟩,⟨Z2055,(R Z7064 u16 16),Z2055,Z2055⟩,Z2879⟩,⟨⟨(R u65 Z231 65),(R (R Z4812 u86 86) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1221,(R Z5809 u126 126),Z1221,Z1221⟩,⟨(R u107 Z2234 107),(R Z7348 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3273 64)⟩,⟨⟨Z463,(R Z5054 u126 126),Z463,Z463⟩,⟨(R Z1464 u96 96),Z6120,(R Z1464 u96 96),(R Z1464 u96 96)⟩,Z2435,Z3498⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5454 u86 86) u93 93) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,(R Z6765 u16 16),Z1856,Z1856⟩,Z2654,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4581 u96 96) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1044,(R (R Z5742 u93 93) u127 127),Z1044,Z1044⟩,⟨Z2080,(R Z7184 u16 16),Z2080,Z2080⟩,(R Z2970 u26 26)⟩,⟨⟨Z300,(R (R Z4867 u96 96) u127 127),Z300,Z300⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5835 u126 126),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u43 Z2251 43),(R Z7386 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3322⟩,⟨⟨(R u43 Z519 43),(R Z5264 u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1584,(R Z6244 u16 16),Z1584,Z1584⟩,(R u113 Z2511 113),Z3557⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5487 u86 86) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,Z6814,Z1886,Z1886⟩,(R u113 Z2708 113),Z3797⟩⟩,⟨⟨⟨Z158,(R Z4668 u126 126),Z158,Z158⟩,⟨Z1107,(R Z5762 u96 96),Z1107,Z1107⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3052⟩,⟨⟨(R Z349 u87 87),(R Z4927 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1385,(R Z5861 u127 127),Z1385,Z1385⟩,⟨(R u45 Z2306 45),Z7568,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3375⟩,⟨⟨(R Z588 u16 16),(R Z5301 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u64 Z1643 64),Z6304,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u113 Z2549 113),Z3618⟩,⟨⟨Z956,(R (R (R Z5541 u87 87) u93 93) u127 127),Z956,Z956⟩,⟨Z1965,Z6904,Z1965,Z1965⟩,Z2756,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4107,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R (R Z5662 u93 93) u127 127),Z1001,Z1001⟩,⟨Z2022,Z6984,Z2022,Z2022⟩,(R u64 Z2845 64)⟩,⟨⟨Z189,(R Z4741 u96 96),Z189,Z189⟩,⟨Z1201,(R (R Z5782 u96 96) u127 127),Z1201,Z1201⟩,⟨(R u43 Z2216 43),(R Z7332 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3169 64)⟩,⟨⟨Z391,(R (R Z5019 u96 96) u126 126),Z391,Z391⟩,⟨Z1432,Z6032,Z1432,Z1432⟩,(R u109 Z2357 109),Z3439⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z5395 u126 126),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u43 Z1789 43),Z6616,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4404 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5709 u93 93) u96 96),Z1025,Z1025⟩,⟨Z2060,Z7095,Z2060,Z2060⟩,(R Z2888 u128 128)⟩,⟨⟨Z244,(R (R Z4849 u93 93) u96 96),Z244,Z244⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R Z5813 u127 127),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2238 107),(R Z7355 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3277 64)⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z5212 u86 86) u96 96),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R Z1490 u30 30),Z6152,(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2483,Z3506⟩,⟨⟨Z773,(R (R Z5466 u86 86) u96 96),Z773,Z773⟩,⟨Z1866,(R Z6769 u16 16),Z1866,Z1866⟩,Z2673,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4586 u96 96) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1068,(R (R Z5749 u93 93) u127 127),Z1068,Z1068⟩,⟨Z2085,(R Z7293 u16 16),Z2085,Z2085⟩,(R u90 Z2987 90)⟩,⟨⟨Z309,(R Z4887 u126 126),Z309,Z309⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z5842 u127 127),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2271 107),(R Z7393 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3326⟩,⟨⟨(R u107 Z542 107),(R Z5269 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1588,(R Z6252 u16 16),Z1588,Z1588⟩,(R u113 Z2521 113),Z3574⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5501 u86 86) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1890,Z6825,Z1890,Z1890⟩,(R u113 Z2718 113),Z3811⟩⟩,⟨⟨⟨Z162,Z4700,Z162,Z162⟩,⟨(R Z1119 u30 30),(R (R Z5766 u96 96) u126 126),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7313 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3070 64)⟩,⟨⟨Z354,(R Z4950 u126 126),Z354,Z354⟩,⟨Z1394,(R Z5866 u126 126),Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z7580,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3390⟩,⟨⟨Z612,(R Z5309 u127 127),Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6356,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2553 113),Z3635⟩,⟨⟨Z960,(R (R Z5548 u87 87) u96 96),Z960,Z960⟩,⟨Z1976,(R Z6920 u16 16),Z1976,Z1976⟩,(R (R Z2782 u86 86) u126 126),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4116 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R (R Z5670 u96 96) u126 126),Z1005,Z1005⟩,⟨Z2046,(R Z7037 u16 16),Z2046,Z2046⟩,Z2853⟩,⟨⟨Z194,(R Z4774 u96 96),Z194,Z194⟩,⟨Z1209,(R (R Z5786 u96 96) u126 126),Z1209,Z1209⟩,⟨(R u43 Z2224 43),(R Z7337 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3265 64)⟩,⟨⟨Z398,(R Z5035 u127 127),Z398,Z398⟩,⟨(R u90 Z1442 90),Z6056,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 (R u78 Z2364 78) 109),Z3464⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z5411 u127 127),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1807,Z6718,Z1807,Z1807⟩,Z2636,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4552 u93 93) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,(R (R Z5713 u93 93) u96 96),Z1029,Z1029⟩,⟨Z2065,(R Z7174 u16 16),Z2065,Z2065⟩,Z2893⟩,⟨⟨(R Z269 u14 14),(R Z4859 u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1275 u26 26),(R Z5821 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2242,(R Z7360 u16 16),Z2242,Z2242⟩,(R u64 Z3282 64)⟩,⟨⟨(R u78 Z486 78),(R (R Z5224 u87 87) u93 93),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1575,Z6204,Z1575,Z1575⟩,(R u49 Z2490 49),Z3524⟩,⟨⟨(R u78 Z804 78),(R (R Z5470 u86 86) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1876,(R Z6775 u16 16),Z1876,Z1876⟩,Z2677,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4608,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5753 u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2090,(R Z7297 u16 16),Z2090,Z2090⟩,(R u43 Z3002 43)⟩,⟨⟨Z320,(R Z4896 u126 126),Z320,Z320⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5849 u127 127),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2275 107),Z7430,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3339⟩,⟨⟨(R u107 Z551 107),(R Z5273 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1592,(R Z6276 u16 16),Z1592,Z1592⟩,(R u49 Z2525 49),Z3589⟩,⟨⟨Z906,(R (R Z5506 u86 86) u126 126),Z906,Z906⟩,⟨(R u109 Z1925 109),Z6857,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2726 113),Z3818⟩⟩,⟨⟨⟨Z166,(R Z4704 u126 126),Z166,Z166⟩,⟨Z1152,(R Z5770 u96 96),Z1152,Z1152⟩,⟨Z2175,(R Z7317 u16 16),Z2175,Z2175⟩,Z3098⟩,⟨⟨Z360,(R Z4962 u86 86),Z360,Z360⟩,⟨Z1407,(R Z5870 u127 127),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z7644,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3395⟩,⟨⟨Z616,(R (R Z5317 u86 86) u96 96),Z616,Z616⟩,⟨Z1742,Z6454,Z1742,Z1742⟩,(R u113 Z2557 113),Z3649⟩,⟨⟨(R Z984 u87 87),(R Z5554 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1991,(R Z6925 u16 16),Z1991,Z1991⟩,Z2787,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18570 ok18570)
