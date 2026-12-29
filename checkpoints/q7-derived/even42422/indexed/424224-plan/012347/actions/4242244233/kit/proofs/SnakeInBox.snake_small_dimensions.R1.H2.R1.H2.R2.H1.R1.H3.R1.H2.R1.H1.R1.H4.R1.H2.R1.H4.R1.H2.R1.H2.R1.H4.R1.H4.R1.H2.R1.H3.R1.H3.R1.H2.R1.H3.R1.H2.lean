import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s35979 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 13424763366416) (lf 8314801699702804) (lf 5639)) (node (lf 23800924809) (lf 6767375974161424) (lf 23800924809) (lf 23800924809)) (node (lf 20746823) (lf 17343110479900) (lf 20746823) (lf 20746823)) (node (lf 62758575) (lf 17066620917812) (lf 62758575) (lf 62758575))) (node (node (lf 53287563) (lf 13424767036446) (lf 12117459623978) (lf 53287563)) (node (lf 6589012497) (lf 11840162641944) (lf 6589012497) (lf 6589012497)) (node (lf 10892384785) (lf 7049402587835422) (lf 10892384785) (lf 10892384785)) (node (lf 65400503) (lf 17343110486080) (lf 65400503) (lf 65400503))) (node (node (lf 40708755) (lf 17066900647990) (lf 40708755) (lf 40708755)) (node (lf 32930883221) (lf 7471476811786264) (lf 32930883221) (lf 32930883221)) (node (lf 65385113) (lf 7472303592996904) (lf 65385113) (lf 65385113)) (node (lf 34291182782) (lf 31730761836) (lf 34291182782) (lf 34291182782))) (node (node (lf 25543128214) (lf 5569595485728784) (lf 25543128214) (lf 25543128214)) (node (lf 97855) (lf 12529507520540) (lf 97855) (lf 97855)) (node (lf 64342725) (lf 8951422158153772) (lf 64342725) (lf 64342725)) (node (lf 212301) (lf 6204150601765900) (lf 212301) (lf 212301)))) (node (node (node (lf 68101) (lf 20418672664) (lf 13488899518484) (lf 68101)) (node (lf 8245948021818506) (lf 8878850632083472) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5912387943877871624) (lf 17482429013020) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31736307888) (lf 13218587115574) (lf 31736307888) (lf 31736307888))) (node (node (lf 23123270282) (lf 17338547078686) (lf 8600953361059888) (lf 23123270282)) (node (lf 23802499729) (lf 6414433812757528) (lf 23802499729) (lf 23802499729)) (node (lf 124627) (lf 13215365890078) (lf 124627) (lf 124627)) (node (lf 6777925770117435448) (lf 8739907365280840) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 14592728181394) (lf 17480968371258) (lf 14592728181394) (lf 14592728181394)) (node (lf 16930540709014) (lf 7471889128649752) (lf 16930540709014) (lf 16930540709014)) (node (lf 128715) (lf 7471067179277356) (lf 128715) (lf 128715)) (node (lf 212253) (lf 5851894024521736) (lf 212253) (lf 212253))) (node (node (lf 22051) (lf 11839088900112) (lf 22051) (lf 22051)) (node (lf 17062196767) (lf 14179318126620) (lf 17062196767) (lf 17062196767)) (node (lf 12674634408839208) (lf 8949360842271790) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 210263) (lf 16786373242892) (lf 210263) (lf 210263)))) (node (node (node (lf 43851399) (lf 14182424550424) (lf 8174203796737060) (lf 43851399)) (node (lf 46488205) (lf 8738525459543056) (lf 46488205) (lf 46488205)) (node (lf 16108059722890) (lf 6345027946043422) (lf 16108059722890) (lf 16108059722890)) (node (lf 16807930421) (lf 8953897401511990) (lf 16807930421) (lf 16807930421))) (node (node (lf 23529856651) (lf 12392902453294) (lf 14319991431236) (lf 23529856651)) (node (lf 7933291059) (lf 8737289582694424) (lf 7933291059) (lf 7933291059)) (node (lf 45591) (lf 17475986561054) (lf 45591) (lf 45591)) (node (lf 66976507) (lf 17350626701388) (lf 66976507) (lf 66976507))) (node (node (lf 48049799) (lf 17480969944128) (lf 48049799) (lf 48049799)) (node (lf 7664325145) (lf 8950594840072216) (lf 7664325145) (lf 7664325145)) (node (lf 48671) (lf 8878991829134380) (lf 48671) (lf 48671)) (node (lf 197931) (lf 16785839548424) (lf 197931) (lf 197931))) (node (node (lf 85543) (lf 6344063994313744) (lf 85543) (lf 85543)) (node (lf 25684700831) (lf 12531118139420) (lf 25684700831) (lf 25684700831)) (node (lf 29152811) (lf 8739491558756398) (lf 29152811) (lf 29152811)) (node (lf 201065) (lf 16786376419340) (lf 201065) (lf 201065)))) (node (node (node (lf 27017941637) (lf 26894700572) (lf 15964957601828) (lf 27017941637)) (node (lf 14910508559) (lf 14175560046608) (lf 14910508559) (lf 14910508559)) (node (lf 14918915599) (lf 7471065300229150) (lf 14918915599) (lf 14918915599)) (node (lf 32943483573) (lf 8739905486232634) (lf 32943483573) (lf 32943483573))) (node (node (lf 12853775) (lf 17340704815150) (lf 12853775) (lf 12853775)) (node (lf 7664330277) (lf 6415533324393496) (lf 7664330277) (lf 7664330277)) (node (lf 16934037458070) (lf 7048716735240232) (lf 16934037458070) (lf 16934037458070)) (node (lf 13378874294458460) (lf 16236615351820) (lf 13378874294458460) (lf 13378874294458460))) (node (node (lf 15481371) (lf 17070121873486) (lf 15481371) (lf 15481371)) (node (lf 8809174868251802) (lf 11566088993820) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124651) (lf 7261747651579948) (lf 124651) (lf 124651)) (node (lf 220471) (lf 6906326220285964) (lf 220471) (lf 220471))) (node (node (lf 14105727527) (lf 8878025998356496) (lf 14105727527) (lf 14105727527)) (node (lf 17071673) (lf 17066889341980) (lf 17071673) (lf 17071673)) (node (lf 66444011) (lf 8954171205679150) (lf 66444011) (lf 66444011)) (node (lf 213919) (lf 16236883767310) (lf 213919) (lf 213919))))) (node (node (node (node (lf 83589) (lf 13770105589776) (lf 6204151675507732) (lf 83589)) (node (lf 8174891678910600) (lf 7471063421180944) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 60661447) (lf 14595394670620) (lf 60661447) (lf 60661447)) (node (lf 62773937) (lf 8739904680926260) (lf 62773937) (lf 62773937))) (node (node (lf 44906123) (lf 13765814292510) (lf 12117478498346) (lf 44906123)) (node (lf 8737020457) (lf 12802238986264) (lf 8737020457) (lf 8737020457)) (node (lf 54894281) (lf 8738252460682270) (lf 54894281) (lf 54894281)) (node (lf 66973367) (lf 8880643780942912) (lf 66973367) (lf 66973367))) (node (node (lf 76309) (lf 17479217511478) (lf 76309) (lf 76309)) (node (lf 32930876053) (lf 6767926803721240) (lf 32930876053) (lf 32930876053)) (node (lf 42571) (lf 14591099705384) (lf 42571) (lf 42571)) (node (lf 17347443321) (lf 9638995040264) (lf 17347443321) (lf 17347443321))) (node (node (lf 8141337) (lf 6414020422152208) (lf 8141337) (lf 8141337)) (node (lf 17062723131) (lf 14178781253660) (lf 17062723131) (lf 17062723131)) (node (lf 27577895) (lf 6415948594047022) (lf 27577895) (lf 27577895)) (node (lf 221517) (lf 8315212942824460) (lf 221517) (lf 221517)))) (node (node (node (lf 39129733) (lf 13423691717656) (lf 6909213512072212) (lf 39129733)) (node (lf 14642600491) (lf 7049400708787216) (lf 14642600491) (lf 14642600491)) (node (lf 28104297097) (lf 17350626701340) (lf 28104297097) (lf 28104297097)) (node (lf 8813030826419378) (lf 8879680366084150) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 6316368399) (lf 17475986556446) (lf 16241715605554) (lf 6316368399)) (node (lf 46489233) (lf 10878098357272) (lf 46489233) (lf 46489233)) (node (lf 6128983214411523140) (lf 8879677144858654) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6777925769845846072) (lf 8881057171548232) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 77335) (lf 26222827584) (lf 77335) (lf 77335)) (node (lf 8739122741) (lf 7050088977301528) (lf 8739122741) (lf 8739122741)) (node (lf 113245) (lf 6415948325611564) (lf 113245) (lf 113245)) (node (lf 220445) (lf 11288281368584) (lf 220445) (lf 220445))) (node (node (lf 91811) (lf 12801165244432) (lf 91811) (lf 91811)) (node (lf 17062190623) (lf 17477865592860) (lf 17062190623) (lf 17062190623)) (node (lf 65393381) (lf 7260785847333934) (lf 65393381) (lf 65393381)) (node (lf 218455) (lf 13075524647948) (lf 218455) (lf 218455)))) (node (node (node (lf 70153) (lf 17343520503832) (lf 11704337454116) (lf 70153)) (node (lf 8315629705185420) (lf 13213486841872) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14649955853) (lf 7048715393062942) (lf 14649955853) (lf 14649955853)) (node (lf 33484564149) (lf 8738943413551162) (lf 33484564149) (lf 33484564149))) (node (node (lf 27829026447) (lf 13425308103726) (lf 27829026447) (lf 27829026447)) (node (lf 25146780339) (lf 6345027140737048) (lf 25146780339) (lf 25146780339)) (node (lf 60999) (lf 8951007962242078) (lf 60999) (lf 60999)) (node (lf 66975475) (lf 8881057976854606) (lf 66975475) (lf 66975475))) (node (node (lf 6564361) (lf 17344194476104) (lf 6564361) (lf 6564361)) (node (lf 16257413657) (lf 17337741776920) (lf 16257413657) (lf 16257413657)) (node (lf 112848) (lf 12804928074796) (lf 112848) (lf 112848)) (node (lf 201009) (lf 9776970865676) (lf 201009) (lf 201009))) (node (node (lf 23532490375) (lf 7047751441333264) (lf 23532490375) (lf 23532490375)) (node (lf 34275686047) (lf 24179140636) (lf 34275686047) (lf 34275686047)) (node (lf 65920747) (lf 17065815611438) (lf 65920747) (lf 65920747)) (node (lf 210291) (lf 6203875992292366) (lf 210291) (lf 210291)))) (node (node (node (lf 27022144137) (lf 28496930844) (lf 8600951750447140) (lf 27022144137)) (node (lf 25681548967) (lf 17474107512848) (lf 25681548967) (lf 25681548967)) (node (lf 6020685853485730830) (lf 6415946446563358) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8742593090398388) (lf 8951424037201978) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 21242377) (lf 13424772803636) (lf 21242377) (lf 21242377)) (node (lf 15717393957) (lf 11977609993240) (lf 15717393957) (lf 15717393957)) (node (lf 23374361) (lf 8737566608087080) (lf 23374361) (lf 23374361)) (node (lf 17419646130396) (lf 12113708605454) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 49102491) (lf 17482447125582) (lf 49102491) (lf 49102491)) (node (lf 49113773) (lf 12528165338140) (lf 49113773) (lf 49113773)) (node (lf 124579) (lf 8950597524426796) (lf 124579) (lf 124579)) (node (lf 217403) (lf 10189306603532) (lf 217403) (lf 217403))) (node (node (lf 6587435529) (lf 6556132301101072) (lf 6587435529) (lf 6587435529)) (node (lf 50691761) (lf 13768878748700) (lf 50691761) (lf 50691761)) (node (lf 66443949) (lf 8878992902876212) (lf 66443949) (lf 66443949)) (node (lf 210303) (lf 8598062579612686) (lf 210303) (lf 210303))))) (node (node (node (node (lf 83591) (lf 14590444349456) (lf 11702208844820) (lf 83591)) (node (lf 7931189803) (lf 6415944567515152) (lf 7931189803) (lf 7931189803)) (node (lf 14112034373) (lf 27669338140) (lf 14112034373) (lf 14112034373)) (node (lf 62247633) (lf 8883528388374580) (lf 62247633) (lf 62247633))) (node (node (lf 6047408653) (lf 14178131155998) (lf 8175853869497386) (lf 6047408653)) (node (lf 10699422554935312) (lf 14176633763864) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 107209) (lf 7049677465744414) (lf 107209) (lf 107209)) (node (lf 17345867369) (lf 8951424842508352) (lf 17345867369) (lf 17345867369))) (node (node (lf 11422415381) (lf 13770116599866) (lf 11422415381) (lf 11422415381)) (node (lf 5588619561984091174) (lf 7471614250740760) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 63003) (lf 8740315387177000) (lf 63003) (lf 63003)) (node (lf 26405626245184) (lf 9776433994760) (lf 26405626245184) (lf 26405626245184))) (node (node (lf 17055257) (lf 10464707751952) (lf 17055257) (lf 17055257)) (node (lf 8740691487) (lf 17477328719900) (lf 8740691487) (lf 8740691487)) (node (lf 61197991) (lf 8738117169211438) (lf 61197991) (lf 61197991)) (node (lf 216399) (lf 7330462833860620) (lf 216399) (lf 216399)))) (node (node (node (lf 51714693) (lf 13425302336536) (lf 8598475701782548) (lf 51714693)) (node (lf 6588484109) (lf 8738250581634064) (lf 6588484109) (lf 6588484109)) (node (lf 8177645701663940) (lf 6133646834028574) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16271074869) (lf 17066889353270) (lf 16271074869) (lf 16271074869))) (node (node (lf 21378702987) (lf 11979780283432) (lf 13492941785138) (lf 21378702987)) (node (lf 25950509713) (lf 8877339877325848) (lf 25950509713) (lf 25950509713)) (node (lf 6128983214008076308) (lf 7472852006637598) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 17144231350488) (lf 8954174695340104) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 40185491) (lf 14594341644352) (lf 40185491) (lf 40185491)) (node (lf 8739122729) (lf 8738938850148376) (lf 8739122729) (lf 8739122729)) (node (lf 32815693) (lf 8738116900775980) (lf 32815693) (lf 32815693)) (node (lf 217375) (lf 12112896221192) (lf 217375) (lf 217375))) (node (node (lf 5263725831013024772) (lf 14175560022032) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34276212411) (lf 13217510218780) (lf 34276212411) (lf 34276212411)) (node (lf 65393353) (lf 8949635720180782) (lf 65393353) (lf 65393353)) (node (lf 215387) (lf 8317824282959884) (lf 215387) (lf 215387)))) (node (node (node (lf 9808654857) (lf 23396637724) (lf 8174890991509540) (lf 9808654857)) (node (lf 6589011471) (lf 8879675265810448) (lf 6589011471) (lf 6589011471)) (node (lf 14649952781) (lf 8737565265909790) (lf 14649952781) (lf 14649952781)) (node (lf 34022484693) (lf 8739493169369146) (lf 34022484693) (lf 34022484693))) (node (node (lf 7259959083474570) (lf 23396653102) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25146779283) (lf 7048714587756568) (lf 25146779283) (lf 25146779283)) (node (lf 111315) (lf 8883525435584542) (lf 111315) (lf 111315)) (node (lf 65918651) (lf 8883532683341908) (lf 65918651) (lf 65918651))) (node (node (lf 20574709896) (lf 28505319500) (lf 20574709896) (lf 20574709896)) (node (lf 11056284949046314) (lf 8880638412233752) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 120549) (lf 7050091661656108) (lf 120549) (lf 120549)) (node (lf 212277) (lf 8172551308057612) (lf 212277) (lf 212277))) (node (node (lf 8104385361822854) (lf 8736601314180112) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34275679903) (lf 17341499861020) (lf 34275679903) (lf 34275679903)) (node (lf 61707947) (lf 8739903875619886) (lf 61707947) (lf 61707947)) (node (lf 213369) (lf 6908250634084366) (lf 213369) (lf 213369)))) (node (node (node (lf 7048439726935172) (lf 34142485532) (lf 6697147621204006) (lf 7048439726935172)) (node (lf 32128196263) (lf 8951006083193872) (lf 32128196263) (lf 32128196263)) (node (lf 32132402831) (lf 12390732163102) (lf 32132402831) (lf 32132402831)) (node (lf 31780467) (lf 13769685110848) (lf 31780467) (lf 31780467))) (node (node (lf 23794622089) (lf 14594748753972) (lf 23794622089) (lf 23794622089)) (node (lf 15718443541) (lf 8878439388961816) (lf 15718443541) (lf 15718443541)) (node (lf 111317) (lf 7048854174194728) (lf 111317) (lf 111317)) (node (lf 17347436095) (lf 28362997796) (lf 17347436095) (lf 17347436095))) (node (node (lf 3899402765) (lf 17483244043348) (lf 3899402765) (lf 3899402765)) (node (lf 66421429) (lf 21226339356) (lf 66421429) (lf 66421429)) (node (lf 30726757) (lf 17340426131500) (lf 30726757) (lf 30726757)) (node (lf 215361) (lf 11288799365132) (lf 215361) (lf 215361))) (node (node (lf 14103628297) (lf 7259819748120592) (lf 14103628297) (lf 14103628297)) (node (lf 104131) (lf 17067426214940) (lf 104131) (lf 104131)) (node (lf 17074802255) (lf 13218318680116) (lf 17074802255) (lf 17074802255)) (node (lf 217471) (lf 13488109946894) (lf 217471) (lf 217471))))) (node (node (node (node (lf 99979) (lf 17339223439376) (lf 12251945788436) (lf 99979)) (node (lf 25144678027) (lf 12388853114896) (lf 25144678027) (lf 25144678027)) (node (lf 14112033289) (lf 34124371996) (lf 14112033289) (lf 14112033289)) (node (lf 32005804208) (lf 12806270252086) (lf 32005804208) (lf 32005804208))) (node (node (lf 23257750155) (lf 17064349200414) (lf 16791205081136) (lf 23257750155)) (node (lf 25950510765) (lf 17475181230104) (lf 25950510765) (lf 25950510765)) (node (lf 43603) (lf 8738527338591262) (lf 43603) (lf 43603)) (node (lf 16271069753) (lf 14595394672712) (lf 16271069753) (lf 16271069753))) (node (node (lf 28635902613) (lf 17067437518906) (lf 28635902613) (lf 28635902613)) (node (lf 5588619561848556566) (lf 6768201681630232) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 128733) (lf 6767379732257836) (lf 128733) (lf 128733)) (node (lf 211225) (lf 6906325683415048) (lf 211225) (lf 211225))) (node (node (lf 17054225) (lf 8876926486720528) (lf 17054225) (lf 17054225)) (node (lf 8471211551) (lf 12804923349020) (lf 8471211551) (lf 8471211551)) (node (lf 64868007) (lf 12530318601262) (lf 64868007) (lf 64868007)) (node (lf 214357) (lf 8315762698642444) (lf 214357) (lf 214357)))) (node (node (node (lf 10231303) (lf 13770107686936) (lf 16237694343188) (lf 10231303)) (node (lf 10562739784406028) (lf 7049675586696208) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 8177645701662856) (lf 8737290388000798) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16808995381) (lf 8740317266225206) (lf 16808995381) (lf 16808995381))) (node (node (lf 27821153927) (lf 13426112888876) (lf 32782739512) (lf 27821153927)) (node (lf 50684585) (lf 6344752262828056) (lf 50684585) (lf 50684585)) (node (lf 8599858840176788) (lf 14177439094814) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33356411) (lf 17482429013068) (lf 33356411) (lf 33356411))) (node (node (lf 41758355) (lf 17068653080640) (lf 41758355) (lf 41758355)) (node (lf 16255315497) (lf 7261744967225368) (lf 16255315497) (lf 16255315497)) (node (lf 129757) (lf 12530050165804) (lf 129757) (lf 129757)) (node (lf 199973) (lf 18287194120) (lf 199973) (lf 199973))) (node (node (lf 8034429471640226) (lf 17474107488272) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 25954180767) (lf 14591904996380) (lf 25954180767) (lf 25954180767)) (node (lf 8741766846058664) (lf 8738941802938414) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 220075) (lf 15961742692364) (lf 220075) (lf 220075)))) (node (node (node (lf 27017941639) (lf 26220194844) (lf 12254093272100) (lf 27017941639)) (node (lf 8468585999) (lf 7472850127589392) (lf 8468585999) (lf 8468585999)) (node (lf 5984586550283113484) (lf 6556271619103774) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33484548789) (lf 17067426224186) (lf 33484548789) (lf 33484548789))) (node (node (lf 2285640201) (lf 14591925725230) (lf 2285640201) (lf 2285640201)) (node (lf 8527149196461202) (lf 8737564460603416) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 126675) (lf 6345029288220712) (lf 126675) (lf 126675)) (node (lf 13378874296035436) (lf 28355657736) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 29031214216) (lf 33874049100) (lf 29031214216) (lf 29031214216)) (node (lf 50165427) (lf 8951419473799192) (lf 50165427) (lf 50165427)) (node (lf 120551) (lf 8738941534502956) (lf 120551) (lf 120551)) (node (lf 210231) (lf 5991532539160588) (lf 210231) (lf 210231))) (node (node (lf 7661178405) (lf 6766963657297936) (lf 7661178405) (lf 7661178405)) (node (lf 8950050334530718) (lf 13768341875740) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 16805841485) (lf 8881053681887278) (lf 16805841485) (lf 16805841485)) (node (lf 199555) (lf 13075775778830) (lf 199555) (lf 199555)))) (node (node (node (lf 11279883) (lf 13423693290526) (lf 12254361707558) (lf 11279883)) (node (lf 8385998717799566) (lf 8883523556536336) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 16383207115918) (lf 8878852511131678) (lf 16383207115918) (lf 16383207115918)) (node (lf 33353271) (lf 8950600208781376) (lf 33353271) (lf 33353271))) (node (node (lf 14317311564940) (lf 13425310200886) (lf 14317311564940) (lf 14317311564940)) (node (lf 10844765592766484) (lf 6767789364766744) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 127705) (lf 7471616398224424) (lf 127705) (lf 127705)) (node (lf 6886012573489609790) (lf 27939086392) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 16530971) (lf 17488075881592) (lf 16530971) (lf 16530971)) (node (lf 33873294516) (lf 17338547059740) (lf 33873294516) (lf 33873294516)) (node (lf 61196965) (lf 8880641096588332) (lf 61196965) (lf 61196965)) (node (lf 213321) (lf 6203875723856908) (lf 213321) (lf 213321))) (node (node (lf 31317118629) (lf 8948669620967440) (lf 31317118629) (lf 31317118629)) (node (lf 14595424355460) (lf 25789759516) (lf 14595424355460) (lf 14595424355460)) (node (lf 66969319) (lf 8950048842350644) (lf 66969319) (lf 66969319)) (node (lf 13420736819216) (lf 5992633124538388) (lf 13420736819216) (lf 13420736819216)))))) (node (node (node (node (node (lf 69253) (lf 13425300239376) (lf 8596276678510612) (lf 69253)) (node (lf 31317117577) (lf 7048850952969232) (lf 31317117577) (lf 31317117577)) (node (lf 54366919) (lf 17480549957660) (lf 54366919) (lf 54366919)) (node (lf 8953285932850350) (lf 17341499873332) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 40705675) (lf 13425303909406) (lf 8174891796815914) (lf 40705675)) (node (lf 8737021481) (lf 11977602119704) (lf 8737021481) (lf 8737021481)) (node (lf 10892382737) (lf 12528171117598) (lf 10892382737) (lf 10892382737)) (node (lf 66973427) (lf 17480549963840) (lf 66973427) (lf 66973427))) (node (node (lf 47000211) (lf 17068650459190) (lf 47000211) (lf 47000211)) (node (lf 47532693) (lf 8738114216421400) (lf 47532693) (lf 47532693)) (node (lf 48733) (lf 8738940997632040) (lf 48733) (lf 48733)) (node (lf 34291178686) (lf 5005819820644360) (lf 34291178686) (lf 34291178686))) (node (node (lf 25543128206) (lf 6062176698642448) (lf 25543128206) (lf 25543128206)) (node (lf 8740697655) (lf 13216704909340) (lf 8740697655) (lf 8740697655)) (node (lf 64342693) (lf 8883527314632748) (lf 64342693) (lf 64342693)) (node (lf 215373) (lf 11701116228620) (lf 215373) (lf 215373)))) (node (node (node (lf 9703941) (lf 26212317208) (lf 16237689073684) (lf 9703941)) (node (lf 88621) (lf 8949219376785424) (lf 88621) (lf 88621)) (node (lf 31327621831) (lf 17070915889180) (lf 31327621831) (lf 31327621831)) (node (lf 6669628066400871474) (lf 7261199237939254) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 23122482308) (lf 17343522076702) (lf 8390122004863024) (lf 23122482308)) (node (lf 46489257) (lf 6555171302161432) (lf 46489257) (lf 46489257)) (node (lf 108179) (lf 7261196016713758) (lf 108179) (lf 108179)) (node (lf 6777925770117427256) (lf 8880644854684744) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 7471476828873860) (lf 13769707917376) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16929599868054) (lf 8738526533284888) (lf 16929599868054) (lf 16929599868054)) (node (lf 104091) (lf 8737704583912492) (lf 104091) (lf 104091)) (node (lf 215325) (lf 6203737748031496) (lf 215325) (lf 215325))) (node (node (lf 84643) (lf 11976528377872) (lf 84643) (lf 84643)) (node (lf 8470158879) (lf 14591636559900) (lf 8470158879) (lf 8470158879)) (node (lf 65393383) (lf 6768204634420270) (lf 65393383) (lf 65393383)) (node (lf 213335) (lf 18824065036) (lf 213335) (lf 213335)))) (node (node (node (lf 52240007) (lf 14590446446616) (lf 8314941286140964) (lf 52240007)) (node (lf 45435533) (lf 8879262948946960) (lf 45435533) (lf 45435533)) (node (lf 10891859469) (lf 6415396690745374) (lf 10891859469) (lf 10891859469)) (node (lf 6705586425683814452) (lf 8954172279420982) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 27824823947) (lf 13424502794286) (lf 16793892612164) (lf 27824823947)) (node (lf 15449483827) (lf 8878027072098328) (lf 15449483827) (lf 15449483827)) (node (lf 42567) (lf 7473264323501086) (lf 42567) (lf 42567)) (node (lf 66451187) (lf 17488066179148) (lf 66451187) (lf 66451187))) (node (node (lf 78361) (lf 14595423774792) (lf 78361) (lf 78361)) (node (lf 16255314473) (lf 14176633788440) (lf 16255314473) (lf 16255314473)) (node (lf 57782480) (lf 8949360573836332) (lf 57782480) (lf 57782480)) (node (lf 199979) (lf 5780013988191244) (lf 199979) (lf 199979))) (node (node (lf 7394316839) (lf 6414432739015696) (lf 7394316839) (lf 7394316839)) (node (lf 34275686071) (lf 12805997094940) (lf 34275686071) (lf 34275686071)) (node (lf 32298539) (lf 8880229048160302) (lf 32298539) (lf 32298539)) (node (lf 199021) (lf 8595176361568270) (lf 199021) (lf 199021)))) (node (node (node (lf 22722978441) (lf 42768412) (lf 16239836557348) (lf 22722978441)) (node (lf 25682075303) (lf 14587878479888) (lf 25682075303) (lf 25682075303)) (node (lf 6020685853485732934) (lf 8737702704864286) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8883537143515348) (lf 8880642975636538) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 4463113) (lf 17343526271022) (lf 4463113) (lf 4463113)) (node (lf 7664330261) (lf 6556270813797400) (lf 7664330261) (lf 7664330261)) (node (lf 111193) (lf 11842318522408) (lf 111193) (lf 111193)) (node (lf 66451181) (lf 18824078860) (lf 66451181) (lf 66451181))) (node (node (lf 15482395) (lf 17070130262094) (lf 15482395) (lf 15482395)) (node (lf 50689717) (lf 11840967949340) (lf 50689717) (lf 50689717)) (node (lf 120515) (lf 7472853885685804) (lf 120515) (lf 120515)) (node (lf 210235) (lf 8313701114325004) (lf 210235) (lf 210235))) (node (node (lf 14107824679) (lf 6133919832889360) (lf 14107824679) (lf 14107824679)) (node (lf 17071665) (lf 17341768297500) (lf 17071665) (lf 17071665)) (node (lf 62248621) (lf 6556824327711796) (lf 62248621) (lf 62248621)) (node (lf 215421) (lf 16374323245070) (lf 215421) (lf 215421))))) (node (node (node (node (lf 99973) (lf 21915277328) (lf 11702189970452) (lf 99973)) (node (lf 15966585310344) (lf 8737700825816080) (lf 15966585310344) (lf 15966585310344)) (node (lf 54365831) (lf 17069305270300) (lf 54365831) (lf 54365831)) (node (lf 62771921) (lf 8880642170330164) (lf 62771921) (lf 62771921))) (node (node (lf 53302923) (lf 13770109259806) (lf 13079533875242) (lf 53302923)) (node (lf 6588486161) (lf 13214557419544) (lf 6588486161) (lf 6588486161)) (node (lf 107215) (lf 8878989950086174) (lf 107215) (lf 107215)) (node (lf 64868023) (lf 8951012525644864) (lf 64868023) (lf 64868023))) (node (node (lf 7121154581) (lf 17480967322678) (lf 7121154581) (lf 7121154581)) (node (lf 16791892478100) (lf 7049401782529048) (lf 16791892478100) (lf 16791892478100)) (node (lf 42523) (lf 17065010305064) (lf 42523) (lf 42523)) (node (lf 17347443265) (lf 6905775927597064) (lf 17347443265) (lf 17347443265))) (node (node (lf 8141329) (lf 6554757911556112) (lf 8141329) (lf 8141329)) (node (lf 8740695599) (lf 14591099686940) (lf 8740695599) (lf 8740695599)) (node (lf 29150759) (lf 6556686083450926) (lf 29150759) (lf 29150759)) (node (lf 210255) (lf 11701135102988) (lf 210255) (lf 210255)))) (node (node (node (lf 43324037) (lf 12391423174680) (lf 8598063384919060) (lf 43324037)) (node (lf 6051088909) (lf 12526292069392) (lf 6051088909) (lf 6051088909)) (node (lf 31325522569) (lf 17488066179100) (lf 31325522569) (lf 31325522569)) (node (lf 125557) (lf 8950049110786102) (lf 125557) (lf 125557))) (node (node (lf 10611335695) (lf 17480961031198) (lf 16791473516594) (lf 10611335695)) (node (lf 25950509737) (lf 7258858749180952) (lf 25950509737) (lf 25950509737)) (node (lf 6128138514200037396) (lf 8950045889560606) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17144231350488) (lf 8951425916250184) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 8139287) (lf 14182024780864) (lf 8139287) (lf 8139287)) (node (lf 7664855593) (lf 13214560583704) (lf 7664855593) (lf 7664855593)) (node (lf 24422989) (lf 6556685815015468) (lf 24422989) (lf 24422989)) (node (lf 210207) (lf 6203875186985992) (lf 210207) (lf 210207))) (node (node (lf 84517) (lf 13213483677712) (lf 84517) (lf 84517)) (node (lf 25954186935) (lf 12392873352220) (lf 25954186935) (lf 25954186935)) (node (lf 61197001) (lf 7471892081439790) (lf 61197001) (lf 61197001)) (node (lf 221527) (lf 7331837223405580) (lf 221527) (lf 221527)))) (node (node (node (lf 5509489161) (lf 17480959458328) (lf 8315216164049956) (lf 5509489161)) (node (lf 89647) (lf 7261194137665552) (lf 89647) (lf 89647)) (node (lf 14651005509) (lf 11840976345118) (lf 14651005509) (lf 14651005509)) (node (lf 34021435061) (lf 8879680902955066) (lf 34021435061) (lf 34021435061))) (node (node (lf 6132957785691270) (lf 13426113413166) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 24609384083) (lf 6415395885439000) (lf 24609384083) (lf 24609384083)) (node (lf 36375) (lf 8740314044999710) (lf 36375) (lf 36375)) (node (lf 66975467) (lf 8951426721556558) (lf 66975467) (lf 66975467))) (node (node (lf 14955029) (lf 17344202864712) (lf 14955029) (lf 14955029)) (node (lf 16255308313) (lf 17475181254680) (lf 16255308313) (lf 16255308313)) (node (lf 110800) (lf 7471891813004332) (lf 110800) (lf 110800)) (node (lf 208177) (lf 6694807669316620) (lf 208177) (lf 208177))) (node (node (lf 24607805063) (lf 10877024615440) (lf 24607805063) (lf 24607805063)) (node (lf 25683648159) (lf 14180391872540) (lf 25683648159) (lf 25683648159)) (node (lf 62772939) (lf 17340694566958) (lf 62772939) (lf 62772939)) (node (lf 199029) (lf 8385307078052878) (lf 199029) (lf 199029)))) (node (node (node (lf 5921439234722948) (lf 28505319452) (lf 16377280781348) (lf 5921439234722948)) (node (lf 23533014671) (lf 7473262444452880) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853350202382) (lf 6556683935967262) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 8883330578753716) (lf 8883529193680954) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 4902734445166467080) (lf 13770115026996) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 15717393941) (lf 7259958260816920) (lf 15717393941) (lf 15717393941)) (node (lf 31765065) (lf 8878304097490984) (lf 31765065) (lf 31765065)) (node (lf 130687) (lf 16786641692174) (lf 130687) (lf 130687))) (node (node (lf 49100435) (lf 17070935568468) (lf 49100435) (lf 49100435)) (node (lf 66418357) (lf 12803044293660) (lf 66418357) (lf 66418357)) (node (lf 8530729332999330) (lf 14179318143020) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 219451) (lf 5851894561392652) (lf 219451) (lf 219451))) (node (node (lf 14105727525) (lf 6767238535206928) (lf 14105727525) (lf 14105727525)) (node (lf 50691248) (lf 24984450076) (lf 50691248) (lf 50691248)) (node (lf 17349179197612) (lf 8949361647578164) (lf 17349179197612) (lf 17349179197612)) (node (lf 211867) (lf 13075793083406) (lf 211867) (lf 211867))))) (node (node (node (node (lf 99975) (lf 14594739316752) (lf 8315626333429780) (lf 99975)) (node (lf 14376787499) (lf 6556682056919056) (lf 14376787499) (lf 14376787499)) (node (lf 9816541705) (lf 28476217372) (lf 9816541705) (lf 9816541705)) (node (lf 62235313) (lf 8953897133076532) (lf 62235313) (lf 62235313))) (node (node (lf 10342375949) (lf 14182426123294) (lf 12255703884848) (lf 10342375949)) (node (lf 10700453750265872) (lf 14588952197144) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 54891153) (lf 12803049026590) (lf 54891153) (lf 54891153)) (node (lf 17345867321) (lf 8883529998987328) (lf 17345867321) (lf 17345867321))) (node (node (lf 24333593235) (lf 26221254714) (lf 24333593235) (lf 24333593235)) (node (lf 5588619561984091158) (lf 8738251655375896) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6237280849675981850) (lf 8951421621282856) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 209815) (lf 7328125834763272) (lf 209815) (lf 209815))) (node (node (lf 17055249) (lf 7258445358575632) (lf 17055249) (lf 17055249)) (node (lf 17062723119) (lf 11980286482460) (lf 17062723119) (lf 17062723119)) (node (lf 64872167) (lf 8878854658615342) (lf 64872167) (lf 64872167)) (node (lf 221519) (lf 8315625259687948) (lf 221519) (lf 221519)))) (node (node (node (lf 43330181) (lf 13216056901656) (lf 13488915253268) (lf 43330181)) (node (lf 14642600485) (lf 8878988071037968) (lf 14642600485) (lf 14642600485)) (node (lf 7614145052117128) (lf 6415121812836382) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16807945813) (lf 17341768308790) (lf 16807945813) (lf 16807945813))) (node (node (lf 23526186635) (lf 13426111840296) (lf 25534954552) (lf 23526186635)) (node (lf 50684589) (lf 8947708622027800) (lf 50684589) (lf 50684589)) (node (lf 8600134121530564) (lf 8739489411272734) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484820696) (lf 14596199980108) (lf 33484820696) (lf 33484820696))) (node (node (lf 41759383) (lf 14594320926272) (lf 41759383) (lf 41759383)) (node (lf 8739122713) (lf 8879676339552280) (lf 8739122713) (lf 8739122713)) (node (lf 24418845) (lf 8878854390179884) (lf 24418845) (lf 24418845)) (node (lf 218399) (lf 12112915095560) (lf 218399) (lf 218399))) (node (node (lf 24338846373) (lf 14587878455312) (lf 24338846373) (lf 24338846373)) (node (lf 25954184879) (lf 13767268129820) (lf 25954184879) (lf 25954184879)) (node (lf 65393321) (lf 13217513373742) (lf 65393321) (lf 65393321)) (node (lf 217435) (lf 8599299261767692) (lf 217435) (lf 217435)))) (node (node (node (lf 20573393543) (lf 26218093596) (lf 8315628480913444) (lf 20573393543)) (node (lf 14911036971) (lf 8950044010512400) (lf 14911036971) (lf 14911036971)) (node (lf 5984586550283113540) (lf 8878302755313694) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34022484661) (lf 8880230658773050) (lf 34022484661) (lf 34022484661))) (node (node (lf 7259959083474566) (lf 26218108974) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32664022707) (lf 11840171038744) (lf 32664022707) (lf 32664022707)) (node (lf 111303) (lf 8953894180286494) (lf 111303) (lf 111303)) (node (lf 129661) (lf 8953901428043860) (lf 129661) (lf 129661))) (node (node (lf 14863981684872) (lf 33328787532) (lf 14863981684872) (lf 14863981684872)) (node (lf 11056284949046298) (lf 8951007156935704) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 124645) (lf 13217244938284) (lf 124645) (lf 124645)) (node (lf 214325) (lf 8313288797461516) (lf 214325) (lf 214325))) (node (node (lf 8104935117636742) (lf 8877338803584016) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 6768549873409182) (lf 17478939338780) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 8812479994762410) (lf 8880641365023790) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 214393) (lf 8315625528123406) (lf 214393) (lf 214393)))) (node (node (node (lf 7048439728771718) (lf 13422887981086) (lf 8174891259944998) (lf 7048439728771718)) (node (lf 32123997839) (lf 8740312165951504) (lf 32123997839) (lf 32123997839)) (node (lf 16383207118022) (lf 7260371382986782) (lf 16383207118022) (lf 16383207118022)) (node (lf 33354359) (lf 7472856570040384) (lf 33354359) (lf 33354359))) (node (node (lf 28089589385) (lf 17066632212532) (lf 28089589385) (lf 28089589385)) (node (lf 15717386773) (lf 8948808133663768) (lf 15717386773) (lf 15717386773)) (node (lf 65385173) (lf 6767791512250408) (lf 65385173) (lf 65385173)) (node (lf 6886012574028586078) (lf 12116929830950) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 7612941) (lf 17483252431956) (lf 7612941) (lf 7612941)) (node (lf 66421421) (lf 14177439071260) (lf 66421421) (lf 66421421)) (node (lf 28625445) (lf 17477865609260) (lf 28625445) (lf 28625445)) (node (lf 220481) (lf 8314800625960972) (lf 220481) (lf 220481))) (node (node (lf 7663276553) (lf 7470925982226448) (lf 7663276553) (lf 7663276553)) (node (lf 100933) (lf 17342305170460) (lf 100933) (lf 100933)) (node (lf 17074789935) (lf 7472305203609652) (lf 17074789935) (lf 17074789935)) (node (lf 219519) (lf 8599299530203150) (lf 219519) (lf 219519))))) (node (node (node (node (lf 83603) (lf 17343518406672) (lf 8597238751192084) (lf 83603)) (node (lf 6556273527833738) (lf 7260369503938576) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5912387943877872708) (lf 14596199980060) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16386971771056) (lf 7471893155181622) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 23257750149) (lf 17068644167710) (lf 23655903280) (lf 23257750149)) (node (lf 23802501777) (lf 6062590089247768) (lf 23802501777) (lf 23802501777)) (node (lf 58963) (lf 8879264827995166) (lf 58963) (lf 58963)) (node (lf 17345860153) (lf 17069305272392) (lf 17345860153) (lf 17345860153))) (node (node (lf 28635900549) (lf 17068651507770) (lf 28635900549) (lf 28635900549)) (node (lf 25683644055) (lf 7049676660438040) (lf 25683644055) (lf 25683644055)) (node (lf 113307) (lf 7048854711065644) (lf 113307) (lf 113307)) (node (lf 213273) (lf 8313700577454088) (lf 213273) (lf 213273))) (node (node (lf 17052177) (lf 8947295231422480) (lf 17052177) (lf 17052177)) (node (lf 17062196791) (lf 13217241782300) (lf 17062196791) (lf 17062196791)) (node (lf 60657319) (lf 7471617203530798) (lf 60657319) (lf 60657319)) (node (lf 217429) (lf 13487825776652) (lf 217429) (lf 217429)))) (node (node (node (lf 37556871) (lf 21917374488) (lf 16787450161172) (lf 37556871)) (node (lf 46488235) (lf 12801169978384) (lf 46488235) (lf 46488235)) (node (lf 104011) (lf 8878027877404702) (lf 104011) (lf 104011)) (node (lf 16271067733) (lf 8881054755629110) (lf 16271067733) (lf 16271067733))) (node (node (lf 23529857679) (lf 14182429793324) (lf 7331843934292030) (lf 23529857679)) (node (lf 46486161) (lf 6415121007530008) (lf 46486161) (lf 46486161)) (node (lf 45651) (lf 14589757528094) (lf 45651) (lf 45651)) (node (lf 32831035) (lf 17070915889228) (lf 32831035) (lf 32831035))) (node (node (lf 48049811) (lf 17343120734272) (lf 48049811) (lf 48049811)) (node (lf 16255315481) (lf 7472851201331224) (lf 16255315481) (lf 16255315481)) (node (lf 66435797) (lf 7260510700989484) (lf 66435797) (lf 66435797)) (node (lf 202021) (lf 6909211901459464) (lf 202021) (lf 202021))) (node (node (lf 8033879178167428) (lf 5921851526102032) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 34276212399) (lf 17065815596060) (lf 34276212399) (lf 34276212399)) (node (lf 120427) (lf 8879679292342318) (lf 120427) (lf 120427)) (node (lf 197987) (lf 8390117173024780) (lf 197987) (lf 197987)))) (node (node (node (lf 20573393541) (lf 26221245468) (lf 8315765919867940) (lf 20573393541)) (node (lf 6319525391) (lf 8739487532224528) (lf 6319525391) (lf 6319525391)) (node (lf 5984586549879670796) (lf 6767377853209630) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 34021427925) (lf 17342305179706) (lf 34021427925) (lf 34021427925))) (node (node (lf 4464141) (lf 14594747181102) (lf 4464141) (lf 4464141)) (node (lf 8527424074368146) (lf 8878301950007320) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 126663) (lf 6415398032922664) (lf 126663) (lf 126663)) (node (lf 13378874296035420) (lf 10189294807052) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 29031213192) (lf 34134096972) (lf 29031213192) (lf 29031213192)) (node (lf 50165419) (lf 8883524630278168) (lf 50165419) (lf 50165419)) (node (lf 124647) (lf 8879679023906860) (lf 124647) (lf 124647)) (node (lf 213303) (lf 6202638773266444) (lf 213303) (lf 213303))) (node (node (lf 5513169417) (lf 11564219387920) (lf 5513169417) (lf 5513169417)) (node (lf 8950050333482142) (lf 24447577116) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 16805829165) (lf 8951422426589230) (lf 16805829165) (lf 16805829165)) (node (lf 201607) (lf 13488094212110) (lf 201607) (lf 201607)))) (node (node (node (lf 37558923) (lf 12391424747550) (lf 13078997004326) (lf 37558923)) (node (lf 90673) (lf 8953892301238288) (lf 90673) (lf 90673)) (node (lf 16383071587470) (lf 8949221255833630) (lf 16383071587470) (lf 16383071587470)) (node (lf 65400563) (lf 14182002497600) (lf 65400563) (lf 65400563))) (node (node (lf 14317311564936) (lf 13426115510326) (lf 14317311564936) (lf 14317311564936)) (node (lf 47539877) (lf 7049264343574552) (lf 47539877) (lf 47539877)) (node (lf 111257) (lf 8879266170172456) (lf 111257) (lf 111257)) (node (lf 6885977045520137278) (lf 55377976) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5155429569463331854) (lf 17488084270200) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33873294508) (lf 17475986537500) (lf 33873294508) (lf 33873294508)) (node (lf 64346853) (lf 8951009841290284) (lf 64346853) (lf 64346853)) (node (lf 214345) (lf 6907563170876428) (lf 214345) (lf 214345))) (node (node (lf 23800925833) (lf 6345163505949712) (lf 23800925833) (lf 23800925833)) (node (lf 15694935983236) (lf 14182002491420) (lf 15694935983236) (lf 15694935983236)) (node (lf 62770895) (lf 8739492364062772) (lf 62770895) (lf 62770895)) (node (lf 21915252752) (lf 6203739358644244) (lf 21915252752) (lf 21915252752)))))) (node (node (node (node (node (lf 71301) (lf 13216054804496) (lf 11289891981332) (lf 71301)) (node (lf 12117354301576) (lf 11976536251408) (lf 12117354301576) (lf 12117354301576)) (node (lf 60658375) (lf 26863505436) (lf 60658375) (lf 60658375)) (node (lf 62773993) (lf 17478939351092) (lf 62773993) (lf 62773993))) (node (node (lf 44899979) (lf 13216058474526) (lf 8315629286219818) (lf 44899979)) (node (lf 6589010449) (lf 12389920552984) (lf 6589010449) (lf 6589010449)) (node (lf 10891858449) (lf 7260508821941278) (lf 10891858449) (lf 10891858449)) (node (lf 64874167) (lf 7473268886903872) (lf 64874167) (lf 64874167))) (node (node (lf 47003283) (lf 17341778556982) (lf 47003283) (lf 47003283)) (node (lf 64318117) (lf 8878851705825304) (lf 64318117) (lf 64318117)) (node (lf 47691) (lf 7472853348814888) (lf 47691) (lf 47691)) (node (lf 34290130110) (lf 5216926054750216) (lf 34290130110) (lf 34290130110))) (node (node (lf 25543126158) (lf 6132545443344400) (lf 25543126158) (lf 25543126158)) (node (lf 8740697647) (lf 13766462820380) (lf 8740697647) (lf 8740697647)) (node (lf 60132005) (lf 8953896059334700) (lf 60132005) (lf 60132005)) (node (lf 216397) (lf 6696731814679564) (lf 216397) (lf 216397)))) (node (node (node (lf 9705989) (lf 11222520970264) (lf 16787446984724) (lf 9705989)) (node (lf 6588487205) (lf 6556819495873552) (lf 6588487205) (lf 6588487205)) (node (lf 28104298121) (lf 17345794844700) (lf 28104298121) (lf 28104298121)) (node (lf 64349875) (lf 7472305472045110) (lf 64349875) (lf 64349875))) (node (node (lf 23123270276) (lf 17475986540062) (lf 8601228238968880) (lf 23123270276)) (node (lf 25950510737) (lf 6766277536267288) (lf 25950510737) (lf 25950510737)) (node (lf 109141) (lf 7472302250819614) (lf 109141) (lf 109141)) (node (lf 6777679273082794040) (lf 8951013599386696) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14592727393412) (lf 13770118172736) (lf 14592727393412) (lf 14592727393412)) (node (lf 16930540702870) (lf 8879264022688792) (lf 16930540702870) (lf 16930540702870)) (node (lf 128667) (lf 8878442073316396) (lf 128667) (lf 128667)) (node (lf 217373) (lf 11288262494216) (lf 217373) (lf 217373))) (node (node (lf 85667) (lf 12388846811152) (lf 85667) (lf 85667)) (node (lf 17062194735) (lf 17065547159580) (lf 17062194735) (lf 17062194735)) (node (lf 61198025) (lf 7049679613228078) (lf 61198025) (lf 61198025)) (node (lf 214359) (lf 6909212438330380) (lf 214359) (lf 214359)))) (node (node (node (lf 43855495) (lf 14594741413912) (lf 11429478419492) (lf 43855495)) (node (lf 62216869) (lf 8949631693648912) (lf 62216869) (lf 62216869)) (node (lf 14649955909) (lf 6556134180149278) (lf 14649955909) (lf 14649955909)) (node (lf 34022484723) (lf 13219123986490) (lf 34022484723) (lf 34022484723))) (node (node (lf 23529856647) (lf 12530341407790) (lf 16795503224912) (lf 23529856647)) (node (lf 15450533427) (lf 8948395816800280) (lf 15450533427) (lf 15450533427)) (node (lf 61011) (lf 8739901728136222) (lf 61011) (lf 61011)) (node (lf 66451179) (lf 17488603052108) (lf 66451179) (lf 66451179))) (node (node (lf 7656975893) (lf 17069316567112) (lf 7656975893) (lf 7656975893)) (node (lf 16255314457) (lf 14588952221720) (lf 16255314457) (lf 16255314457)) (node (lf 57782480) (lf 6768204365984812) (lf 57782480) (lf 57782480)) (node (lf 208171) (lf 5991120222297100) (lf 208171) (lf 208171))) (node (node (lf 5299825134215644166) (lf 6555170228419600) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25684696735) (lf 13218315528220) (lf 25684696735) (lf 25684696735)) (node (lf 28087851) (lf 8950597792862254) (lf 28087851) (lf 28087851)) (node (lf 203117) (lf 6203738553337870) (lf 203117) (lf 203117)))) (node (node (node (lf 27017945737) (lf 51157020) (lf 16789594468388) (lf 27017945737)) (node (lf 23802498703) (lf 17061789079568) (lf 23802498703) (lf 23802498703)) (node (lf 6020121941324106766) (lf 8878440194268190) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8883537143515316) (lf 8740317803096122) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 12853773) (lf 17478143769646) (lf 12853773) (lf 12853773)) (node (lf 15718443571) (lf 6767377047903256) (lf 15718443571) (lf 15718443571)) (node (lf 23374409) (lf 7259822969346088) (lf 23374409) (lf 23374409)) (node (lf 66448109) (lf 28356706316) (lf 66448109) (lf 66448109))) (node (node (lf 41760403) (lf 17344999782478) (lf 41760403) (lf 41760403)) (node (lf 50689709) (lf 11978407427100) (lf 50689709) (lf 50689709)) (node (lf 120483) (lf 8739491290320940) (lf 120483) (lf 120483)) (node (lf 212283) (lf 8384069859026956) (lf 212283) (lf 212283))) (node (node (lf 14103629321) (lf 6345026066995216) (lf 14103629321) (lf 14103629321)) (node (lf 33849919) (lf 17479207775260) (lf 33849919) (lf 33849919)) (node (lf 66444005) (lf 6767930561817652) (lf 66444005) (lf 66444005)) (node (lf 219517) (lf 19092500494) (lf 219517) (lf 219517))))) (node (node (node (node (lf 71303) (lf 26210244624) (lf 6696732888421396) (lf 71303)) (node (lf 15966585309320) (lf 8878438315219984) (lf 15966585309320) (lf 15966585309320)) (node (lf 8106588688450694) (lf 17344184225820) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62771889) (lf 8881054487193652) (lf 62771889) (lf 62771889))) (node (node (lf 7118946179815563) (lf 21918947358) (lf 15965762908202) (lf 7118946179815563)) (node (lf 8737020433) (lf 13764315330584) (lf 8737020433) (lf 8737020433)) (node (lf 54894225) (lf 8949358694788126) (lf 54894225) (lf 54894225)) (node (lf 8953906156129462) (lf 8740318608402496) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 11416121877) (lf 13219146793018) (lf 11416121877) (lf 11416121877)) (node (lf 93751) (lf 12527365811224) (lf 93751) (lf 93751)) (node (lf 63051) (lf 17477328738344) (lf 63051) (lf 63051)) (node (lf 17347441217) (lf 7327988395808776) (lf 17347441217) (lf 17347441217))) (node (node (lf 17055261) (lf 6765864145661968) (lf 17055261) (lf 17055261)) (node (lf 8740695583) (lf 17065010286620) (lf 8740695583) (lf 8740695583)) (node (lf 62771943) (lf 12392879646766) (lf 62771943) (lf 62771943)) (node (lf 213327) (lf 12113433092108) (lf 213327) (lf 213327)))) (node (node (node (lf 51712645) (lf 13424497027096) (lf 13076598389780) (lf 51712645)) (node (lf 14641550885) (lf 7260506942893072) (lf 14641550885) (lf 14641550885)) (node (lf 31329723081) (lf 17488603052060) (lf 31329723081) (lf 31329723081)) (node (lf 16808995443) (lf 8739492632498230) (lf 16808995443) (lf 16808995443))) (node (node (lf 10615529999) (lf 11842341328936) (lf 23924338738) (lf 10615529999)) (node (lf 23801975441) (lf 7469964983286808) (lf 23801975441) (lf 23801975441)) (node (lf 6128983214411523092) (lf 13765121708062) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484826856) (lf 8883531072729160) (lf 33484826856) (lf 33484826856))) (node (node (lf 14430743) (lf 14182435036224) (lf 14430743) (lf 14430743)) (node (lf 7664855577) (lf 7261195211407384) (lf 7664855577) (lf 7664855577)) (node (lf 32815701) (lf 12392611211308) (lf 32815701) (lf 32815701)) (node (lf 213279) (lf 11425701448712) (lf 213279) (lf 213279))) (node (node (lf 7125357093) (lf 13763241588752) (lf 7125357093) (lf 7125357093)) (node (lf 25954186927) (lf 12530312829980) (lf 25954186927) (lf 25954186927)) (node (lf 61196969) (lf 8738529486074926) (lf 61196969) (lf 61196969)) (node (lf 210267) (lf 8598474628040716) (lf 210267) (lf 210267)))) (node (node (node (lf 9804456457) (lf 21918923804) (lf 12116654317604) (lf 9804456457)) (node (lf 6589011495) (lf 7472300371771408) (lf 6589011495) (lf 6589011495)) (node (lf 10891856397) (lf 7259821627168798) (lf 10891856397) (lf 10891856397)) (node (lf 32947153589) (lf 8950049647657018) (lf 32947153589) (lf 32947153589))) (node (node (lf 7258857692533894) (lf 13767291998254) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32662973107) (lf 6556133374842904) (lf 32662973107) (lf 32662973107)) (node (lf 60951) (lf 8881051534403614) (lf 60951) (lf 60951)) (node (lf 66975419) (lf 8883531878035534) (lf 66975419) (lf 66975419))) (node (node (lf 14955017) (lf 27700010060) (lf 14955017) (lf 14955017)) (node (lf 95803) (lf 7473263518194712) (lf 95803) (lf 95803)) (node (lf 6381115388755739682) (lf 8738529217639468) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 208179) (lf 6905913903422476) (lf 208179) (lf 208179))) (node (node (lf 6415535501558918) (lf 7258857675439120) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 34275684015) (lf 14592710305820) (lf 34275684015) (lf 34275684015)) (node (lf 62772907) (lf 17478134044718) (lf 62772907) (lf 62772907)) (node (lf 203659) (lf 8174475721856014) (lf 203659) (lf 203659)))) (node (node (node (lf 7047339141565572) (lf 33337176092) (lf 16789597644836) (lf 7047339141565572)) (node (lf 25681548943) (lf 8739899849088016) (lf 25681548943) (lf 25681548943)) (node (lf 28105870991) (lf 6767790170073118) (lf 28105870991) (lf 28105870991)) (node (lf 8883537139837108) (lf 8953897938382906) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 19499129481) (lf 26219681844) (lf 19499129481) (lf 19499129481)) (node (lf 7664323093) (lf 7471064494922776) (lf 7664323093) (lf 7664323093)) (node (lf 23368217) (lf 8948672842192936) (lf 23368217) (lf 23368217)) (node (lf 17347442287) (lf 19092514318) (lf 17347442287) (lf 17347442287))) (node (node (lf 49100427) (lf 17345805088852) (lf 49100427) (lf 49100427)) (node (lf 66418349) (lf 13215362726940) (lf 66418349) (lf 66418349)) (node (lf 30724709) (lf 14591636576300) (lf 30724709) (lf 30724709)) (node (lf 220475) (lf 5992632050796556) (lf 220475) (lf 220475))) (node (node (lf 7661177353) (lf 7048713514014736) (lf 7661177353) (lf 7661177353)) (node (lf 101059) (lf 14181197181980) (lf 101059) (lf 101059)) (node (lf 122479) (lf 8879267780785204) (lf 122479) (lf 122479)) (node (lf 213375) (lf 8176262428264462) (lf 213375) (lf 213375))))) (node (node (node (node (lf 75403) (lf 17064345530384) (lf 8597101312237588) (lf 75403)) (node (lf 5372023466279846922) (lf 6767788291024912) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14112034313) (lf 33317492764) (lf 14112034313) (lf 14112034313)) (node (lf 61186737) (lf 8954172010985524) (lf 61186737) (lf 61186737))) (node (node (lf 10346570253) (lf 14590448019486) (lf 15966568214576) (lf 10346570253)) (node (lf 10700453749739536) (lf 17062862796824) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 54891153) (lf 7260783699850270) (lf 54891153) (lf 54891153)) (node (lf 17345866345) (lf 8953898743689280) (lf 17345866345) (lf 17345866345))) (node (node (lf 24333593221) (lf 14182433463354) (lf 24333593221) (lf 24333593221)) (node (lf 5588619149531696150) (lf 8878989144779800) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 113363) (lf 6415536008748076) (lf 113363) (lf 113363)) (node (lf 222127) (lf 5780425768183816) (lf 222127) (lf 222127))) (node (node (lf 7614993) (lf 7469551592681488) (lf 7614993) (lf 7614993)) (node (lf 17062723103) (lf 12392604915740) (lf 17062723103) (lf 17062723103)) (node (lf 62770887) (lf 6556823522405422) (lf 62770887) (lf 62770887)) (node (lf 211285) (lf 8385994004389900) (lf 211285) (lf 211285)))) (node (node (node (lf 51718789) (lf 13426107645976) (lf 8599300335509524) (lf 51718789)) (node (lf 14642600461) (lf 8949356815739920) (lf 14642600461) (lf 14642600461)) (node (lf 8177095005538440) (lf 6766965536346142) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16808995429) (lf 17479207786550) (lf 16808995429) (lf 16808995429))) (node (node (lf 21378702983) (lf 14591120418856) (lf 26340263992) (lf 21378702983)) (node (lf 46488209) (lf 6063277284020248) (lf 46488209) (lf 46488209)) (node (lf 7755433910044820) (lf 8880226900676638) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484296408) (lf 17070110579788) (lf 33484296408) (lf 33484296408))) (node (node (lf 40185479) (lf 14594751899712) (lf 40185479) (lf 40185479)) (node (lf 16257413687) (lf 8950045084254232) (lf 16257413687) (lf 16257413687)) (node (lf 32815645) (lf 6767929488075820) (lf 32815645) (lf 32815645)) (node (lf 220447) (lf 15961199505416) (lf 220447) (lf 220447))) (node (node (lf 30781297317) (lf 17061789054992) (lf 30781297317) (lf 30781297317)) (node (lf 25954184863) (lf 23373831196) (lf 25954184863) (lf 25954184863)) (node (lf 61182633) (lf 7261198164197422) (lf 61182633) (lf 61182633)) (node (lf 218459) (lf 14312475238412) (lf 218459) (lf 218459)))) (node (node (node (lf 22720877191) (lf 26219669532) (lf 8385997225615396) (lf 22720877191)) (node (lf 6589009423) (lf 13763242659856) (lf 6589009423) (lf 6589009423)) (node (lf 5984022775292528652) (lf 8948671500015646) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33484557013) (lf 8950599403475002) (lf 33484557013) (lf 33484557013))) (node (node (lf 7259959083209862) (lf 14179608861742) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6556824359486610) (lf 7259820821862424) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 126681) (lf 8954169058195486) (lf 126681) (lf 126681)) (node (lf 17346914925) (lf 8954176305952852) (lf 17346914925) (lf 17346914925))) (node (node (lf 29031214228) (lf 33337176140) (lf 29031214228) (lf 29031214228)) (node (lf 11056284949042202) (lf 8740313239693336) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 117443) (lf 7261197895761964) (lf 117443) (lf 117443)) (node (lf 219445) (lf 8594763776269324) (lf 219445) (lf 219445))) (node (node (lf 8104935922943110) (lf 8947707548285968) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8950050334534830) (lf 12806265531420) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 121453) (lf 8951010109725742) (lf 121453) (lf 121453)) (node (lf 215971) (lf 12113720401934) (lf 215971) (lf 215971)))) (node (node (node (lf 7048439728771716) (lf 11841668929566) (lf 8315628749348902) (lf 7048439728771716)) (node (lf 32128196239) (lf 8881049655355408) (lf 32128196239) (lf 32128196239)) (node (lf 14321487285390) (lf 7471477617092638) (lf 14321487285390) (lf 14321487285390)) (node (lf 31780455) (lf 8739493974675520) (lf 31780455) (lf 31780455))) (node (node (lf 28097979023) (lf 17068649934900) (lf 28097979023) (lf 28097979023)) (node (lf 10844765592773668) (lf 6415945641256984) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 56994457) (lf 7471478959269928) (lf 56994457) (lf 56994457)) (node (lf 6886012574028577854) (lf 12255710962736) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 9998687764228108) (lf 17350636927096) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 66415277) (lf 14589757504540) (lf 66415277) (lf 66415277)) (node (lf 64344805) (lf 7473266202549292) (lf 64344805) (lf 64344805)) (node (lf 222127) (lf 8385169370662924) (lf 222127) (lf 222127))) (node (node (lf 14107828777) (lf 8737563386861584) (lf 14107828777) (lf 14107828777)) (node (lf 11428729413) (lf 17479744648220) (lf 11428729413) (lf 11428729413)) (node (lf 66969323) (lf 8738942608244788) (lf 66969323) (lf 66969323)) (node (lf 221567) (lf 8600948797657102) (lf 221567) (lf 221567))))) (node (node (node (node (lf 99987) (lf 17480957361168) (lf 12251964662804) (lf 99987)) (node (lf 8245948290520738) (lf 7471475738044432) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5911824443228325896) (lf 17070110579740) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32005791920) (lf 8949636793922614) (lf 32005791920) (lf 32005791920))) (node (node (lf 19364385924) (lf 17338547062302) (lf 8176266991667248) (lf 19364385924)) (node (lf 46489261) (lf 6132958833949720) (lf 46489261) (lf 46489261)) (node (lf 109267) (lf 8949633572697118) (lf 109267) (lf 109267)) (node (lf 17345851961) (lf 17344184227912) (lf 17345851961) (lf 17345851961))) (node (node (lf 12389946041476) (lf 17343529416762) (lf 12389946041476) (lf 12389946041476)) (node (lf 13081309170838) (lf 12802243720216) (lf 13081309170838) (lf 13081309170838)) (node (lf 128723) (lf 11980294347820) (lf 128723) (lf 128723)) (node (lf 220441) (lf 8595175556261896) (lf 220441) (lf 220441))) (node (node (lf 18979) (lf 10877012555792) (lf 18979) (lf 18979)) (node (lf 8471207455) (lf 13766999693340) (lf 8471207455) (lf 8471207455)) (node (lf 119401) (lf 8738254608165934) (lf 119401) (lf 119401)) (node (lf 218453) (lf 15961736376332) (lf 218453) (lf 218453)))) (node (node (node (lf 43848327) (lf 26212341784) (lf 6203878945082404) (lf 43848327)) (node (lf 45438605) (lf 7260781820802064) (lf 45438605) (lf 45438605)) (node (lf 20748875) (lf 8948396622106654) (lf 20748875) (lf 20748875)) (node (lf 16271059509) (lf 8951423500331062) (lf 16271059509) (lf 16271059509))) (node (node (lf 27824824975) (lf 17065558470700) (lf 13494552397886) (lf 27824824975)) (node (lf 50684561) (lf 6766964731039768) (lf 50684561) (lf 50684561)) (node (lf 48729) (lf 17063668127774) (lf 48729) (lf 48729)) (node (lf 33355371) (lf 17345794844748) (lf 33355371) (lf 33355371))) (node (node (lf 41758343) (lf 17343530989632) (lf 41758343) (lf 41758343)) (node (lf 8739121689) (lf 8739488605966360) (lf 8739121689) (lf 8739121689)) (node (lf 48719) (lf 7471616935095340) (lf 48719) (lf 48719)) (node (lf 208165) (lf 7331836686534664) (lf 208165) (lf 208165))) (node (node (lf 8034428933981316) (lf 6062589015505936) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 34276212383) (lf 17340694551580) (lf 34276212383) (lf 34276212383)) (node (lf 29153899) (lf 8950048037044270) (lf 29153899) (lf 29153899)) (node (lf 200035) (lf 8601223407130636) (lf 200035) (lf 200035)))) (node (node (node (lf 22720877189) (lf 25812566044) (lf 8597240898675748) (lf 22720877189)) (node (lf 14910510631) (lf 8880225021628432) (lf 14910510631) (lf 14910510631)) (node (lf 5984586550283110412) (lf 7048852832017438) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 34021427893) (lf 17479744657466) (lf 34021427893) (lf 34021427893))) (node (node (lf 4464137) (lf 17065826906158) (lf 4464137) (lf 4464137)) (node (lf 8527424342803602) (lf 8948670694709272) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 102039) (lf 6556135522326568) (lf 102039) (lf 102039)) (node (lf 13378874296031324) (lf 12113440169996) (lf 13378874296031324) (lf 13378874296031324))) (node (node (lf 79387) (lf 34142485580) (lf 79387) (lf 79387)) (node (lf 49108635) (lf 8953893374980120) (lf 49108635) (lf 49108635)) (node (lf 118467) (lf 8950047768608812) (lf 118467) (lf 118467)) (node (lf 214327) (lf 10189287729164) (lf 214327) (lf 214327))) (node (node (lf 14103629349) (lf 7470651104317456) (lf 14103629349) (lf 14103629349)) (node (lf 8949980942916766) (lf 14180660309020) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 12815647313020972) (lf 8883527583068206) (lf 12815647313020972) (lf 12815647313020972)) (node (lf 211325) (lf 14312731078670) (lf 211325) (lf 211325)))) (node (node (node (lf 40704651) (lf 13424498599966) (lf 15965226037286) (lf 40704651)) (node (lf 6589012521) (lf 8954167179147280) (lf 6589012521) (lf 6589012521)) (node (lf 107089) (lf 6556821374921758) (lf 107089) (lf 107089)) (node (lf 66974455) (lf 14594320930880) (lf 66974455) (lf 66974455))) (node (node (lf 14317311563912) (lf 14182432414774) (lf 14317311563912) (lf 14317311563912)) (node (lf 47539861) (lf 12389926856728) (lf 47539861) (lf 47539861)) (node (lf 65385161) (lf 7050091124785192) (lf 65385161) (lf 65385161)) (node (lf 34291441343) (lf 28371386436) (lf 34291441343) (lf 34291441343))) (node (node (lf 25677344399) (lf 17488621141116) (lf 25677344399) (lf 25677344399)) (node (lf 33871718572) (lf 11842310131740) (lf 33871718572) (lf 33871718572)) (node (lf 62245573) (lf 8740315924047916) (lf 62245573) (lf 62245573)) (node (lf 216393) (lf 8314938064915468) (lf 216393) (lf 216393))) (node (node (lf 31319216807) (lf 6415532250651664) (lf 31319216807) (lf 31319216807)) (node (lf 15696546595972) (lf 14594320924700) (lf 15696546595972) (lf 15696546595972)) (node (lf 66969295) (lf 8880229853466676) (lf 66969295) (lf 66969295)) (node (lf 26210220048) (lf 6274108103346196) (lf 26210220048) (lf 26210220048)))))) (node (node (node (node (node (lf 75397) (lf 13426105548816) (lf 6907564244618260) (lf 75397)) (node (lf 15966585310372) (lf 7259957187075088) (lf 15966585310372) (lf 15966585310372)) (node (lf 52792967) (lf 14183076237340) (lf 52792967) (lf 52792967)) (node (lf 62773969) (lf 7473267276291124) (lf 62773969) (lf 62773969))) (node (node (lf 53288587) (lf 13426109218846) (lf 8597104265027626) (lf 53288587)) (node (lf 8737021457) (lf 12527360030744) (lf 8737021457) (lf 8737021457)) (node (lf 54894281) (lf 7471615056047134) (lf 54894281) (lf 54894281)) (node (lf 66973415) (lf 8739906291539008) (lf 66973415) (lf 66973415))) (node (node (lf 7400970914441363) (lf 17343528368182) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64318101) (lf 8949220450527256) (lf 64318101) (lf 64318101)) (node (lf 63069) (lf 8739490753450024) (lf 63069) (lf 63069)) (node (lf 17557085609150) (lf 6202088480577544) (lf 17557085609150) (lf 17557085609150))) (node (node (lf 13078081645710) (lf 6343651677450256) (lf 13078081645710) (lf 13078081645710)) (node (lf 8740697631) (lf 22568521756) (lf 8740697631) (lf 8740697631)) (node (lf 29151847) (lf 8954170937243692) (lf 29151847) (lf 29151847)) (node (lf 218445) (lf 8174475453420556) (lf 218445) (lf 218445)))) (node (node (node (lf 37032581) (lf 13421544225816) (lf 19897806868) (lf 37032581)) (node (lf 6588487181) (lf 6767925729979408) (lf 6588487181) (lf 6588487181)) (node (lf 31327621829) (lf 17483234322460) (lf 31327621829) (lf 31327621829)) (node (lf 64874163) (lf 8738942876680246) (lf 64874163) (lf 64874163))) (node (node (lf 73231) (lf 17476666063902) (lf 16791208257584) (lf 73231)) (node (lf 50684591) (lf 7047752515075096) (lf 50684591) (lf 50684591)) (node (lf 15725791765) (lf 8738939655454750) (lf 15725791765) (lf 15725791765)) (node (lf 6777925770114281528) (lf 8740319682144328) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 14592728181380) (lf 25812572224) (lf 14592728181380) (lf 14592728181380)) (node (lf 8668436843023510) (lf 8949632767390744) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 17209452237978) (lf 8948810818018348) (lf 17209452237978) (lf 17209452237978)) (node (lf 218397) (lf 8174062599686152) (lf 218397) (lf 218397))) (node (node (lf 87715) (lf 12526286288912) (lf 87715) (lf 87715)) (node (lf 17062194719) (lf 17340426115100) (lf 17062194719) (lf 17062194719)) (node (lf 61197993) (lf 12805196510254) (lf 61197993) (lf 61197993)) (node (lf 217431) (lf 8316587332369420) (lf 217431) (lf 217431)))) (node (node (node (lf 52252295) (lf 17068642594840) (lf 6204153822991396) (lf 52252295)) (node (lf 62216845) (lf 7050087903559696) (lf 62216845) (lf 62216845)) (node (lf 10354461197) (lf 6767240414255134) (lf 10354461197) (lf 10354461197)) (node (lf 33484564181) (lf 7472306008916026) (lf 33484564181) (lf 33484564181))) (node (node (lf 27824823943) (lf 12805219316782) (lf 27824823943) (lf 27824823943)) (node (lf 5516420955041973266) (lf 6133920906631192) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 42519) (lf 8880639217540126) (lf 42519) (lf 42519)) (node (lf 66451131) (lf 8740320487450702) (lf 66451131) (lf 66451131))) (node (node (lf 6565385) (lf 17069324955720) (lf 6565385) (lf 6565385)) (node (lf 16257413673) (lf 17062862821400) (lf 16257413673) (lf 16257413673)) (node (lf 112856) (lf 7049679344792620) (lf 112856) (lf 112856)) (node (lf 220461) (lf 6202226456402956) (lf 220461) (lf 220461))) (node (node (lf 24607806119) (lf 6766276462525456) (lf 24607806119) (lf 24607806119)) (node (lf 34275686063) (lf 13768073439260) (lf 34275686063) (lf 34275686063)) (node (lf 62248619) (lf 14591905011758) (lf 62248619) (lf 62248619)) (node (lf 218023) (lf 8314800894396430) (lf 218023) (lf 218023)))) (node (node (node (lf 27022140041) (lf 27700010012) (lf 22045290532) (lf 27022140041)) (node (lf 25682075279) (lf 17336668035088) (lf 25682075279) (lf 25682075279)) (node (lf 6020685853485732878) (lf 8948808938970142) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8883537143507124) (lf 8881055292500026) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 12853769) (lf 17480965225518) (lf 12853769) (lf 12853769)) (node (lf 7126927893) (lf 7048852026711064) (lf 7126927893) (lf 7126927893)) (node (lf 31765077) (lf 7470929203451944) (lf 31765077) (lf 31765077)) (node (lf 66443997) (lf 18824085004) (lf 66443997) (lf 66443997))) (node (node (lf 41760395) (lf 17345008171086) (lf 41760395) (lf 41760395)) (node (lf 66421435) (lf 12390725860380) (lf 66421435) (lf 66421435)) (node (lf 124611) (lf 8880228779724844) (lf 124611) (lf 124611)) (node (lf 215355) (lf 8595176093132812) (lf 215355) (lf 215355))) (node (node (lf 7663276581) (lf 6415394811697168) (lf 7663276581) (lf 7663276581)) (node (lf 11267803901882416) (lf 13219120837660) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 62245549) (lf 8738255413472308) (lf 62245549) (lf 62245549)) (node (lf 221565) (lf 8175850111400974) (lf 221565) (lf 221565))))) (node (node (node (node (lf 75399) (lf 14182422453264) (lf 8315214016566292) (lf 75399)) (node (lf 87595) (lf 8948807059921936) (lf 87595) (lf 87595)) (node (lf 102985) (lf 17481623703580) (lf 102985) (lf 102985)) (node (lf 62759601) (lf 8951423231895604) (lf 62759601) (lf 62759601))) (node (node (lf 72205) (lf 26213914654) (lf 16240641863722) (lf 72205)) (node (lf 8737018385) (lf 20421031960) (lf 8737018385) (lf 8737018385)) (node (lf 54894225) (lf 6768202486936606) (lf 54894225) (lf 54894225)) (node (lf 127609) (lf 8881056097806400) (lf 127609) (lf 127609))) (node (node (lf 11422413333) (lf 13426116558906) (lf 11422413333) (lf 11422413333)) (node (lf 7664854567) (lf 7260508016634904) (lf 7664854567) (lf 7664854567)) (node (lf 38427) (lf 8739903070313512) (lf 38427) (lf 38427)) (node (lf 17346916929) (lf 9639013914632) (lf 17346916929) (lf 17346916929))) (node (node (lf 8139281) (lf 7047339124469776) (lf 8139281) (lf 8139281)) (node (lf 17062723127) (lf 17339889242140) (lf 17062723127) (lf 17062723127)) (node (lf 64869095) (lf 7471479764576302) (lf 64869095) (lf 64869095)) (node (lf 215375) (lf 6908250365648908) (lf 215375) (lf 215375)))) (node (node (node (lf 39131781) (lf 13424765463576) (lf 7331838297147412) (lf 39131781)) (node (lf 14641550861) (lf 7471613176998928) (lf 14641550861) (lf 14641550861)) (node (lf 31327621769) (lf 6063278089326622) (lf 31327621769) (lf 31327621769)) (node (lf 16271074901) (lf 14592978753590) (lf 16271074901) (lf 16271074901))) (node (node (lf 10615537167) (lf 13423427475496) (lf 7331842323679282) (lf 10615537167)) (node (lf 46488233) (lf 8736602387921944) (lf 46488233) (lf 46488233)) (node (lf 6128982939130169364) (lf 7261745772531742) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33484826840) (lf 8953899817431112) (lf 33484826840) (lf 33484826840))) (node (node (lf 14433815) (lf 14594320924707) (lf 14433815) (lf 14433815)) (node (lf 16255315509) (lf 7472301445513240) (lf 16255315509) (lf 16255315509)) (node (lf 24422941) (lf 7471479496140844) (lf 24422941) (lf 24422941)) (node (lf 215327) (lf 8174200038640648) (lf 215327) (lf 215327))) (node (node (lf 5263726381306497570) (lf 19347290128) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25954186911) (lf 12805191785500) (lf 25954186911) (lf 25954186911)) (node (lf 33481411273) (lf 8879266975478830) (lf 33481411273) (lf 33481411273)) (node (lf 212315) (lf 13487841511436) (lf 212315) (lf 212315)))) (node (node (node (lf 9808650761) (lf 26213891100) (lf 6697147352768548) (lf 9808650761)) (node (lf 8468586027) (lf 8738937776406544) (lf 8468586027) (lf 8468586027)) (node (lf 14651005453) (lf 7470927861274654) (lf 14651005453) (lf 14651005453)) (node (lf 34022484709) (lf 7472855764734010) (lf 34022484709) (lf 34022484709))) (node (node (lf 7259957204161670) (lf 13770113454126) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25146254995) (lf 6767239608948760) (lf 25146254995) (lf 25146254995)) (node (lf 6165082517612825622) (lf 8951420279105566) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65922747) (lf 8953900622737486) (lf 65922747) (lf 65922747))) (node (node (lf 5047131659050690568) (lf 28496930892) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 11052161375425562) (lf 8739900922829848) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 118501) (lf 8949635451745324) (lf 118501) (lf 118501)) (node (lf 211253) (lf 7328126371634188) (lf 211253) (lf 211253))) (node (node (lf 8104935923207842) (lf 7469963909544976) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 34275683999) (lf 17066620905500) (lf 34275683999) (lf 34275683999)) (node (lf 65918635) (lf 7473266470984750) (lf 65918635) (lf 65918635)) (node (lf 211321) (lf 12113701527566) (lf 211321) (lf 211321)))) (node (node (node (lf 7048438653193348) (lf 33874049052) (lf 12116922753062) (lf 7048438653193348)) (node (lf 32123999887) (lf 8880637338491920) (lf 32123999887) (lf 32123999887)) (node (lf 32132404879) (lf 7049265148880926) (lf 32132404879) (lf 32132404879)) (node (lf 126583) (lf 8954172816291898) (lf 126583) (lf 126583))) (node (node (lf 28089589389) (lf 14182431890484) (lf 28089589389) (lf 28089589389)) (node (lf 15718443557) (lf 8737701899557912) (lf 15718443557) (lf 15718443557)) (node (lf 31765017) (lf 6556272961281064) (lf 31765017) (lf 31765017)) (node (lf 17347440239) (lf 16787447004692) (lf 17347440239) (lf 17347440239))) (node (node (lf 12803069781130) (lf 17345813477460) (lf 12803069781130) (lf 12803069781130)) (node (lf 50686637) (lf 13765120637980) (lf 50686637) (lf 50686637)) (node (lf 27576869) (lf 17065547175980) (lf 27576869) (lf 27576869)) (node (lf 211265) (lf 6203738284902412) (lf 211265) (lf 211265))) (node (node (lf 14107824677) (lf 11839097296912) (lf 14107824677) (lf 14107824677)) (node (lf 102083) (lf 14593515615260) (lf 102083) (lf 102083)) (node (lf 17074804303) (lf 8949636525487156) (lf 17074804303) (lf 17074804303)) (node (lf 215423) (lf 8598474896476174) (lf 215423) (lf 215423))))) (node (node (node (node (lf 83595) (lf 17068640497680) (lf 12114525708308) (lf 83595)) (node (lf 25144679083) (lf 7049263269832720) (lf 25144679083) (lf 25144679083)) (node (lf 14114132549) (lf 33855412252) (lf 14114132549) (lf 14114132549)) (node (lf 32005804240) (lf 6768205708162102) (lf 32005804240) (lf 32005804240))) (node (node (lf 10346576397) (lf 14594742986782) (lf 16241447170096) (lf 10346576397)) (node (lf 23802501801) (lf 17337741752344) (lf 23802501801) (lf 23802501801)) (node (lf 107153) (lf 7471889933956126) (lf 107153) (lf 107153)) (node (lf 17345866297) (lf 8954173621598272) (lf 17345866297) (lf 17345866297))) (node (node (lf 28628560517) (lf 14594750326842) (lf 28628560517) (lf 28628560517)) (node (lf 5588619561984085014) (lf 8949357889481752) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 113355) (lf 6556273498151980) (lf 113355) (lf 113355)) (node (lf 215313) (lf 10188750858248) (lf 215313) (lf 215313))) (node (node (lf 17054233) (lf 8736188997316624) (lf 17054233) (lf 17054233)) (node (lf 8471211567) (lf 12530044393500) (lf 8471211567) (lf 8471211567)) (node (lf 62770855) (lf 6767929756511278) (lf 62770855) (lf 62770855)) (node (lf 212309) (lf 12113451966476) (lf 212309) (lf 212309)))) (node (node (node (lf 51726981) (lf 13765812719640) (lf 8600949602963476) (lf 51726981)) (node (lf 14641547789) (lf 6768200607888400) (lf 14641547789) (lf 14641547789)) (node (lf 8177645701663880) (lf 7470652983365662) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16808995413) (lf 7473267544726582) (lf 16808995413) (lf 16808995413))) (node (node (lf 23526186631) (lf 17339899508776) (lf 27950882872) (lf 23526186631)) (node (lf 25950507665) (lf 6133646028722200) (lf 25950507665) (lf 25950507665)) (node (lf 8600134121530516) (lf 8950595645378590) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128635) (lf 17344989535308) (lf 128635) (lf 128635))) (node (node (lf 48050839) (lf 17068242825280) (lf 48050839) (lf 48050839)) (node (lf 7664849433) (lf 13764316401688) (lf 7664849433) (lf 7664849433)) (node (lf 113365) (lf 7049404466883628) (lf 113365) (lf 113365)) (node (lf 198949) (lf 16236078460936) (lf 198949) (lf 198949))) (node (node (lf 6345029317903492) (lf 17336668010512) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 34276212407) (lf 14179586563100) (lf 34276212407) (lf 34276212407)) (node (lf 33481396905) (lf 7472304398303278) (lf 33481396905) (lf 33481396905)) (node (lf 221531) (lf 8600948529221644) (lf 221531) (lf 221531)))) (node (node (node (lf 22722974343) (lf 24470383644) (lf 12116673191972) (lf 22722974343)) (node (lf 14911036967) (lf 7261743893483536) (lf 14911036967) (lf 14911036967)) (node (lf 5984585725245949964) (lf 6415534129699870) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 33484556981) (lf 14593515624506) (lf 33484556981) (lf 33484556981))) (node (node (lf 74257) (lf 14182430317614) (lf 74257) (lf 74257)) (node (lf 8527424343074466) (lf 7470927055968280) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 111255) (lf 6133923054114856) (lf 111255) (lf 111255)) (node (lf 6849983639570143324) (lf 8954181137791096) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 14863981684872) (lf 33865660492) (lf 14863981684872) (lf 14863981684872)) (node (lf 11056284544029722) (lf 8881050729097240) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 117411) (lf 7472304129867820) (lf 117411) (lf 117411)) (node (lf 220469) (lf 9776989740044) (lf 220469) (lf 220469))) (node (node (lf 6587436581) (lf 6063276210278416) (lf 6587436581) (lf 6587436581)) (node (lf 8950050334534814) (lf 13218583964700) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 16805844557) (lf 8740316192483374) (lf 16805844557) (lf 16805844557)) (node (lf 221561) (lf 8386131711779854) (lf 221561) (lf 221561)))) (node (node (node (lf 11278859) (lf 13423424854046) (lf 12116941627430) (lf 11278859)) (node (lf 8386960926004390) (lf 8951418400057360) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 16383207117966) (lf 8738115021727774) (lf 16383207117966) (lf 16383207117966)) (node (lf 31780407) (lf 8880231464079424) (lf 31780407) (lf 31780407))) (node (node (lf 12114126772360) (lf 12806293058614) (lf 12114126772360) (lf 12114126772360)) (node (lf 10844765592773652) (lf 6556683130660888) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 111305) (lf 8738116363905064) (lf 111305) (lf 111305)) (node (lf 6886012574026480702) (lf 23912542258) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 81439) (lf 17350645315704) (lf 81439) (lf 81439)) (node (lf 25818654892) (lf 17063668104220) (lf 25818654892) (lf 25818654892)) (node (lf 61196997) (lf 8739903607184428) (lf 61196997) (lf 61196997)) (node (lf 211273) (lf 11288818239500) (lf 211273) (lf 211273))) (node (node (lf 14105727497) (lf 8878300876265488) (lf 14105727497) (lf 14105727497)) (node (lf 15696547384002) (lf 13769684058140) (lf 15696547384002) (lf 15696547384002)) (node (lf 62772943) (lf 8879680097648692) (lf 62772943) (lf 62772943)) (node (lf 203137) (lf 16786644854798) (lf 203137) (lf 203137))))) (node (node (node (node (lf 6836920372497540) (lf 20410284056) (lf 13076581085204) (lf 6836920372497540)) (node (lf 8245123388097674) (lf 8738113142679568) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 5912387943877872648) (lf 17344989535260) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32004743344) (lf 7050093003833398) (lf 32004743344) (lf 32004743344))) (node (node (lf 11839114384516) (lf 17339227109406) (lf 8599304093605936) (lf 11839114384516)) (node (lf 25950510761) (lf 6344065068055576) (lf 25950510761) (lf 25950510761)) (node (lf 108227) (lf 7050089782607902) (lf 108227) (lf 108227)) (node (lf 6777925770117435480) (lf 17481623705672) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14588969297028) (lf 17479754382394) (lf 14588969297028) (lf 14588969297028)) (node (lf 16930540709030) (lf 7260782894543896) (lf 16930540709030) (lf 16930540709030)) (node (lf 108187) (lf 7259960945171500) (lf 108187) (lf 108187)) (node (lf 211229) (lf 10188769732616) (lf 211229) (lf 211229))) (node (node (lf 20003) (lf 11564209944592) (lf 20003) (lf 20003)) (node (lf 17062196783) (lf 23105394716) (lf 17062196783) (lf 17062196783)) (node (lf 16267907625) (lf 8878992097569838) (lf 16267907625) (lf 16267907625)) (node (lf 221525) (lf 16236615331852) (lf 221525) (lf 221525)))) (node (node (node (lf 52236935) (lf 14178129583128) (lf 11429459545124) (lf 52236935)) (node (lf 62216875) (lf 7471888054907920) (lf 62216875) (lf 62216875)) (node (lf 61710027) (lf 6133921711937566) (lf 61710027) (lf 61710027)) (node (lf 16807938645) (lf 8883528656810038) (lf 16807938645) (lf 16807938645))) (node (node (lf 27829019279) (lf 17068647837740) (lf 8599306777960516) (lf 27829019279)) (node (lf 91699) (lf 7470652178059288) (lf 91699) (lf 91699)) (node (lf 61017) (lf 17338547083294) (lf 61017) (lf 61017)) (node (lf 33355323) (lf 17483234322508) (lf 33355323) (lf 33355323))) (node (node (lf 48053911) (lf 17480559688768) (lf 48053911) (lf 48053911)) (node (lf 16257413685) (lf 8880226095370264) (lf 16257413685) (lf 16257413685)) (node (lf 65119) (lf 8738254339730476) (lf 65119) (lf 65119)) (node (lf 208167) (lf 8176261622958088) (lf 208167) (lf 208167))) (node (node (lf 8034429470852228) (lf 6132957760207888) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 25684700847) (lf 17478134029340) (lf 25684700847) (lf 25684700847)) (node (lf 28628523) (lf 7472854154121262) (lf 28628523) (lf 28628523)) (node (lf 209251) (lf 16236620601356) (lf 209251) (lf 209251)))) (node (node (node (lf 22722974341) (lf 26222821404) (lf 12254112146468) (lf 22722974341)) (node (lf 14910510607) (lf 8950593766330384) (lf 14910510607) (lf 14910510607)) (node (lf 14918915655) (lf 11978415299614) (lf 14918915655) (lf 14918915655)) (node (lf 34021419701) (lf 7473268081597498) (lf 34021419701) (lf 34021419701))) (node (node (lf 6581132809) (lf 17068648362030) (lf 6581132809) (lf 6581132809)) (node (lf 92725) (lf 6345164579691544) (lf 92725) (lf 92725)) (node (lf 126615) (lf 6767241756432424) (lf 126615) (lf 126615)) (node (lf 13378667733375068) (lf 16236615345676) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 8141339) (lf 14596229081166) (lf 8141339) (lf 8141339)) (node (lf 65894059) (lf 8954168252889112) (lf 65894059) (lf 65894059)) (node (lf 118435) (lf 13767000756268) (lf 118435) (lf 118435)) (node (lf 219447) (lf 6695219986180108) (lf 219447) (lf 219447))) (node (node (lf 7663276583) (lf 8737288508952592) (lf 7663276583) (lf 7663276583)) (node (lf 98881) (lf 14592978742300) (lf 98881) (lf 98881)) (node (lf 12814616116631596) (lf 8953896327770158) (lf 12814616116631596) (lf 12814616116631596)) (node (lf 212349) (lf 15962004811790) (lf 212349) (lf 212349)))) (node (node (node (lf 44898955) (lf 12528863702046) (lf 16789866080294) (lf 44898955)) (node (lf 8737021485) (lf 10878086297624) (lf 8737021485) (lf 8737021485)) (node (lf 10892384841) (lf 6767927609027614) (lf 10892384841) (lf 10892384841)) (node (lf 65400551) (lf 17068231530560) (lf 65400551) (lf 65400551))) (node (node (lf 13381139) (lf 14594749278262) (lf 13381139) (lf 13381139)) (node (lf 64318131) (lf 7260370577680408) (lf 64318131) (lf 64318131)) (node (lf 56988313) (lf 13216708067368) (lf 56988313) (lf 56988313)) (node (lf 34291182830) (lf 27950884432) (lf 34291182830) (lf 34291182830))) (node (node (lf 21381065870) (lf 10464695169040) (lf 21381065870) (lf 21381065870)) (node (lf 33873291436) (lf 11979749609500) (lf 33873291436) (lf 33873291436)) (node (lf 62245541) (lf 8881053413451820) (lf 62245541) (lf 62245541)) (node (lf 211277) (lf 8385306809617420) (lf 211277) (lf 211277))) (node (node (lf 31317118601) (lf 6556269740055568) (lf 31317118601) (lf 31317118601)) (node (lf 101959) (lf 17068231524380) (lf 101959) (lf 101959)) (node (lf 66969263) (lf 14592710318132) (lf 66969263) (lf 66969263)) (node (lf 13421542128656) (lf 11289873106964) (lf 13421542128656) (lf 13421542128656)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36d59af5be99b666b89c626b89aa16399be8c999ba27b89f627899c255a99ce0ca893208693ae8d1a30e676634767199d219d825a33b8a7e35f87368d18dea3f48fde3f58faa3e78e323d28d4e0a7882a267634767199d238499d68bfca72188c92e2a4458f0cb89f655a41ff188862e07f858d66bd6fa66da34e66b99da1de8a8e28c8a3638099b326f830166bd9c66748cee29fa2566758d7229a8e1266b93ae0ca956a099a32666e873637a8fd23f68fd63f08fba3b28db68d48c5631ba34666c59af67199d289599d63848a6a35c8a7e33b99ae66e873637a8fd23f58fba36d8c6e67399cb24ba1f166bd9c6674a2566758e1235c8a7e33b82d28c9875e099830655a814e05d817a66b99ca1d28be637a8fd23f88fd63e38f9e3c88a068bf8c6e29b99cd8d4c58286b634f5be99be0cca32e4eb634b1e4a1a58d1d9ce24e8a6e25bc23225b62ff2a2a1de23ea2fe67048f324788f18d0cd02357633f2d48ad6362cbc23628dd1671d9c655a96fa0ca93ae8cec9f28cb63372bc8371890e2423f463331daa33201d83098ccc76a8b7a2320b2803d671d9c66178a028b096f98cbc92e2a559c76718a0235789be0aa82b201499c635789be3568a8e2a58b6228d892e0bf8076037632b26fa3271d7a1a5857c7ea85761fb24ea1f98c8c03e8c7c2ce0bf4e6b3ba8e698c6c782869631727c8a8e0998a9628d82fe07982b13aecfaa3ae62538948fd18c4cbfa239630f1de8e0229283018c2cd963648ad58c1c02a05163032508d92314496724e896d16ac93a259420708185a98bfc80223462fb1e880eb2ff8e09039c0e600180e9898cb5289862f728988ca3d78fc23c64c9f3248cae2b54c8b33e8c8a3278d828bb62f335d8db58bbcdfe8bacbea2fc8ad58b9ca020aa62e319686258b7c76a8b6c27e0c062d7280a25d8b4c2ce05882fd3b0ceea3b062cf27e8b6235962cb89f8f2d8b1cb8e10f62c32a5831624b93ad8afcfd63f462bb340827e8adc59219062b329f8cf21c78de98abca7e33c874e37a59c767199ce8aac9e629b8a8d8a9ccf21c7a28589ccfc23ef626b3f1a28a2564f333cc8db63ea8fc5671cc565bea26a676a27227c99c6617a26e2a38a9628da2a655a892e0ca93ad8a9c2660aa8302183875e1be59c75bea2a627c8a5e24c82be671895a27299c22a589260c593ad671ca7e3ca8f3a3cc8fd63dc8faa3d68fca39182ea89b99d635c99c6289889236f62a727c8a5e24c8212086956a0aa82a22a589be02488fa6718d662ce885e67089ca1fa89528a8c8428a7cf2e8a6cfc23bc629716086a58a4ca02899628b3ea8f3189cd9be89a99da5bea28a66d871e89c628b5be99be0c6985e8a2a28f1e0827e869628b1bd8ca61bb62732978c5633ca2728a1ca7e35c8e168928dea8a0cfbe89fcfc23f6627b3cb8fc238d626b5be8cfa89a8d9a89d99be38087920c6985d89dcd9a33e8762380626b89aa273675a26f27ca25589ad6fa33e8da61bd86fa3248cae89a956a0c4985e1de89f23808a322a3626b33e915a4578a028988d65899c2660aa626333e8b462b58d962fa8dfd897c26e0aa625b3228c9e2b54e673dc8e65390cfc2390625729c8a8d894cfd63b7624f09b8d12190624b385a24735c8db5890cfd638f623f099a1a588eccfa88dccb22798d5d88cc2ce0c04b332cd8b32270622f366a22b3448e0135ac34a2cd8d69082cac22b2820a16d62272b28ab201e83a168cc42e1bf447b0d380fe11e8441371c48e3714e7368c8e71052cdca2bd8bd5050c1420028149888ca020ab621f26f82ad180c35218043fb1328b220fea205886c31654562175c6832a4ef460308186023e6621303c84b610a4dc7017814637186fd883c80e00f620b2f18ad535ac08e0e94d5b35689aa35a4e3b0b682d600f4dcf3f58f9d371cdce371a18d38ace2a38e47fb1f687f9881c0820e85a333ed8e913dfc01e0924e272a68e263df4b2b1f780862388b2a2064e873ed8e85151da32151854e66f5a3368c857266b62031f6806e2c287f587fc7da01b8b0a1fe4e833ec8e8187eca6e25b4f873e18bbd3e6cc4a16d4f8b3e28e773e68e7587dcba2045844187cca6e2788a89395cfd639561ef2c087ed069cafa37441a3068801a06961eb1a3866a1a49575879d43e5398c8253c61e33e98faa3b84efb3e38ef9877c9ee2498a89876c93a27889c1368c9f22a34d9f3688d9e2b548730b3803d202c80a20383a921ac8722698869875c496054a1d12e4cb962e48a4d874d53a0569555873c9fe0ac61cb3f08f2d871cf323ea8e45870c87a22a61bf3668e0586eca6e29c999986dca020ac61b33998f723f961af0b086a50adcba229342a30ad89ae0a861ab1ae811211044e713983a9869c2d20c061a31948706867c582189619b096821e0a7619716085ed864d1ea4798ad5281c9de19d8d4519ec93225e8a06256466719e8666713865a6fa467b59896261949605199c67a1999bcd863c0fa0408a4d16cc20616c43630ce8361) (ReplayFast.packedGroup 6 0x10a495f24c895d0d7c33a0d748cb29e88c9256c932256495324c8951258c9322584deb29f8de90bdca820bd4def29f8ded379ca7e3794df729f8df5235ca7a23548d329e88d1231ca7a23148cf29e88cd3a3ceea3a34edb3ba8ed93abceea3ab4f5f3dc8f5d3d4cf723d44e4f3dc8e4d3dacfb63da4f0b3e38f093d2cfaa3d24f6f3ea8fa53a9cfaa3a94f4f3f08f4d3c0cfc23c04ea33f08ea1311cfd63114f5b3f58f593b1cfd63b14a9b3ec8a99311cf923114a9b3dd8a993dacf7a2a64a273db8a253d9cf662894f633d88a253d7cf6a2894f5b3d68a253d3cf5e289499f3d3899d3d5cf562674f4b3d2899d3d4cf522674f473d1899d8fdc2660c04df329f8df1281ccee2816397280a3f5881c9fe90142070d4820586ac34a8814f9b0d48f99202c34a202437f0d1837d0dec3460de47ef1f687ed314c94231449470d3a1a9083c94608343730d183710ddc3460dd436f0d1836d0e9c34a0e943ab0d283a910dc34e10d43a30d283a10e7c34a0e7439b0d2839925ac93a25a497324e8971220c7e222047f31f687f11fdc7da1fd481b1f7881910ec34e10e44430d3844110fc34e10f45b70d485b516ec35216e45af0d485ad16cc35216c61b709ba1b5676c76e6766303341a3010fec34a0fe61f70d3a1f58cfcd5e356a39633da33d913c1760b4878a0c1644b8d88d45911c79e6176443360a3cd2f0cbc28d6643f26f82a990ee36a3964e3738da2aa908626b320a269908ce3690ca42190dca2e2a2643327ea3a190bc0ca099a1cd908ce3627ca42190acfca3c3cf723c3626b24c8a6a89a64273ce8fc9908c58e6a8a3e66ad9aae29a89ca2a588fa24b89166a993d66aa87ea02781268a6c802870883a8a68f018f8c26e0ab626b36d822289a4fbf33e8d5e3598c928984f2f8a7883538de3e66ad858e6ac8fbe5678f2e38d89e26ab4e3738d89ee6a84e371a580a22cf8e353cbe3a28f99ab61639ab23ef959e1a59aa20288b3e38d9aae29b8a8624ba3e138dc9de08691726a28f2e2668fc238d829d8e8c9222a55a8b2778c6e45c99bf55a8d4945cc9de29a99bd3efc9f66aca3e66ad8a6a1638a8e29b9aae6a989323ef9a8a0b08d762a5892e24589224f59aaa6a88a7a21ea3a22898eee3f58f593efcfbe2a5892e4f583168e4988d3efdab26ae8ce68f99ab63848fbe567858e1a5a38245c9aad907c63e36d51730caa1f224b93d53efdab26ae8ce68f99ab63848d72163917227189ea27f9aae6a88c6e2cf8fbe34f51738f99ab66ac91726ae641b3398e1235c8a6a31ca38636d61ef3e88d3d45cce1245c59bb3398e1235c89ce31b8d463efcfa23f08fbe66e517345c8a8e2a58a6e24b89226ab9aa605093d66a88c6e1fa81267d7a1ee7e059d708c99d5878e1e21f363370d1a335905cee61f3625389487cd3c5c9d62cf8d4d373cdce3c54ef73ea8ef5902cbca90263e78f9a413904a255394ceea394641327da2fe903c3320cb9305902cbc22b5640709980ca0a9640329ca3558ffcbda2ce8c3d8fecd821e8a39d3f4cd4e3e78fd629f8fd237a627f35f8a7e1cd8cf237a4ecb89f8ec98fdcd0235963f335f87368d463ef3298d598fac266154817621cc1f60bf80a602d82ca21c63e78ec8a72188a3e3567a3df0ca93d58f6cbfa37f8e0626d8d121e9817e23c63d719ca3d333b8d4d8f3c79e88a63cb2fe817a37f89b623c63c78ed8eed255c93225563c3200883d893ccfa35747871e1a24d8efc0ca24a81f58eec9fe03281fa07d80f60518062017886626e82a53cecf723ce4087021819d8edcfd63c562c70d3a2c58e2c74a8e263b329ca3af27d8a8d8eacd568c0a2618e9c932273822231e8a5e25663a32cf89d60278802241883d8e7cbfe381639b26b89be357639733f8b46355624f164a24d8e4c79288f638f09982fe0ac82aa05882264eb638b0e1862d25bc93a25b6387351863f18f8fbd8e0c9de29a89320868c6e256a37f55a8d4566fc93208699bd0e5c26e18e864226a93ae0e582ae08a803d88bc75688b463f3f08fa118ec63a26f863d8c8ce4e3dc8fc98c6cd768b6cc7236d59db3449e11675c26e674c9ea0aa59cf24c99bf31b895966bc78688b585f28da2d95bec0ca873556b8728fa14ebc0b6029803d457cc7a351458f5be858e617515b27da32d163d6fa66b915a457858e66f956a0ca93ae66b99c78b78a3618859bf09fa31a27da2560ac82aa1be822a8cc458f5be99ae09fa31a456915e66f86ee16383320cb93ae55a99c62a282b20aa80a602d81e6089a321671d9ae09f99c66748a362948a6e29ca2de0c099ce67599be1c0879e31b99da8decce68a16377189a3731a9a36f3ada36b3f08ec98d9c9321fa89518abcd728ab4eb33f58eb18d8e2be3e7635f2008f433f58f42267635b3418d0e2b5635724889ee2a14ee73ba8ee58d3cfe23c8cf8e3c85e133608e01670c1260269e1166bd6fa66b985f670985d8d1cc7235162c333b865e86759c30c4956a27da2c166eca6a66dcc6e)) (q (ReplayFast.packedGroup 6 0x2468a91994c25e2008746984664f27389d659d664b0c5931d991c3164c8664333b8ce65f2663f1dc81760c2663b98b8a8e98dc9aa26ba30d98cc9ee249886d98bca3628c877a66c877a380662b29f8a7a53866272f68dfd988c32a5105a8b33b9a89987c9ee2498a952fbca7a2008bed986cefa26759bf27399be25663a327ba3a18b0c25e8b066173b68f5577ac1c277a6613057a57f95f82f5815cc82815656729587ea95962c31cca2c1983cf5e3f2660b33ba5cd3aac95a3aa85ed96ccbb636e61973aaa19521acb6a24a8869844ccee3399c85843c9ae2a3610731ca5b16aae10e8448d2a8414ec30198e332c1837d352cd4a1d4873e63e4d4b62b87426ca482b20a87361d398b120ac7461cb874a64e467b24c867a3ca8f3e8728f4238a8fa20a7882a352495f05f81f520ccec23d5482737ca362353467b24c867a25788260a78e3238a8f423eb9aa9209c82620c8f423e78d49216ca562564847216884627066073398cee51a660385381c27fb65ff31e8a5693a65fb1fa895597de42689165f32968a6275d65ef31e9441912cd729128de997acce633b9c79979cce633b962d978c9d29368bb6977e28a3f18dbd976c7ea95865d72458a91974cec23fa65cf2738c6e296a4e93aacf3a3aa65cb59f87ea5a465c731e8c725ab65c3281a5bf8d8a27d96edbce31b9bd196dcfba8afa27d96ce3868c665af5938e12591636f0968e93160873633ca3f28db86253a1ce863a44913201891221b6423908886196acd721d0a38a8a08de9969c7460549fd58b3cd028b365a33938ed5093c68a8124243093800e090659f2238955966c676621659731b8d45964c9fa2d88861963cb220ea45a716985923355f7334c9f71962c9f28d0648f272a48d961e27236d658335ca26995fe4be23464ef35f873e37a642301687f984dc7e22935ab731ca4ed6acc7626abcbfe86f5aab2088d496a9cc828bc4b1b340a24e1db8d663808e0a32b8b1a8c25aa326f830d5cdc38e10343930e484092dbcb6e35953d71dba30a38043d30f4a135040c10227d8a8e8958a9629b9ab623e97366aba4226a9892e24889164f59aa26aa812627287ea9588c5631b818a6ac657b25985aa374822e2be87f50b3c03e061c2ce06182fd95dc14e0bf65733f582a195bc9f60aa656b0558e35959c95292288b9958ca56870a48a254655f89c8f45956cf5a3bf655735d8f59954c25e8aba54f33ca54b3d28fdd951cb021fb65432da892221b653f1a9a53b3b68fcd94dc1267e065331978d4594bc806239652b09b82b1286ca1a22c4bc32f28bc1949c87a3d6621f26aa21d948c0621fc651f280a43e946624b200a249946ca02945cb66359418b2d98d59060c182062803d10ac08210a63d72cfa3d5944c9be3594f872a68f85943ccfa359650b03182a1941cd82940ccfa37f64ff03182b193eccf291b64f726f82b193cc2660ac63df01e840d567c79e0c041035cd959e040a3dd93bc68a35162a31fa8a568a8895593ae37e25664e70a58d45938c25a196829d937ca7e0968cf23d48fe637964a79298fe1231c8c68d38de52cdc81a2cd864504fc0f604f64db296821e3208959151c546935cbaa30c64d3344879e38364cf1e4a4c5932c0da0078239931cd9a38064c33f7825a3d264bf3c88e6192ec99a35164b726d8d65314cd0a1668c512fbc99e3be883d21fcad621f8bee23964b328788b592bcfda89ca38992ac9de1a2a419929cf2223364a335c8ce6379646b87289518f4c02a08e629f17f8639210c842623e29e2544f8309da4692e4c04e04f801a03648df2e488de2204f6b19da3d138dc8022324b432d08f6a3e04ccf01687f1040daa633388fa38d959e15d97369289aa223f9aaa0c4988e05e81f607c80ba051a2d204089ba23a64a315d80ce2da81fa07d886a018a49f03d8145926c9f22a1649735c8dad333c92e33364938d388c5923c7ea25588a6922cf0a3cd5e6f0a49e6d921c8d28d38ded3cbca561fa8f2e25564833d78fe591fc9e2895647b08082fd91dc27200f6473339a46f35c8de969ac2fe0b487a9333d59e3338e726ac867669a97360c4988e8a3a2fe1bd646b165820d919cb021fd63cb1faa05d333d59e39c9ab2333959e87c9aae08697356aed56a2544ccf3339ab6336ca722a44ccf87c9aae2748c6e296895a3caa3b62a48a3228d973666e83126ae988e2a589aa26b89ee8f28dfe0bf9aa26aa8bda05388022344aa73368aa63334e7327c8a9514ac36239c8529918c87a232645f09c820d916e29e20e64573d08f29914c14e232640735f8de98f6caee1fd638b29aa2f1264c99234f4b0b01b8b0a0df499326488358cccd8237f624b21e88c5886c59218e621301a87f5866caee1fb4e3738d97353f5c05201689693f0c2823edc07e2704fb322988c63eae3b63bf4fa72808fbd3e4e3ca8f64f8f09fa3313deccf28e24f770c7a2193dcc6528654eeb274a199139ca6a892433f0cfa21110ac34a139438b0cf83890d0c342) (ReplayFast.packedGroup 6 0x33ba531222e2728728a622738c6e254a7a62228dad9f1c77680c67c310886a99efcfd60a94a1b18f8d4121bc71a1c39c39148c52221b9939244c9ee2444a0f36e8a0e286630b1dfa2192d3cb4e2d6a3099eeccee3399c559b2e6ca31c8c6e6f966cb6fb8c7a74761f71f7893e270413704c813600f5abb2739ab9167c59e083485b87d8859083c262083643f26aa43d257c552247895d0dce6ca0dc8b0637467b733988dd8dcc3520d28645253e172813894e85a486f1c3a3711fec86e2198aee1fe67b33608bfe37f515f273915d9ebcfda8da86a59eac9222a267a724c8a563d3588f43490d600f50af42c90ae00f4d536238835350cd4225f8d519e8cce62988c728a1679f37ca34e2335abb6ae8d51955c2c6955510309ba4fd43fd0fe440803d9e6d13e451803d02cc26a02c82a5237c9d629587ea31e88dd9e3c7129e3610f1e2a1a50c1c3060c28a368436797339872a8a167931caa78f3398a5631ba2859e2cc728e16787298a7831faa37d97fc9de087a5fd9dfc30a0c189ae9deca362a267771c487065f2677309f87960c2676f2988c6e1faa2f290989519dad3060c995359aac91a2a289a626b88ea29182fd97eca5697e63731c187126464b8311b8b8147bcd1247b62a3339a6a93adc5823ad60b70b1a3713cbc9ca8a84d4b2728f2d311c75282d482b3528dd620a493724d8c453ddc3263dd4eeb1968ee99d7ce1a9d74dc335c8dc10dbc0560db664f277a64d9d9c9f2893559f09f959d936c9d293666d7099a3253b0c9e29b546131848ec19d8ca72926675f35f87129d5675b09ba56d9d5cce637a67533438d068c2a2ea381637f31b88df8df8951043ca4e04388dd8e1cce68e1a2453ecc87a3ec674f0b482fd9d2c2660aca2d24eb674724f87de2808cfa2704f333208f3225667433f6a272891673f2788a6e16a673b0c590199cdd0360c590dd9ccccfa795672f1dd87d525ac7da2b38aaa27a896a16a8232332672b9098db19c9c31640b67230c590d99c7cd7e35c92399c6dffa81285c2801671729c8a928eb892e9c4e70e411831e3fe670f0c483163fc670b24aa6f19c1e70284784668406703112845a84b66ff39482e99bec93e1f7a6df344a6dd9bdcd8e29366f31f687de03289fe21966ef247a6e59badf1a7cf84527c166e71f887de8c465931f687de96466e3280893e1f78d029b7c26e27066db09f8649793ca0289343cb49487ea49a43b70f283b69b6a0c20f99e4d9b6c3b682866d729b896996fc1220499895370ce168ac46a31e3a4c51a7c6a2288869d36ccdb22838dc12e6cb9a68f81524f84b9b05781564f144df0428b9a1374f6b277a5be3da66d3522873251a666b74a8be67434147004814503fc0fe10d43772bc840601583758dbc3fe8db660f5ef97de1cd984d959d94a1fa993d91cc316529636f2c8807a0e961532cb839d3e0c2263e060f702083996dadb6a055940182dc72a1d39b2d815c0520374b8b01e83a12e1cb220e84b172e18b8a9838dbd148c72a1c7871263e407301c84c22c5838903cc0f21485e6b4c6938e0c49355797cd663578b463275e572808d653a1c2228154bbf01183612e0cae60128f8a2ef404b0128361148cb8212985223a18341137c4de10f5e47196a36d790c77299a42fb2f98ded076c2fa1f5406f01381da01b4bf72fd85da171a0b52fde0c6173a151204cbf620488e5215ce1291c4203272a565041c202041803d1fdc05a2bb88561fd55770e1874a83d43ef1a1865e1a295750edc3b60ec83da79743b779a83b683e43cb0f283d60f083ee79043cb0f283e20ee9e550f2c3ca79151ef47b91f28d666cf00c8016051668f0b78a4d7d4c1267d462c331ea2c132dc12e048945511ecb9a11e41a729d8cb606985a98b0e3a6088a1f73cf8eae17c494787d8b9a2518a4d82ecb9a10e43cb0f2a079100d79e5f885825f0436f100836d82cd8ee9a399113adc2c68b087323ad603378489aa8955ffb80ca0b282e85e27fe60b317785da80d6033855a032179a0b19b2cafe0dc4eb73ada36a1a766c7299812e0ba442b2cb84299b0ca6e2788a8d9afcbaa2ce8c41901cce690140f72848f4901bc0f604e4067019806e25a49672ab80122b4823a33289659aece623c88e5e2a081562008f4a28488c99adcaf633266b316a896601a82399abc92a2da886d9aace1235c8d468d88de59a9c74a9244063017806225a64932f9880221ea49237d66a33c8899d9a7e35a3824167059816e00f40bb02e80aa00f669b1d19fd1205c0f60674173205817223a486b03388699a5e27e667669390e86a509cc2ca09c83019a3c58264c668b24a81f9917c2ca91766870b18d768dc4ebf1cc825e8b082c63af8e660bd66831d7830599fcd4618f8dc199ee3a6088a19599de3f23b2a27d233c87a233654327ba54199cc9162fe88e62908e0591dc25a09598d109ec27a91d666f0c4999599ac1760c166670c499a1998c3164c5665f1faa65b049a5618dcc5821cca3728b06657))) (q (q (ReplayFast.packedGroup 6 0x31c8dad0bcc55a0bc831260042f30c4892e87c855a5fe82f2277a3a25eb97f25fb86766ab42f3156831224ba1f25fe8c6e27782562a08f9266b980635c8ce6939885637982f21d4a80e351868a1a582969e4a7e26d9680f2f68a5a24c8f9e3e88f423d6888a1ff887622f88e673d64e729689de9394f93156831224ba1f25fe8a5a27797ce35d8f926018ce61d08dea939cfda3f7a1ca3dba4e53e4c92e87c8d122a4a3a25fe97f228c97eea038f9237f8f1a5fda84f2f6a249a0cce0237f8bfe1e967935c197365e2678733ba7830978f419dbc25e0bd660b1dba7e5961c0c696162cb215a2caa2a658715d81f987eca5a3cc59cf2ea8c415c0cbaa9ba845e11aa1013c5ca5aa0c480f9618fd9156c3260c6820e156936d1e1d56a353455b08383220c68537456952d083c3220c683269e18786a138fde3db820e4bf89f64d7a7924d98a6e675823287ea7aa4d38c564d689d6a09420f1e1a84e3f78eba3db8fda89ca1ca35c872a33983220c6a78667299ce27d820e084822a089a8aa609a86a5d18f165ef866a097862e0e085365c580c60d9855a10245375efa3d63de98125dc85362034f1709b91025be97163c59811083c9f6a138fde3db8ce6942a25e5c0820e965c9ce965420f5c089f6a138fde3ae8f6e3f6a27235c872a33997be43490d6609971609786263dea86a8f5857e5dc9746604a1de24980b228d820ea2259cfa2e95251e1c31a0c98786673934e19a935e9b0a3a2a26480f27d892603287fa07ea3ba203813242ba60a62359cf45699cd5c0c68e19a97018f5c9d68f559cf1e183220c6950e19a8cee0c8831a0c992fe5478a628cba6c298789c6549a78254647870c683269e1a76e67589f6897821245693724d987862968c6e673a8c24d4676f0c8831a0c992fe0c8831a54c83220c699ae544a32e9b0a61e54789c6a23a76e54645fb17e8639a35c2560979629a34d84a60687ea60b4e0f7298e0e72d459f53a94ba1fa94cd0b5c2d6167658f031855a0ac841a102826a96368cf02f822a0a868cb6e9815650668c731ba2f1a30e4268bc47231c89b2905bc16e04d68bf3d78ed53c5c68e3c568bb2968c6e9e568b760488fe60d689ba269365a06c7eaa06a249a2cc06204e68af9758bfa392c91628b8a3223989b637f4a0f3928e523c28fce283624b23fa249a2aca5a67368a70c895099e1e7860c69792a29831a9e1982da29cc7219f8d1e9b08aa685c68a30579fd1a27ca5a8bc6897249a1f11e6cbfe1e6443310c86c192ec98292e67879b0a785a24d6fe1479345a11c982a1167879e1a78b1ef86f19e1e7860c9831a0c8936645695259e1e3a22738a56a24831a0c8950a546952e19fa78a9e1953233b99ae54368938e883260c6a892a25915a4d268979e4831a0c9867e27da8968cba89b273935a6ab934da25c9f619f8c6e66b981e4dc9aba4409721a24d36e60697a219f8c7a27d88de6ae8cee5c791025f1688f0c89525a22c0ca14d813607e681ba06a881a21c7eaa20c9ce2958951a1fc62e35083c21f3687b2be87ed264c9d6264687721e880223f815e2326873360a7b21e98e0199fccee99f686f15aa201a1aca6296c6867298a2f1a18ccba3258ad5300cc0224588eda17c91687c685b2008d49264c9523cda1ca3be8fa226468572e88881a14c902870684f1ca8855a12cef620d68473dba4b9a10c902232656b242887a95a62f79b0965d776c802776a2f56abccee9e1478f1e39aad908c9e287e620f1f7a20d707cc72707630b1a286766f257370e3a309244c9e201888b9201c90e20189ee9088911383c7ea733479b344879a38340eb344879a03a452f14b9735a0fcd1237f683b3d38e5905cc91a05c6837315a73da0cc21e3cc682f35c8d76726682b1cea539a09ccee19a8d45a08c87a9e967cb298a7c994ecd76298a539a07cd7e920a75da06cf223cd653f94fa2f1a05caaa2b38cc9a04caba2b38d1a87d5c1f31b9c1d93ac9ce93a680f2a082c635d8889a02c77603a668b192863a34285b5880c0ca9a2405b1fc87ee880805a2bb8419a01cc0e37f68031fa9641919e7a63f663db21e880279bcf4a3d84a0b1a286766f4439b0e6839e0228b3122ec9e287ea4663b043930e8808a19040ab02a839122bc8ae28288b978dde3679b484f213a3d9673c9ce67367ff05588c99b4e6d21d0874e51267fb5ac87ea5a0622b1dba2299fdcaa22b08cc578dc2960a69e3509dc63a192827616d67f33448e0979bde6e81165572a0a55597fe5fe8ab4b8f2e384399fbc68a84167eb8a28f619f9c57a1f567e329889de9f7cc6e97d99cd9f6cbb636c65ff2228fd97f5c7467f565a7068a5a505fcc0205f88ed13bc68a97f442f10b84ed6aecb3e29587ea6ae4b032c08861935cb3a93567d71d8a1bd8f7e3de10667d32a9a0499f3e5c6582653b9f2842294e67cb35da5b18f7e3de036653b94e86a9939cc6e93999cd901c74290157370d99735925cc6e2eda495931c76293165332ed812a22c4daf) (ReplayFast.packedGroup 6 0x3bc4ea53b871235f8a7e27c8e1603b8d0209f8c863f68dee37a8bda2628d663578b1a53193662d98b463158fba29882c294f8f5a15f887621e864219194d61e5891686a88ed321c4ea53b8e1603b8d0289c8b1b27c8d5e3158b19023c08e0e84b1b13a94ee38589f28918a522a34ab73608cfaa018c8a37444eb33e89f23688a2a28c8a3694093660cb932a09982fe270a3a22ca420f8988d9294040f351780ee539866a1c18d761a68da61ef94ee93e8fda3f78fe23f98fea083a36a89c8f6e3c88ee64e787ce0d0932a27d82664d982c229a86aa5608baa11484f653b8a7e51794c603c8a8a28d83020bf87aa13a819230d94d62ce887a3f489763d740f323e891624894d652c880221ea3d689280f223240ef03b88e34ca83430cb936503bd45e1c188e253ba4fa3f6a2728da8e424d994ee27c8d1e517870635d869a1ef902640884e60b08a6a8d4831a1aa86a6560939e2df858a2b88266321a2e63e582123a082ea11780ee0d084961eaa94269a48e327c8cfa4d98ab63c6831a4e7832e3688a964ca8a2a28c8a3623e8266270a5020bf87fe2388bda05388d25354ab74d9a2728e28c569d9408b2809026408a7327938aea022945e6768b1a4f58ab6335408b8ec861a9cc9e4e2baa27651f8a02409902233e8fa6a47a262a438b4650e89424ee808a312a0f2504653f35da53d30fcd76160a53d133c4ce13a8c3d885e35a8cc5a234e79a1f0c4936535aca6e3f588b90e9c9f62a5408b35a83a602289c1685c3264db9a0e4da4bef24c8bed683ce1e083438b006800a037400339f8e8a0e280020d05873292830d560ce16a3f53bf4ef958288593be5609872681832e5c658734ef95825c6831261ca6aa687a6c29879a226859a0e0868a5e21e88fe200a48e352892e15ea6bda59cf2a97e69631dea0314efe3ae456971a28d93be0c59872099a9620bf65a396882e9a58c9f60ac82aa01da3a2815695f09982b29d2a95b07982ca0bf695727da38da54c2fe01da0559aac91a9aa676b09a816a0bf603b9da85db0cd83224de45c317085da173a159170e04e170a03900ac01e00a819d9bfe6fe3cf4b832288b81a53c2c635da93621ea839102c3460d28409a52ceda3c9441b106840e01e83a9a51cce633b9bd5a50c1060c0630f0998cfa8c34af328081070ac82aa01d8052041437b0158af20de693f04284359efcace00585b6092a43e190422f27a822e9ef693b31285ad21cc26621c69370b1825e1cc82f5a4cc0760369aa3002819d043c10e6a8483f260899620f496f27a896d83cc6560e1858283c692f2fea505a4aca02357404b0f580497ffe09a83083c281f45d77ff85d6832692733c862d2e7cb9e10e67fb9fe9695836e07685c85da836494324e89423355a6b0999a6a68b692333e8da239c8a323078dfd9aac17a9aa8a2e28d88eaa45c9ba0bf4a1728582f5693cdf28d388d568bc2660c2587f3668dfd55ad56a4f1832a5c9556b68e892e87c9a428bf9a4a31b987e693a32e2a4a3a226989aa28b8a3268d956a37f9a3e68acbdaa06587f8bf9a4a87c9a4268b810215e8a965c989f666e958e19d83121f59a2a1da987d68bda4a3848c6e273820e9e3987e68ba28ea459a298e3e38e0b2a749a47ccfa9464f333208f32a46c97e8a14ba32e8843da45e8268d88dc1a44c232908439318e8ab6342839121bc26e340a371148c86e148639f1dda39d97ec9ca97e40b327f80b119ec9da19e4b172df8b15259c036259657b29da5799aec9069ae649323fa4919a9ccf29a9655329fa551210c9ca21053d734493d58a6c8fe8a6690f33ea809a42cc4a33564b7269a4b5a41c1560549ba1a40cc8250d4b072c18cd5a3fcd7236e68fb19b8f7902ac54202a630b8c295f219796112d2cb562d25c2f1ce9c2da3dc7522154b4b2d28ad584dc93e84d4cd32aa8ace3344fc33f080dda3ccc7a36b634719fa345a3bcb6a21868eb05794dd8c4cd121db8e0955ac91e8c44d4331ea3a655a8d4107bc54205981eda23e88e3f668e72cf868635361b386c82f5a38c2a20ac89ba1fec7fa01a8865a37c2c635fa7a58c0e3028ba68db3c78ef6939426309882260a968c30848955a26c21a256680f047a80d9d4e752380688f8da86a9679d9e655e868657c59e71a28696679472327d91011c6c71a1c864f726aa4f5a20c70e1ca97e93f4cce63f46803a00963955cc67e1a3869255c42f38bf82f10b5c2260b5680f07b81fa05388fa232486f1ca886d6abccbe908455b5e9821e61342f36ab855a0bc915a59967e3084a5096abc2f21569aae45696559e4c36696365ff394a6c56abd15a6ab65731a1a419939c80223f88396abd9ca0bc855a5978c6e15682f254582be24b9aae584a4e659aa32e8e88a9226a965228c8dfe2f68bfaa069659939ca8235ca5fd6abcc6e15682f26aba8821faa26b98796516abc9ce31b9516298a28a3f1a38a58c99ae59a8d72925a26a04086d257c4afb29b89e208ca57222e4af72be8af616a4f93)) (q (ReplayFast.packedGroup 6 0x27da2566928a6e6908c6e273972668e83a68e888fa245892e68d9a3e99793c53f0e1b609ba2e60148d0227da33a368a51a90c8a2a3f04b9f66b8b9e82e8dfd4f9cc6e8e2a426a2a53bb048a5a1078c2660aca74a078a4794e7c76280c536724287ea210532b2008906055a57d409ca0233e82668eb8a2a28c8a36270a5022ca82fd408cc160834f97099a74d322cbe6056a4a6379434329c83410c3cd0219040ef0c3943a16c94e603b949a022853e53b876280c94ea31c8aa693189b666b945e366a39e99ca63a50494d6068939e057a69914fc30e50e85b2539808a03b949a32286ce53a8aa64d98d7231ca4aa29a8db64ca8fba9b5a2be4e78856a3d8702504a1721f5868614f93b93a0c26e1904c8b16c94e602280ee5268e121b394e92e9e2d686d80520924657340875609b8642280a3428e58aea16945b30c3943a03b949a4d9808a53185b24e7875e8a3a23e517932a090865a08586564f9814204b9eb9195c08a03b86ca52645b303b949a4d982be27c8a8e531830e50ea26e53a808a89d94ee35c8a522a58a7e1b293e60508c8a04b8bb67cf9dbe1958dbe31585e2172a58a3579ec67cc8cf616c430f03b949a1b1808b03b949a02286de0c34b1f200a6110c3c0ee526808a0c386e253a430f4d980ee526830e2c794e638494ee98e939e2e989f60c493292e9c0ee526830e2c794e638494ee98e939e51f94c62a38a968e88a3223e891652ca22a8e794d6275945e504880221e873233b825e05780f22324b1f4d98a6a51f82c227c93e635d90264088a8e2a58a2e28c88fa53181422ed812e3229dc27cf9dbe1958dbe315a7669628d5e35694ee5178b1e33d87367d3a4322458c1630a8b662d494b25359f264ee8ad69a983be2e994121349ef9195d36629a86563ee4c8b4f9936627c94c604b8bb62a588fa29a891630894d6356887a31588b22bce42a36f430f4f9808a51f80ee526830e53989f24d982c21b894ea35d8a6a2a594c6050a7ca04b8fba7739dc6195cf5a21e8c890c3c30e53a80ee52686e2022430f0c3939e531947e0b193e69f28bb605093663ee8fca04ba2be3938312901a6c64ca94ee08489f690f8a962a39f7e28ca8050c3d3e651f80ee5269026408a63a53b93660b0830e53181429f2812e3ee8fca8af8e4e89fa6c6517827e7d184ea0a593290e4c73e2ad8eca93b430f03b949a1c0877221594123f6a36a2ad420b2bc8309022c0ee526808a4f5808a1958d0203b949a50e947e5048f964e7827e1da93661908e824ca8242085839253aa9621b994ee4f9873e108a01a10ea93e082830d0e4cda60e44f97195808a340a26e687932a09ba92a795a51a2d18b523358c4a19183a201ea1b53a0cd0209ba92a795a51a19286422d183a20078f990e4cd0296289f23598b662d48cd63128391195c08a50e947e03b949a53986564e78e823e594ea2a98c7238494ee1dba7f203a8bfa50494d6068873aa284f9753986564e7a3b23e553d71d9854e1f54e8353986564e7808a51f94e650e8e823e5da1e4ca4e8303b949a3a094ee3c9e22a3a4ca328eb4e838ec94ea31c8ce696a9365195c08a51f80ee5269026408827e1da865613a936650e932a090868a085a04d195d43a03b949a4d982c21daa63a0c194ee617814e384a3ae8d58a9253a932a52c88fa975821653194d621e88022328f1a390a6c61b993e5022d43a51f80ee526945e3c9808a4e793660b08656539a3b298e94ea53b8d761cd8e123a046573c9808a4e7826603b949a280a2e60ac805209282ca09c82fe1dc802a18cc9160e9408b4d9945e51f87320978f2650e858203b949a8ec94ea35da68628594e63b38ed68da808a3ae8e663f694eea4d8cf23a4814e18c8df619583822f684c24ee941214f8b6613c86fa11f8c313c9d32a688945e4ca943a51f936603b949a791a63a53b4e83160a7ae89f4c8b24594d5321c2c29f04c132f08c128cc4ab735da7c1285cd7686b48e38f38a4a56748db3d38f2226188d503bc0ee4e7831a4d943432ada76103cca823c78f263d28e6a28540ef03b94ea8ec88e103bc0ee53988da5178e1e531834253b80f21c78dc235c947e9e88fda50ea272a1a86d24f943430d0932a53182664d98a6a03b94e638788da5178cee19aa3928eb83a68e8947e28d88fa24594b20b0870635d83020bf94d620087a20538a7a21e94122328f1a3c78f268da8f4e3ae8ee61aa898e18b849a1f348db23889f6236a25653a48db238827e409902223694121e584e9236d36629a80ee5398e1e238a28e51f8d760b089f6125870a02194ee339a75e8a18fda3fa8c72390a36a89c8ee650e86aa560a25e10784222ea82124f982ea04788da13d87ce1a3855e4ee48db181849113ac9f6a509a2d021c9f609f8d121e7959e9119a2e88c8a3e2a289c2236808503bc0ee51f84ea8a3945d2c6cd028ad44eb13a94ee89b94ea35c80ee51f89f253193660cb932a099a10e2a5a3a250488fa24594b29a994d503bc0ee89b94e9) (ReplayFast.packedGroup 6 0xa6d697f008802e06684f19ccc91639c487f26d8cf621f4d5327287ea23f8802354639b0cc81017d2c7ea7d25af78e68c56a5fa6c239ca7325d49ae66c088fa24889168ce9ad26bd93f21fa89ca99669970c593dd9ccce729cca3ae28c8c16940697f27c8e722a38a32a5f8cfa9408c16359697f5d495ba8cea99522ec03a005823a22e639b062a76627c8d5a2ce97528e6858e01a9b02a5fa56e39c82b208488fa024885e6b98f2e6b4697f6c095ba39c88fa6b9a97e6b48926a65406b87ca4229cf806a21369d309998a93b2ceca37d42b70ad86c1a73c75a1f562fb296a2f9a72c26e191875618053d709b82b24f58b892d1ccfe2d18d65a71c7662e268fb15ca51a0628b6633f86121065e631d987d5796c25aa3e5e4b7989e5a0eb9e49a70c54ea6fc7721f561a33aca1a1a6ec5b619064cb014a4c9328ca762798ca28cf667b31e865e99e61271fa973d3adc7d25b1972e5cc972a160865e3af8eb6128a125a6dc31256c684b3c78d2aa126197320821e936865a86569b383e83d683769af0ea84158bec9ca25659b31d886f9083ccfa0839e55381cbfe1e8a2fa66c8e05a6ac54e9cb69a728c8da1622d59a0c49889a68e6925d361531faa29928ee1520e68a3a940699f01a87f1a66d5ba5d4a9970ca93f192ee4ba5ca69931dea39e8be99b329299b10b7c03200e82de84d698f565825e54d698b0c498a1a61c32a03b69830ca93dda5fc0a20868f2da5ec92ea5dc31603b69734faa96f0ca95b1a5ac3164fa69570c793cda50c31e03b690f5d28e1e5d3536729593659afc2169af690b0c49739a28c31e4d0689b0c59305a1fdaf63849af189ee27a0a7684728ca229a03d3f238493ed9fcc32a5d267c30c798a14add2b656d67af6bc8e1e6bb5b0f6c38e163869b059e4c3125d25b0f6c28e1e6c3532b5d293ea6b29aee0af93299afc21a697669b2459af19a4c31262966730cd9341997cbe68de66130cb974d97be5d62fea52f28ca50192ec21e085974590dc9166b55a1b0cd93e94adc3125d34c63318812204b9321351cd46048812a60a4d47532812e4da4c634bf812a547493760c89360c6998124dda1a60c8d4690d458733b8c621618935351cd467628a7227d8a8a4ae92b6a574d4760c8d460cb9695351ca6a3878da692e9c0a3519cba8c68fca3cea3a694b64bb3699a0e66092ba4ad8332a5594d1351dd8a31c867e3519a0e71aa28e6605a1b5a5832e60c4d47186a4ba3519a1992ecda66839982387a4ba97b9cb992eccee387a38a1c18fba3f18fce3ac8f6e3b9a4baa1f65ef33b826688fa10e1c09b9a14183861f38ede3b88eb23dba4ba18b4d4727d9c6a33b8da668399820998e1e3519cba88fa10e1c09b9a97b9d3e275a8263e88fae8728ee61f3833213f94d26b9892e9e4a1f2702a3a675f65ef27d8da668399820998a6a38780d20a9821293aa52f94b9d7d351ccee3699a0e6608266387a38a3f18f6e3519a422759d3d976c316660652f87c892e90dc3325344b6f27b890e90da52d27ec9fa3408b6d0fec3fa356637b8dea5f9934d59e292a4d196cc1769dc653f200887aa03a1c122bc12a2ed88ad53ac25e33c874e53a6533200890623464872f9a485929c87a94c63ab33ea3a9912cc6e339a449361c9f6899478b1e2a23d314cd86314647b29aa5b190ec21a255637b3caa3b689263772008f458c8e42a36e62bb297a8998adc01a04e62632998126a14623333ea4cd879ca028e361cf0a8a43e2179e5568ecd5aa4a8b3a68e61b78c882e986bc9d631ba5d985cc54a1f560f3099a2d2a5693ad823cd7624c8c6e3d78fcaa275f4f200814e3c688c92e5c87a956a1c1220cb962205f3f90e8ab57ccc87a9558f29793caee3555dcf35f873e37d5dc31cf8be635f8df576fc26613a43530d4834a18e5b473868ce637c48271c98be63868ce62095b2f31ea4e9692ca5a31ba379235cda668340f73988f223978a82200815e03d88d5691cd02280a3963578aeaa425a43034a1cd68fe7464a05a3b90fa4f608480923cb5a378d6a7b1688cce65b195369b0989e297821a68786e26205a1f31e868a93a40fb03e813962cc02200b819d1c6d4b21c6572763787ea63a558f1cca9360b1a69155ac2660bf54ef1cc89d605582c653ae6ba0bd54e733b86a68dda8463b354d73208c3d531d4b263b471b1c698f152cd4b26688c8266554b331c8c7a666549b298a5311c3c70e52698fa1c298ad526c7061c598b13edc1ba06d9e0d1c6cc6e63a426b09a8fb51c3c70e1c6547f117a08d4f1e1e64f180ed212e6ca7499d1a3209be901fc84a01f881913cc34a0d384f1517db4662d87326cb541309b82661e953c731ba5ed1e0c7828ae4f0768e8f06563a6c28e89a4268d89d229587ea5049a468ce8e724f189160269a3e5c9943b049a299504cf0655a958d3c1d412691a33a4f19412691a26e6929a3a2988e7290c89169b09a3668f972669087ea04989caa14a29a3c1809e8a2858e97e8212947541327d8a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x29f95025cca26e9b086565d1972e24c89ca2e6ccf20978f492e4d8a25d2849f349a96910acdd66bd842a127810234e8b92621974a24b83a6348a1f26be821a2e78bdaa2ba7ae9879aca8de8b99621c42a127810234e8b9224b83a63488e1e9844d3b10a849e0408d3a38783325d34d3b3759af65d2849e8e64b9f2e78a92127810224b8b922e7a3ae0cd8d23127810210a8dd66bd95b238795b52e7cdd66bd842a127810228c8dfe26a8a9624b8b920cca90d2e6c49e040842a3759af66b78e1e6b84b93127810210a8dd66bd93ea38793ed127cb92a2b849d2e4cb9298ea3a24f698928cb973a0c489f6568449f34e8b922e7a63a10a849e629937a188a32e9b0989628c89aa6278dfe31b9a29127c81e2e4849e98e8d2227da3ae9b0a32e28c80ee4f786728e787ea0688b9a7ed4d2334e8a822008b9e2758b9210aa6c262193ee4c180ee4f7825624c8a5631b8d52a218d2291558879b08b9e275881e10a857a188a32e9f9a72e28c89aa1c087621db8f0637f8bda62183125cb973e33b9fcd621d5b6569a0fa56b4d3b2e4a63a4f8a32e5d089f6a764b932e7849e98e81ae34ea3a2a2b9a6e27598862ff8f060688b926a481ae34ea8ae6218bfe98e849e8e89a6e2e789d63c181a22e48b9a2f689067ee831e303a6c256b9fbe7f04b932f681ae62695362008906056809a2349fba7888f1e3038b923bd98967f09e92228a4e5621cd3aa2b9a6e2e7a63a10aa31278998a6626988654d8a7a2008cee09689d69b0989e625893231b9f0f3d08f2aa215e278c4a7d62e78d3aa2b9a6e275a63a6a481560c79596566a98e33b9ad79aea9356a4c31e56a5a6f98e8d3a8e898920c795a134ecb9e127a63a10aa3ae9b083a68e88a3223e891619ca39e34e9892397c3165ce4d3b34e98a6626989e62596c6392c12686b4d3b06b81a22e69fb60c5a1263974b9f98e8dd66bd98a234e8b9e4fa4d3b98e8dd66bd98a2349e32ea6d97492e7c3165d24673a678cce0a8449f127842a15c858e9b0a3a22e78d3634b8672349a3123929a8269e9a6e69ca11a69d4d2712785721638b9e19ca63a3759af63078bfa0e98a92a119ad52e7e3a21538f0615c858e15ea63a3759af662893ea6b29ade02781522428b9e3078bfa0e981a20399e252e7cdd66bda6c26be893298e98a22a0842a6c1a5f26b7a7d68c48e4a6a69a7ea539aed127c49e2e7a63a3759af6628a7d66a682c610a9b0635d8a828c49a7e9b08e4a9cb9afa6b7a5f26bb8f0624c887a0579fd92e7cb9e34b8d36127a3129f5a63a34989f68eba6c28cba3a23928a322948dfe90fa4f60848d3a69b9a7a69c8d5269d4d3b02484960e988fa34e8d2e34d8e5e2568f2a3cd8e563be9a928f08f2e90d5a936249a8e2e6a935397c0ee5d183166274d2734e8d268c4a7d698e8dd66bda3a29668a823929ad66a4825e19d815e568959aa4d88023978f4a24c84b16b5e3a234b8d365659a6e69da792188a6c269c8a523549a79392ce4a9755a9369d867656a449f2f6849e2fe8bfe3c19f0e34e8d2e3498d3698e842a9b087d68e887021d8876e6a49ac26b59aea69d87ea19d867256a858e0e9805a305a1396a4df9a6af989669c9a92057825e03da9357e6df9a7f398a66279892846ca623545fcf21e8a7a057825e7f39ace6b19a8e298893235d9feb0b19fdba0ea9357f3c80203ca2497e6da6ea069a797c3e63a3759af66289aee05787d68e887021d8876e6b29ade6a69a7e20088fe0b1932b097a57d2e7e72e3c1449f9048bda98e8dd66bd8bfa2fa8bfe0688f06127a6c20e987d68e88c1605087021d8876e10e932a34d8b9e2e684a25b1937a96f9f0d2e7cd362e79ea295181ca7f693da03b87ea4f7532b6289a7e0979329127e63a9048bfa2f6842a3759af68e8849e1f5876e846a5992e7cd3634b9fe9127c49e12ce6c256b449f98e8dd66bd849e9f093e9127cbfe3c1a63a2fe81a23759af634d86769e48d1288a876e2e78a322a48c1612784a212ca121127dfce1279f999e4e95696664132f6a63a10a8dd66bda6c298787d61dba32e2fe89f6966a11a6be95ae19d9a79846e79256d95b256895a656aa0fb31ba8197efc42a3759af656d95b256895a656a8daaa064eb724683a510aca72188a9e629ca4120408a929f18f06676939e9ec8eb689589aa8cca0ba846842a307a12910ac49a128a0fa10a9fbd3ade412040a3b298e8dd66bd8eb6a62d74aa6295b13ade9e629ca412040a3b22a4a7c63c1a63a360a2568d589aa8cc8eb6a018dd13ade0321f486e29f199da4e7a93a3ada9de2cf858e2fc841a38c8006015a9ada28c312a2869eb0198e31a79ca722a4a25626a8c168cc69e34d083124c167b33759af6904810298ea3b2676a59a9e4a89a54067939e486760c4972d966d8a29669535904e4128bf9e138ec93420cd9501504e3b29034a8729c89f62a18d828cc9e129eca806a1c8bea2fc9412374a372a1869df624831256869db56a831262669d70c698a1a6dc9f6) (ReplayFast.packedGroup 6 0x2be95b65d3832e0ca810267193ed4adcafa4ad58932be95b6624a9a12e9e5d22e95a8f87f8411624cafa56d98926c186766a393ee0ca974d6a3c42a06fa6aa6bc892e6b89a6723fa16d2e9c25a160a2e125cc23225c45a32e985a20c34afb6a39a6627d9ae210a881e06f8afa2a59afe19c892e5d381421fa93ee0499f5d6a3d8926c181be16f915a4fb9ae29b09afe2a9974e0508c7a94d5a7331e867969bc92e8fa5a1b27ca515624e33a4fb974e624831662958934fb89f20ca833210a95b6040881e3688a3643a4aef95187ee2bb8d595cfcefe22c55ab2178d59568e89627d8926032a8e110ae3a210a4907248a1f110ac906040973a10a89f68cb83324f650ef315a911241d73a2419aca10a81be8ec9ace6af83a68eb88fa24b891628d93da6b0831621e989298e82660c09ad21dc8ce635c8c8a3c1490724181023688a3610a973a27da33a43a93da0c59891241d73a0cca33a4f6442b8e895a210a81020cb9739234c9ce31ba67d20ec32e99c405f017a30608f442b8e88429151c31e540442b568973a10a9a7113ac9162a5442b5cea90a624842a6b3a6c26b1821a8cb81be26b89f28c99aca4f99a8d10ae63a6b48a7e9aa9ac206fa26e8959aca26b89e2339a32698f9ac66af9a8e3c18932297887a0b08d7e920a4ed06fc1be8e8973a06f842a8eca3a25688a721889a7110ac1be10a84ea8e89ad113ac4ea06f8e128e89acd06fc1be20e854629c88d1151e3ae1518a91234c83a06f84ea10aa87e18c84ea10a95ba38495b520ec83a29c88d213a842a06fa87e0caa80e9aaa6923849a6d234c4ea10a9752384974d20ec1be2a4892e97597420ca93e1151c91656a41bf20084ea275842a68681be1518906026883a3bb8ef28ed8f020c790ee040973ea708f0605688d22328be621e9ae55cfd6c6898989543bc5460cd81bd151c42a151975206f832e13a89d6686842a15197524fc892e87c9b0229781be90e8f363c28efa3caa3b6040857a43b88fe4f7e4e6024a53d151c1be68684ea3848e1a4f7974e9b090ee6bf88fe15153df13a8e1a06f8a722a488fa686892e4f79342151a6c214f4547299887a200821a349a37a352a48e0288bda2f98b3a15141bf13a842a06f973e56e9306384a2fe56d573f13a973e384a3b20e9892e4fb573f10a8fb745693f106fd73e68684ea275842a6a4821206f89f63ed97522998126898a29a3bf80928ed82ae95aa9d13edda1a13a89d6384a3ae8ec8a520a8974e024943906fc1ae5cf814221e9a1a20084ea275842a56e95023868a66049a262040a29a3bf8092027a3b6163a84215c81be3ed5a939b089065cf9a1a20084ea275842a6b69aee5d49a926c05aef13a8e128eba3b2294974e6bf8956922a2616b6c9065cf9a1a20084ea27595ae5409a93352812634aa5615cfd73e5695a1b9b09a92686a1265d15a9313a842a27d973e1fa9b02384a2566bf573f27d84ea10aa2565cf5a1b68695ae1fa95a5686c4ea10a9a1a6c08e126bf9a7f29c8622a615a1b1fa9a1969bc31262a5a1b0ca90ef43b84ea10a973f6b98e126b850ef8bf93dd349ca5e276a45a90e4b937868cce7d544eb2e48d2645f917a10a9b0a5cfa3b209983a613aa3ae6c19b0e23e8a3635c81028b79ade1dc9a7e8e889163c190ee6b2573f2e48d2610a95b25cf9b0e29c8622686573f0408b9234995b29b09afa10a9b0a8e8a9c26b29ade3c1973e4faa6aa5d29aee086a65d5cfcb92349a7f143be6a66bb4d2727c9af690ca26e8ce90ee39c8a8e23e891628d8d263858d72040a9c28b78f0643a95a656895aa9a9959543ae2dea7082660bfa2e60ac8076a3ea055349ce7223ea6c290c9ae25d39ace4fb9afe34995b668e812643a50ef89b89f290c9af643b81022a38e72a708a3623e89163c1a2de69b973e5ce974e5d0972e35ca6a569be982245a43269b9a730ca93d969bdaf60ca93ee4f393e268acd72626ccf21d2a491621c0e6a4c8b6694482fd43bce1698450eb31587ea328c9ca9584b9f9afa4b92e4cb929b08b9e5b1a432624989662787ea2728ca28ce937a39c890a049891668e989a397cc569584ca32e7a432624989e27298961fa8ca262996c6298953690e8e728ce8f36245937a3c2a2626264ca32e789f290c989262590ee43aa76229ca33e32888fa24b8916315989e4de989a29587ea272887a20089529588f2a3cda3b63bea84206ca4e52e7cb9e90c9abe6bd973e0af8e5e8cea6c24f78e723f09ada90d9a7227294eb05594e9397d73e0c495a52e7cb9e90c9af629fa6c239798868cea3ae8ec853e4d093da39c8fc229493ee24c82be27289164f38d724f88cf2097a3d9621e33a4c14e5f9b0a4326bd8a7e27c8e7289ba33a2a389164fb853e4d093da29493e235c893208682be34ec87a3d6a96501ac06a3564b9f0c7a4322e74d230c595012e7ce5e2e78d21349ce7289ba699348c31639c89165d04b9f6bd8a7e200887a95a8f1a3c7832604083169b08b9ea3797452e7daf6)) (q (ReplayFast.packedGroup 6 0x31591860e690a20ed8b3a30a8b062e986de1828f06050918a792851619b9e0e32d97592e9ccf62e993660ca97652e9db362e997727919b1d33ddb9a6cc976a7919b192c1d5ce574936657643b71dca3a20298da228d89f239c8916621918628a876a0e68bee9b08d6633d918e1f483b61828b05463d56e462c32a5bf518727c8b463688a361da87726868b6615c841626f83aa02082fd2fbcda21dca3a227c8e7224588fa294a6c21da818a3568d5e2ce8cde2fb90a3428956e02699e12fbcbee54195ce57495da57587ea27294392fbc32a5d697665dc976e09689da2fb51835de832a57850a3025809e573488b384885631ba4ad206c23267440b71b89779029c0a61da87721dea6aa02d881a096857a8ce892e8e89bbe6e8a6c22a59b826e48a7e33c9bae2718ac1206e33a6ce40b79aa80b6029875e1da87721de8702428881a6ca9b4235f82c229f8e129d58fda9b09b322229b35206c9de0968cee9b0a61e15e892e2068e126ea9bb66e29b9a458ca7a2b0481b9b08cee19d8a6a8e0881a6d59b9e6ed9b8e35f82c289f8a7a21e88fe3f690a777f8f4d428c0a627780b61da87721de87025d686769b08eef5df94125dc4ba76efa2aa6ed40b71dc877a02da2fe6f04ac323f880224c8a561fa8f463d0899e3c08eee3c893dd02dca7e029876a1dca6aa9b0a61e8bf9b3e6e99bb26e19b960968cf224c89d229588021fa8f46872a43a5de40a7029877202da2fe57840b71de877202995e61d795c61da95c202da27e3f6a2728ce95de9b095065768c6e8e240b7384a33a57740a702d80a6099876a1de89f6a04959902dc0a609996fa1d7876a1dc877a472918a463919a46e8ba689f8fde3db89f68f5a4fe45840a71dc82665be80b646680a6252a6aa42891a902dc2668b9821202d96fa029875e1dc877a879919e429a6aa8ec919246b40b7029894a09991824618a028b982b202d8ac200e8249461c0a61d7876a1dc877a4619b2a6d89b5a6c589ce197975e906a3b26d75187029876a1dc877a1c091866d09b3a6c4975a088a2ca8ec9b3d461d182461877246f9599461d1821dc91a24619599504ce1291251a302987721dea67a5df80a699e89ce1dc91a2384a3b25de5183029875e1da87721de91ca462918e460973246e89ce504573300d8012029894a56dc266092a2e5504cba6468e27e8d8a8f1029c2665be80a5206e6c29879b7d029c77a1dc876a09989f6468a6aa0ac80a65668abe2b491b2206a1da8aa8d19468d1b68aaa811428c77242891b646c9599428ca7a099875e1dc877a24c90a2297a3b295b8212464959a472918e4688d7e504559b09989f60aca0f20e95193297893229e919247391a69c794130b08d39428c2661d7876a1dc877a1c0977e42990a28ec89f695b977aa57a38e084a2ca39c840250482665be875e1da877242990a227da56e19c976aa578206857541323e83a52fdc2c28fc887aa2f4ba7384a2fe4704b9f2fda0452b0e95e39c4a872b08c05208c73633c8ba689f44b32bea2fe12c45473f88f2289244b312c85462be8a862088b9e4f4e25626ba325348c79280c482389b8822348a3e53d4c22600f81828c74d238eca9721978676348482310aa26e2e7a63a8eca25614fa6c2271a972208832a06f959a56ea27e3f6a36a8fc8d231b89591208c1be4f493f24c180ee1cd8a7e35fa27e09689322978fd23f68fe63d4a1ca208a4392e7d4120404a872be854612ca26e29c81be8ec9e12040a63a895853e10aa6c226b89c68c9a5d654097465d097525cc825a24c8a7a200a54a89f453f33c8cee6c244b312c8afa8eca2fe14f45472bea2fe2bea3b215196c654d832a4de4547a788316151453f4f3972e0ca959512ccafa12c853e6768d82040a3ce2a1a2fe80e4a8729c8d828f399ae0b78d126768a861bb453f29c86228eca99912ccafa12ca3b2348853e89b974a0cb83120ca810256da5b24fa453f14f8b9e348a3b206f974e0408312688574f2e7832e348453f2e78d228eca5b25d3989233981be89586e227893ca629853d5d3cd220ca8b9f348a3b25d3a5b24d081be0cd81021b8a6c25ca8b9e090868a813574f34896c60c783224d0974e04058a70858a5e6874d238ec95023488102629930696c831a54d58a78ec95028e68d238ec950206f87665d39306348953609fa28e1b8a25609ca26e9b0959209089aa56c95ae0888c7a81d8f9a190574f1d9a171348e3b234843b30eca1294adc7ea7d74c533258c51176c79676f44b32be8a728eb8afa17692b68bf8f06540974e56684b256486e2624e40e04044b333981be93b8fda87295028e984b15d3d30654081be90381028a3875654d95a605087527d452b72be85da8eca26e56c45db2be974e8bf92b6176574f2be92b6040a26e8bf8286a2895b706f9a2262852b70a18f0606f92b6040a2561daa28e9b089f21b88b9e090a05a1cf97326a59a9a6958a5e3399a1d4fbcd0268652b78bf88390dfc00a0df4afb6249a824ad98a6) (ReplayFast.packedGroup 6 0x46451a3320a2a5461e6e24618266005803a00c802689b91a243890de42b90823688e7237090ca4308a3623e8fe221e88020bf8f2291451a3461a26e466a6e229e82c2468833246a887a8cea6c2400903616ca46637051ab8ce9019468e33a0cc9039466cd7e35d92f9464e33a411918f0cc8ff1462e33a3ff83324275187099a745460c7ea274a37a8928292a3651270cb90cf0cd8ff9420c922964498729e8f4e261a7fd407c25a953a27d3c5c09a1454d8f0cb83368ce8ff92dec32e435424f1f6801600e8ec29cf8cb208e40b702d925a0938b7a4204cd3340901d2dec32e43348932748f15093d0ce09390ce27d826687d889247e8d024b1a6c24af89ce24c8b7a4b480b6496a28e48aa75e3f6a1ca3908d7e29f8a5e0b08f4e897821225582ea2239299224d1862de92d202d925a1c789f6099861aa04a26e4b38e1687d8cde91b8fda89c8e4235c8a7e24c8a5a43382aa0849582334922a0b08f4e0ba88924a64cd327d82662de861aa048032009a10e9d3a33a0674b7b27d80b6496893e1f7a6de47e8b7a099a34a895a74687d922a4b392c62068cde19a8e1e4af8bbb9658c6e3e8a272a274b7b433824f02d925a0c69125091ccb225c40b702d82464b38d8e09390822dea13643382d24624b7b0918a724b3424f02d824646092cd091d0ce36982464b1801600e8bba4208b7a33491dea05823a31c824d462c3124494cd31b180b52eec0b61b180b60918da62068ace2aa8cc625a91fa4b192be31b801600e91de0928222197a04925ac01600ea75a1b18249206ca6e25a40b743380b6449831242090ce02d912627da32e2ee40b746492ce09192c602d8e1246240b743391924b382464b18cd2477922a4639082099881a02d92bd463d1924b390ce09192c646391fa33b8cd247787da19da3824af8ec2183a73d464ccd21b891dd25cc9ea25c518f33491de48a82464b1893e1f7918e8eca75a27d90ce67592ce084a6de4af93e638492d1463d08233491de48a90ce9b092be46386e24b3518f2de82464b193e60c48e12449918b98e92d1334ccd2461e6c24af4cd300e8ace16f85b648a82464b1894a31e8cd246191fa19785828555187252803a2b385be16d8016092824616f894a33492c631e85ce0d590ce09192c68b0868a9d69081173dffa9c685c6173a0c9407c9f287d424789b82450dec4060de424709191fa8aa901e2aa8ace335a589091d01e477a2aa4af80162b3803a2aa91864208246087865a89b92ce3358c828125187407a2aa005803a461a71656d9125461d01e8aa8ace2aa9177335801600ea92a092a43d407d1768ce901d45dd17644983164335177433a33a40791861b1922a433a2aa8ce901e46286e24b391fa0b092be297a30e8a492d208487361b7917604882ea38f8ec62ada9c246b518b8ce901e433a6e2461c32a42051839b5a7164494f8b32ca73d2efcd0209fa1f52eec3164074b7b1f682120868ec24af4ae72de8ae62ee8f8a2ef50eb7a48d367a845ab29d85a9428c12e04894d134ad0a234a8d2e84aa0c21189f39428d0a243a8d3683284627d050eb83484627db50a38508d3684c4bcf2f3a2093bbc9f23554d3329e887a3d6973d0edcc5668e40b74f9821295b40a7029875e1da87721dea3a29b083b64ff9b2a6d89b4a6d39b561fa8d3215c805a42895c6096809a43a89f26d686763bba16a087821a38480b66c550eb6d3a6c26d58a568e89b4a1fa89ca2a5975e24581268a69b51428db4e9b09b56295a3a26d287ea27282660e989f65d789160ac81266d480928a64d330eda3a2029875e1dc99de34c95c6099a3ae27d8a360aca9520aa4d33029875e1dc83b64ffa3a26d2809e9b09b566d3876a6ca825a19b8d323bbc9ca89ea5f934cc21a5d74cf75d9976a1fa97712fbc24a0019aa12e9c0760e2819d0ede6c28e880a61dc877a1c083b609983a68eba56e8ec89f619c88fa2458a3629482120ac82fe024805201b8076053802a815819e092857204286de18386063c190ea2fb8cf62e99f1a7b8844a7c14cf704b812a4d14bef6e69b926e3a2ca6e54ba72e98bee6ed97726ec82c20baa2422154bef2fb97666e1888a6e24bef1fa8f2e34c9f592e9db826eb9ba22e5c9ca145c8021fa887a939a3c623243b79b0a3a2029876a1dc877a0eda26e8958a7297589c62a488fa1458ba6579950657395d257695d629f8d7e0b08a5604987ea24c8b952e9c32a5dd977e5d697665da9772990976e29f825a02687ea24c88bf200a61a93945174fe941e4d1930a03b9406502a62a503825a35f8cf20b08932297a3d90ede6c28e880a61da87721de87020ed93fa50793464c280ee501940a506825a29f8d7e33c82c224c8a5e22289d2086941697e8e723ca89168ed8f423d6940e22fa2490ede6c21da87721de87020ed85152c1ce1219da449145d18214595e6577950622295d9145d1820ca97765d689de19d8eed0ede6c28e880a61da87721de8d1e36889f239c8a2a28d89166218bee))) (q (q (ReplayFast.packedGroup 4 0x462909e9e68ffe0b08d760498a263d98e523c282ea89882121faa1ce445518b9cd82c624c887a29e801600e80320098d76955a7a63ca8e5a420918a0558316a4d90ad462c7da3fe90121fa8daa97e82e67d750539b0801600e8032009988e44ba33a0c585b1249c032009a3f6099a4f21dc82fe079819d093c9f236380b6005803a00c802646291aa09391ca414892644b988e39ca63a8958bbe23e919a4b98da247f8a360ca80ee9879e424a1a6a646d49274728a5624c80b64628d8e46a905221e89f229e801600e8032009a25639c91de427a79a0b0821a35d8f628a2832a97e8ffe2499115477c0b6363918a46a8e7223e89f289591ca414801600e87da00c802698e8bbe46691de42b90e21cda33a4208ffa03690c21fa809a9a980a679d51df27ca25698e919a295893221e8a7a0b0821a3d8a28a97ea33a420832a404505321e824e27c8a7a422904641382c298ea2562ef919a425905e9e98cf23f69dc2a709051472d07a8ce91af432832a40651ab41a90be8ce832a403518b8cea711461c3263fe4d8f461918a36391aa0c6904546ad18646283260c683a624b8ff9464ca6e8eb4dab29889321fa89ca9558efe3ca88a636a8951461cd8e02d9186) (ReplayFast.packedGroup 2 0x9e98a263c68e52a1082ea2008212492a1ce0e94987261a26e49e49879b891f6055a9363988f2239682c635d925221e89022988985414c24e27ca3ae0e98a36249905244790ca8cea739414e33a02d824e27c83a68eb8a36249905224c887a23e8a528eca6e229e801600e8032009813a)) (q (ReplayFast.packedGroup 1 0xa72a341093cd8e02d824e41489868ce900d261ca7a261910e09990be68fa26e0b08d7e49e8a6a494887a0498da228d8a6e0bf926a0538932) (ReplayFast.packedGroup 0 0x363c0320098266a70819e0c249872808d028b593d6)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3746602165178009931815),(10,14179604701327),(18,5263905602373962253),(22,14595424346281),(23,14591654439565),(24,15147331820165),(25,15147331832453),(26,65398997),(27,37558921),(28,20218434833935),(31,15833585258121),(33,8984613942538896),(34,14593531357200),(35,15832234676391),(41,25954172462),(42,12048634290823),(44,27017947271),(45,54101582),(46,3500750621911618697),(57,13766483845257),(58,66940591),(59,28491950096),(60,3091958432413905595406),(61,1356409523169436475604502),(62,20841568900),(63,12805221734029),(64,25814925356),(65,3897946999632505999),(67,2310300989856985726618),(77,3500891359399975558),(79,11839114910340),(80,45162637),(81,23128251018),(82,32945591468),(89,3500961728144154244),(91,1792492792937546325645),(92,27836097159),(95,14321487273617),(96,3500961729889246852),(97,27824827531),(98,65398953),(104,14179607584911),(105,17419642187989),(111,45154860),(118,13286523088527),(120,1995749392059266837137),(123,917756237926429680013444),(127,384501833071900366350083705890),(128,2093475991198667276),(129,12806297577109),(130,2300121126672312119958),(131,8989158027117721),(139,15146913442949),(144,28501422229),(145,17139789556377),(147,33474315835),(152,14867740567176),(154,8670227166728839),(156,49888915),(157,4440069733091207334),(158,6836922120737924),(168,40183944),(173,2310084147881922356378),(179,1912738515754624289924),(181,25146241683),(183,17209448297630),(188,13213634720287),(189,10066995192540174),(190,6886012574018337839),(193,49888910),(195,17136699139222),(207,10492233063878159),(208,17557489026210),(212,49901219),(215,10280715588489253),(216,10280714513697284),(219,12393307523721),(220,4566454058410397861),(221,31317904009),(222,31320001161),(223,15692245060235),(226,13766481745545),(228,1182883855491456064026),(229,240620625298526767585539203722),(230,7614279934628007),(231,15829952975015),(232,15828877659782),(233,106649),(234,15829952974470),(236,4185540056966254117),(237,4490976489398901321),(242,7472512969771584),(244,6201253107616265),(251,6415121025102389),(254,17143945318031),(256,4474127654695495196),(258,23666706056),(262,4187445390393037476),(266,45125676),(267,4294124750164023974),(268,4510297532546233483),(269,12805221734026),(270,16105367754923),(271,16103756617354),(272,16105367230090),(286,32126883469),(295,8737560145706525),(300,45152300),(307,15970886049423),(311,32123213455),(313,13378805574959645),(314,110799),(315,2310108438563416601),(316,16378903742094),(325,813190783305485917192),(328,8949636802314815),(330,923491852253352173572),(331,8175374328224425),(333,17336802228248),(335,8953896057466412),(337,26334344288841),(342,4583128694715855381),(353,14539545719369269),(355,23129511976),(359,4547101274527533584),(360,2300445387566697493142),(361,4548264292095192755),(362,17418833472196),(363,16655125670067),(364,17139641657360),(365,16655125145234),(366,16655125669522),(368,12251964664357),(371,8597240907098165),(373,4401293651348842020),(374,6838367380127385),(382,13081309957269),(384,32932193941),(388,32928516757),(392,112785),(396,106137),(398,25549431974),(399,195449),(405,4548403927521783449),(409,4474338760936452153),(412,28506688153),(414,293118359199224309131521044),(423,21586252686378),(424,34290103983),(451,6556823548625471),(454,2328764795595381860894),(456,24606225041),(480,17136296487583),(481,6147421822282412088),(482,25144671897),(483,66942639),(486,34291150511),(507,30657319109),(508,28506688132),(509,61180553),(510,3898583485611846280),(513,15973575925449),(514,13839371951271),(515,13484427412301916),(516,31058927306),(517,7259957204163206),(518,17350650070681),(520,4512334934207001),(521,1173551656132835307567),(522,6556823548657215),(524,5606636163818884118),(526,11839094413337),(527,11547631627283976),(528,1071787896534284404744),(529,8671395412546198),(530,4548368743013608000),(531,31327619716),(533,26267918594622),(534,1071499419314545772564),(538,27029230225),(539,33468270233),(540,1921962380580056539790),(543,2301077301710274004130),(544,32132142730),(546,2292234983696791069),(548,4512205958834713),(555,5985183859569875473),(558,14664143300760),(559,285751209015147019488996360),(561,605636479971939107771462),(562,11757088458443790),(563,11759150178277902),(564,1182847685274193129527),(565,16808968735),(566,1029557300732077436670850062),(567,1182775520544474558517),(568,66940575),(572,16383070511758),(577,109257),(580,15146925762701),(585,1996020630656007353497),(589,17471690283073),(592,17350251357876),(593,4512023838819178667),(595,8598475704937016),(596,11970670340647492),(597,11969020535539732),(598,11970670340647444),(599,27829019272),(600,11970670339852308),(601,2328765079551657199256),(602,7472513133932185),(603,16797136153241),(604,16796192172697),(609,4493690922984099993),(612,605581031159509433750084),(615,7642263195390348310),(638,33472999081),(641,13238136269205017),(642,4546044366290186777),(643,2630971278993408432652),(645,11056491107476509),(646,13414058129674296),(649,7786519121491432474),(654,4602447396448325799),(673,8953561481845934),(678,7011619336587609122),(681,17350658468020),(685,5660923447027194394),(688,426227721698721453330174486),(697,2237698376816675337),(699,33475891397),(700,11725002245199964),(701,16317309628629),(702,33868019756),(704,4421706174953525958),(705,1173624311862003265049),(706,26488166565),(709,1155014946033760753178),(710,8773990497479318),(711,520199608588817691063318),(714,32130567823),(716,15903245291158),(717,2272667537733430357126),(720,567737355584182770225186),(721,65392344),(722,8530729728574626),(723,8989294794986146),(731,62496457),(734,14594723578393),(736,3842390093744653),(737,16035036089990),(738,15828877659785),(739,16311526185131),(740,1959108913209084483592),(741,1534044062265646088),(742,3885330769515879362079),(743,4257672156356309045),(744,13973452838538),(745,3718014947146407561),(750,2310249386641487416),(751,17140191948447),(752,8989434124272802),(755,8530935482505890),(763,1959072183070367490191),(765,157513807641708847110612085277),(768,27836112526),(772,8989432770814626),(783,605617924223379307260442),(785,6767929773030943),(788,34020880053),(792,10464699625485),(801,5660817893910927901),(802,605636479969877387927057),(807,4494221511301360290),(808,1071445200337419667468),(813,6413458584386061),(819,28506688137),(820,33471426198),(822,129744),(829,7472854150175772),(840,34291938975),(841,785430348292074779144),(842,2254688321185071297069),(844,577126495305366597022732),(846,295422652519701086927598612),(848,2310107476485237277),(849,17061789063693),(850,1876493624525753364),(852,2093335735418264137),(854,65399016),(858,14872047855753),(865,41759380),(866,34021168860),(867,3717840333912748688),(871,8847113526539938),(872,127708),(874,610339731838715503605279),(875,6777925769841634869),(876,26130613856364),(880,26267918565943),(881,8353153092233869),(883,193359),(889,13449243308649582),(890,13449243308649534),(891,13449243308645438),(892,13449243307596862),(893,13449173917031486),(897,66936479),(899,4547101280164678202),(905,7335878509758284834),(906,221977),(908,16860476164740),(909,11757088458445326),(910,6838640511356036),(912,213789),(914,591413372419227345238545),(915,219933),(916,221981),(917,211743),(919,2261314412278063597580),(921,219935),(922,221983),(924,127696),(925,203557),(928,16930540709017),(929,2253930728597795400221),(931,221997),(932,128665),(936,213813),(937,215861),(938,1071571583011455788052),(939,222005),(940,211767),(941,54342289),(942,215863),(943,4261370867760654),(944,55937172),(945,211771),(946,11091820987079742),(950,222011),(953,222017),(954,9857472736277000),(955,33484826856),(957,215881),(958,217929),(960,213837),(961,23398997036),(962,217933),(963,219981),(965,416353681052408792490510),(968,217935),(969,34276208281),(971,1876493624525727752),(972,310085905487173550798826004),(974,219989),(976,7444104811786046486),(977,7498148007314492438),(978,7588219999861902358),(979,7516303143849202714),(980,469919583357919383105375364),(981,7786378383466204182),(982,7444245549811274778),(983,7732475925962986522),(984,7570346339377648666),(985,7642403933415576602),(986,2310319753499799065),(987,215929),(988,5552520602782034452),(989,25809665553),(990,5588935808879710742),(991,14592727387780),(992,12599998100115),(993,539357039721086848620578),(994,33476151477),(995,3501596492101915268),(996,6777926045390630453),(997,25140474510),(998,16861283575442),(1001,8989152118129817),(1002,171853),(1004,1016519721563463126084),(1005,8948670828926992),(1007,8989155074337442),(1008,65367705),(1012,1182883750150548782136),(1013,15147331818117),(1031,605635974511324186832409),(1032,8989157359977634),(1033,17556939292313),(1056,65376963),(1064,8946743038458381),(1065,1971147594882282455864346),(1067,3283766948358286364),(1075,13419642370073),(1082,4184346273108990988),(1083,28635902581),(1087,1681505132091699915806),(1088,14868013200017),(1097,26210239001),(1110,78481),(1111,6777925770109284405),(1112,832476018731502141739542),(1116,11971292707437081),(1117,2328783868830856079513),(1120,3876132708717081),(1121,13419642371612),(1123,6871417262193176),(1124,109209),(1128,2292232990832750133),(1131,26210244633),(1147,4602378270831834166),(1197,3535756727472656908),(1226,520199608483265648538638),(1241,2093335253306581512),(1255,34291942075),(1259,3500503712831706249),(1262,5677775588994590737),(1263,33330098216),(1265,4548368741393558032),(1268,34007774879),(1273,2310249382205471252),(1275,65367721),(1303,1774244524733012934190),(1311,1626381703966952278029),(1318,5985183859571448337),(1324,4548368738433657374),(1329,2328764795595381598750),(1333,605617491631524475071002),(1337,310062256652127345017906202),(1338,1172956300338697876497),(1339,572496128037579185204241),(1370,21381067406),(1372,6344752280928825),(1373,3428585057472503337),(1376,13378805572876353),(1379,4296555239063054),(1383,34273574554),(1384,52769425),(1386,17143953724041),(1470,27017948305),(1472,6204150617763885),(1481,1958964095570115061790),(1485,12875151531689),(1559,29712019103),(1564,17274131786894),(1567,34290130107),(1570,3356740712856573981),(1571,3824198903642761244),(1574,2292126543291641391),(1577,2310108438557112857),(1580,14179608895631),(1643,66942647),(1644,8989358144972972),(1645,6849983639571445845),(1646,4477021452529693),(1647,1118157804029904973844),(1648,1293724757577654612497),(1650,109201),(1651,31193129069),(1654,34291942071),(1657,3465109266101469241),(1667,17334117106207),(1669,8883523541024284),(1670,65399977),(1671,1182775521026579378708),(1674,2292232096407907887),(1675,25543127694),(1676,8879681051909803),(1677,4602589377066524322),(1678,4494180741160147529),(1680,27022144150),(1681,4548403926177769113),(1682,4477021452534334),(1683,605636407630738981682190),(1689,7327156110922296),(1690,4582425151189889678),(1691,6837815878693521),(1692,293118156122486530642291732),(1695,17414503807513),(1698,1155104911849877682713),(1699,4186813102486277256),(1705,6849983635535459893),(1706,4403688128114876458),(1707,34013014676),(1708,34276210351),(1709,3470298135244037974553),(1710,1182775450175730380841),(1717,285722791643066678419923470),(1739,1182775521026580179476),(1745,13449173780693566),(1754,1903479536090854473231),(1799,4583128694741332597),(1803,1774244517161117179423),(1903,13357122403993),(1904,13449173369910831),(1907,13449173378037295),(1910,176097547585713370516894790670),(1914,6274924012904975),(1933,16237696440345),(1936,13286388872337),(1937,4472477100292633),(1939,8777846450663621),(1941,33484820633),(1942,10915890115400217),(1943,4494256693794400930),(1944,25952084143),(1946,6766277557256208),(1947,295536007888346133676176406),(1987,150076599910057313477031398422),(1996,3147424906989016479263),(1999,5174534687271180826),(2002,1811208586603939527692),(2003,14646536432292937),(2012,4184275078656324108),(2037,3427740701125525006),(2042,576997368096435623181838),(2046,8597240907065906),(2047,4185544333147001380),(2060,66976446),(2069,7048439326118534),(2083,605618014367805677794842),(2092,2290753359209211913758),(2093,4300816384813599),(2094,16448965138603),(2102,8596276681697333),(2109,12530342776463),(2110,2256064693279693385),(2113,605618015212231006646325),(2115,25144671894),(2116,8954172278895223),(2132,850138490570293909512),(2147,17209452206731),(2148,2291763998558476365876),(2149,4403895599917593),(2150,31328407749),(2151,2861373215942148647446),(2152,7444102815021820438),(2153,25550470806),(2154,15828877659791),(2155,1155104243006303408652),(2156,13479879285156878),(2157,13411571856844812),(2158,15208243308574),(2159,34288008379),(2160,5984022775561750540),(2161,174877),(2162,213845),(2163,17139253981844),(2164,1903154714512917013007),(2165,3716535675418321423),(2167,57774737),(2168,13273313110945840),(2170,6415121025106489),(2171,7498501710496714840),(2172,109264),(2173,33074284182),(2174,2310249451334429204),(2175,55675557),(2176,13836277326476),(2177,13833995626641),(2179,7085755747341444),(2180,30654171797),(2181,4602589652758660258),(2182,13081847360166),(2183,33191962760),(2184,17131724417160),(2185,16172475043465),(2186,34291155639),(2187,34276210359),(2188,34290890399),(2189,33484810933),(2190,34290903733),(2191,25550470809),(2193,13378874565257308),(2194,22967089928777),(2195,34290919640),(2196,13484419343478832),(2197,129752),(2198,4566420599288202402),(2199,29039080084),(2200,11686650724760081),(2201,29032788628),(2202,6765864281997336),(2203,129785),(2204,213885),(2205,34290893499),(2207,26268053304887),(2208,196477),(2209,2292234781706977854),(2210,215893),(2211,49114783),(2212,33461973652),(2213,5660817893913029146),(2214,850138279326084241416),(2215,16861821233830),(2216,2292234987870138424),(2217,4477020783280695),(2218,127701),(2219,13449243309403679),(2220,13449243308622391),(2221,19364384388),(2222,11970669802961433),(2223,211839),(2224,4263157708376093),(2225,16309915047562),(2227,65376951),(2228,21380014731),(2229,33468265108),(2230,6849983639571445813),(2231,25952075418),(2234,8988677133927586),(2235,4602484650471949474),(2236,13378874294450235),(2237,13214562680856),(2238,11971292036370964),(2239,129681),(2240,4602273061315110050),(2242,3465180459479367737),(2243,17556937457305),(2244,34288009911),(2245,33461973649),(2246,6849983639429609013),(2248,11725208807856220),(2249,25953123990),(2250,33202468511),(2251,110737),(2252,34291969262),(2253,16035842445477),(2254,127633),(2255,4566420528686007458),(2256,33484288183),(2257,3470298135244037980725),(2258,34274623126),(2259,196431),(2260,5660817893913029149),(2261,112841),(2262,8989020060222626),(2263,3811381663634458186262),(2265,6128983214411520585),(2266,213819),(2267,31320526473),(2268,33065617046),(2269,3839051779745022513686),(2270,3876132708717076),(2271,605618015212231013468216),(2272,1182847685960440756761),(2273,1182883855705276723256),(2274,13378874294433309),(2275,3897948306243662481),(2276,34274623129),(2277,33481125529),(2279,34291155631),(2280,201),(2281,23380884744733),(2282,4602449325162325154),(2283,112793),(2284,129689),(2285,211791),(2286,7332185676788369),(2287,13836277326478),(2290,1921997418912634147348),(2291,34291150495),(2292,12389946037892),(2293,13238136257932841),(2294,151314436038833220786751550486),(2295,2143431396337335214212),(2296,14868009003144),(2297,17411842529309),(2299,34022478005),(2300,11056628142729757),(2301,25543128217),(2302,34291932831),(2303,27963481705),(2304,129737),(2305,13449243308357151),(2306,8918308121838754),(2309,15243637947920432),(2310,2292234984097868317),(2311,13273321179768924),(2312,64072340),(2313,195413),(2314,195405),(2315,27019522705),(2316,127689),(2318,6128138514196347417),(2319,64828052),(2320,34291936927),(2321,34283548319),(2322,1182883855701516778552),(2323,25144671889),(2325,6147068119103343638),(2327,23932512403),(2328,11757088459230222),(2330,14679866991487556),(2331,13449243309435966),(2332,4582422533382356509),(2333,6415946446025239),(2334,6849983639559887389),(2335,129749),(2337,605636478632801317969422),(2338,174925),(2339,997784500822728020500),(2340,1173570162493812407343),(2341,1795682147346167234861613),(2342,65386704),(2343,23123008132),(2344,13449243309437550),(2345,3064414558519884536337),(2346,4477021444127257),(2348,5984586549878076940),(2349,65392839),(2351,171807),(2352,3534680502528812543513),(2353,34290107067),(2354,7049264363806857),(2355,34290103967),(2356,34288004767),(2357,31990012521),(2358,23381421615641),(2359,605636479688952568639001),(2360,5047131594090096648),(2361,5911824375046506504),(2362,1182775522676794748948),(2363,13449243307570735),(2364,29032788616),(2365,64828040),(2366,13449243309407287),(2368,34291184366),(2369,34291970798),(2370,22722979985),(2371,34290913496),(2374,33484788377),(2375,33464595092),(2376,28506688141),(2377,3811453721503374023194),(2378,29039080072),(2379,34290916573),(2380,11759150042456590),(2382,1182846133996286138906),(2384,27029754504),(2385,32939020485),(2386,6903672856501586966),(2388,1182883853432964804127),(2389,7444350964144305695),(2390,6003093669052716058),(2391,6867644059482622998),(2392,1071499419523797518348),(2393,1958964517782580133918),(2394,11757019470249489),(2395,40184980),(2396,2292234984097075741),(2397,21381065743),(2398,4566455712520442009),(2400,2310320026237037085),(2401,14316374139532),(2402,65398967),(2403,1995533114481296093841),(2405,6777926045398510136),(2407,3137606919269749893133),(2408,11089403298981900),(2409,498976295031057182866816529),(2410,1182883855499109613085),(2411,2347210622947380458520),(2412,24607800977),(2413,26199333828151),(2414,2328763740058706799668),(2415,6062573710746125),(2416,2310319755110411801),(2417,4547097972903799320),(2418,4546675760833006104),(2419,2310249386641485844),(2421,112847),(2422,8947705119259153),(2423,12006477221910620),(2424,591423154660242770647577),(2425,8949357888204312),(2426,8951423499038292),(2427,66974415),(2429,12006684053792860),(2430,23376050819604),(2431,15240130561586196),(2432,8597100510111761),(2433,8949356814462480),(2434,34276208273),(2435,4583129114563608092),(2437,5678693757856812054),(2439,103057),(2440,4545971523626744345),(2441,34291182703),(2443,34283553439),(2444,15969948344968),(2445,34282504863),(2446,66945695),(2447,13286388870289),(2448,17479206497820),(2449,5357930370841112),(2450,3608237631730367000),(2451,14595412521561),(2452,1016014860524095028762),(2453,57777809),(2454,548607702796184329402897),(2455,2290824721524350484),(2456,3356036050718571032),(2457,4548365023019285017),(2458,2347211329382389678127),(2459,4475040791039851033),(2461,4512334934207005),(2462,4263158111562269),(2464,13287999485070),(2465,4406369501080095),(2466,3429292609877126290),(2467,2309813579510258934922),(2469,1806290557573987767709214),(2471,4602061611485199522),(2472,6038981728046451734),(2474,54345361),(2475,7613663605498504),(2476,4403268670215762066),(2477,8883537143519924),(2478,2649236575264828042257),(2480,213),(2481,9997659120350228),(2482,4547100729602796096),(2483,51206285),(2484,4582214040905596432),(2485,25953123993),(2486,16930540702879),(2487,8986886527348377),(2488,33471426201),(2489,34280152771),(2490,4257602198841612812),(2491,34279884433),(2492,14320680120977),(2493,8916792662128282),(2494,17552508808857),(2495,12004196973291532),(2496,8315613968881189),(2497,8315629272586789),(2498,27028959889),(2499,13420736822813),(2500,26212376607),(2501,66422303),(2504,17068634160657),(2505,8739143934819869),(2506,23450554263660),(2508,127695),(2511,64072388),(2512,13484427681523804),(2514,3897947000169374865),(2516,8989225404431522),(2517,13449243308651070),(2518,48050836),(2519,26267917517371),(2520,66450128),(2521,66974452),(2522,10947106513543),(2523,10066998415078414),(2524,24607800974),(2525,8949346196026908),(2526,56729755),(2527,27967176334),(2528,3811381663634455817759),(2529,3811435706829984263711),(2530,33871718465),(2531,2292234983700726331),(2533,2292234987865408031),(2535,605636407630808374082574),(2536,2292234982623837237),(2537,7516303142908367898),(2538,57782473),(2541,1182883712488647716917),(2542,8950049109503552),(2543,1002943681208161340304530),(2545,34291942063),(2546,13378874284209709),(2547,2328115149420424915480),(2548,2328764795594038341652),(2549,34288009915),(2550,13378874294442541),(2551,1182883855702054447636),(2552,22722978325),(2553,50691217),(2554,6147208857128571930),(2555,605618015212231006644761),(2557,17350658479828),(2558,4583130072620763672),(2560,3825607232395179032),(2561,17557085608657),(2562,34290107055),(2564,8953901983034518),(2566,2183831177381321289),(2567,600858267936971439765018),(2568,7516303142908893722),(2569,6777925769841639991),(2570,1182846133788516564506),(2571,8950049647425088),(2572,4602484643750046878),(2573,55937141),(2575,34291178679),(2578,1583184770618934664924228),(2579,22984404015689),(2580,5984022706571452940),(2581,27702154890),(2582,1876493624795238932),(2583,109263),(2584,4566279105339288226),(2585,13378874294442555),(2586,13378874296015405),(2587,13835874673292),(2588,4602590196866313374),(2589,11757019470257695),(2590,31865278661),(2592,8949621073919516),(2593,11971017158466121),(2594,503864129115535473851835014),(2595,13484006623171610),(2596,3140426219502459932),(2598,3103834469706775064),(2599,13378874294446651),(2601,6343641074253340),(2602,23381431069204),(2603,130767),(2604,7755433892715146),(2605,3826314219851389468),(2606,4477021452534303),(2607,5678834495882040346),(2608,11972938083379780),(2609,6849983639429622331),(2610,2328006851373359971855),(2611,24337789573),(2612,8881057171540508),(2613,8878989144768023),(2617,3470297994296360725033),(2618,2328005794457469067279),(2619,7614145052117161),(2621,13449174320438815),(2623,13378874565253212),(2624,1903262306479031753744),(2625,4474830784305046031),(2629,26751087758),(2630,2292234641046012478),(2631,34290881177),(2632,66974385),(2633,5588936221332884502),(2634,33484826777),(2635,34291970767),(2637,19661703626254),(2638,16861284100275),(2639,12805221734031),(2640,14587878456857),(2641,8949361646300724),(2642,171835),(2646,7364480334635657),(2647,3898476965178192529),(2648,34291942047),(2651,4473633003828951569),(2653,14587878456861),(2654,14596602609181),(2655,4294686944065830032),(2657,14587878455833),(2658,8737565274337324),(2660,34276204191),(2661,6061617816026653),(2663,28506688149),(2665,128761),(2666,66945711),(2668,4185544318647553061),(2670,2273315703342698146962),(2671,25950248607),(2672,50683551),(2673,4150115391020027529),(2675,25953132719),(2677,4473633416151324701),(2682,4421283068725254309)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35979,get4 s35979 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35979 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca901a404a85a16c4ac38ce80e1253ccfa61f482f46987ea46745d39b885d236346a3153a9cd093ccfa1a840e3093915a038424f02d80e243692aa24ba3a29b0928e23f908e1f6801600e92d608f821a8f240e340b824e038908d133c2d29a0424f40b824e9c89135093c0d648d823b00c80263e5878a06740e30ca90d9035c4ce9c584ce038824e44da3b2038824e03584cea5892f635f80b629e80162b18ace00e8aba2aa908e43682c21b8823a86482161b9917e9b392aa21e8a669b1812e38f9db63d644cf09380e243684ce20b908e25386220ca902d253d08e43687da005803a29b92d608f92aa086a0661faa3a24a3482f035824e03890da8eb89f628d83a6249892e9c99135133e6c209380e24bb90da03580b64b5893229a82c235d8a7a133908e086a3a24aa8d3a4a344cf8eb89f6133a3a20e992aa44d928e23e887a36a461fa70819d133ca3698b882d038c0d609380e227d83a69b0a3ae8e8892e28d84ce18790d603b831644b892798e882f8b7882d187c0d68eb8a360e988fa9b0a3b227d824e02d89269d6894e187a63a20b494f02d887a2b3824e2aa8cc61f68ac20c5901240d87ea31b8daa861492702d887a23e80d60938212249861e2538ac343090de36a9259253c87a0c5901240d8daa4f9461f4278ffe4458e4a45144cf035901a432a3ae28d83a627d89260c5911d038c0d609380b60058ace00e8aaa03884ce987862224ba2fe9b08a362948a96331823e26b85b618790ca44792a24ac821a98e93e638492b9187c61e44b92864b7a63a98fa2de0c08d764b991b697a88671c0a491187c87a29e893218592964308d7645c82c29fa46171f688fe1faa17e8178c6e08690dd16dc7da41e9072424908a23f8c6e1faa17d133c0e203580b629e88661339046413907a41c8ff20b08a6698e887a425a6c235f908a24c87ea41444cf219801600980da03880d61a680b600e89de9b0823e46b84079b0801600c813a1f6803a009808a430988e3fe87ea23f809a78581b6145408b9b087da0ca8ffe404808a98e87ea460821a40ea0662f98de2029a051038c0d6038857a9c440e39c485b6035a3a29b0a64e005803a08f82ee093869a02d8ace00c8aaa009892e8bf81f207e8cc606a80e21f5876613385ba1018616173861e47445b7005803a035a6c208f824e1a68ace00c8aaa9b3813a8bf8cc612186de16d85ce42a8312416461f29e8cee097861e9a192b24b78ac24a5461f29e91e24768ac247540fb4a6a8c5035d19618780fa0938b7227b87da005803a1f78032009894e03590ae248a4022068cee21890de6238b3a2969189253cb720cb922a24883a6253518b2738d763878e6331b9189253c94a2b38aaa9008cc6398832e1f6801600ea1ea424823e387894d48ad1fa241908947ec9220e94b7347e80d5219c7da00587de00989ee39889222dc40d71f680161f7802627b8e6224888668cb80d547ec93e1f789fe9b791fa438a402437922a43251fb9c291f94afc366104529b18fa595477c33203b519709380fa187919642390da9c291dd465c0fa093832e4364ec31f6801600e8ec29cf8cbe08e518f0cb909520bc266a04461f03e824e02d9196463882e187a3b2433d0ce411461f43290da1f690de387861e496d0de43687da2b38aaa4358cc61fa8c6e861482f1f68ace2aa892e0e9a1f2436904643586928bf90de3318e1e31ba18a861a89e20b8a1948ae75e3f6a27238687da005803a00c80269e38a62891a836623518f48a918d494c712692524b05d956948ae2fe24b83a648a832e41e522b87c83a60b08a7a21e8a6648a832e424924a422522b0cb908d463d1de48a918e9b08a6621e82c229e83321a6808a40d924b387a08d463e3b20cb918d47ec3320cb8ff227da25620691f948ac33240651fb40e903603b871222251df0cc902d465c0fa43091960cc9011465c92e0e9832e41c51671c48fd12dcc0d621948bb465900d03ec0fa403919603e900e093927202d80162b380322aa89f689590be494813a49e881a240812649a8cc622e8c6e2489f650f2d00e0c590bd03ec0fa093916649c87da0058aba2aa8026456a61e9b0906a4928b7203883ca2cf80a279f51ab456906903ec0fa403824e02d87da21a924a46a9251472c21a4f951ab24b92721f68ace2aa88fe8bf927a87c926a0f28cc631ba17d466cce692446133b086129cf519741a832a42f518b36da27287b40fb02d80fa4a090be0b08d7e398924a42fa6c24948a6621e8a7a49a83ca24c9053956a261398c7da1f78e6103ec24e1a680b61f687de03e88ba398c9ee248a8ed22ed0be4948126240927a49c87da492a1ae49a861f2068ec29cf860e22e40fb494a40249287e2360893e29c8a4e06b80b6005803200990be0b780fa049a3b28fe906a0369196067809a0569e05175c79e8f3827e61c45d306b80b62b180322ae802602987720568be6301819e0ea861d173c5ce7fe85ca17485d5266c99a37d461f7eb9fc61879f95) (ReplayFast.packedGroup 6 0x274a43935ac9e235a404b118804937cccfa3bb4db3274a2b934ece129284ba329ca5d5045c116a154b7b0458ba12c8e6e60054b079bb80152b3e6f2a224ac7440a58d2b0ca629254abb273a37d27ac9ea95e49ff275a8e525cc9de6ad496b387a345244ce1e8b648bb295a48d1f6ca5a6a94617033a6ad16ed57267945b729b89110facde60f7e34e94c43c72c883fea71a36d0efccfe2c89e550ecd60e08697a50ebc3b20eb9ffe0ef83c682843b30eca9b20f383de83943b381fa07a0faa0810ebc3ae0ee83b1110caa20028441130c90292944af27f80c303082a512ac1ce0719f21101c406119846e7bc9f2a1309e8d101c40683aa1461309fa5101c4627be84ae7dd423f08f84aa10181be82284ae83544ab81ea0aa1309f89101c46a7b584ae7ba423f829a08612a9f8d036c27e9a240d7079936d02dd94a31b994d022ca0293c4017022801602d831a0c5831246a900d02dc4060368d1e2b38aaa02d8cc629b86222b384062aa80da34780b6331881a022a70e00540b70058406035808a03680b629e87da9cf83160c4a3a208f85b624ba71240480ee406896a20089d624c8c6ea2190029e18f2916dc7da9cf83a616d423f40d915a424401710180d602280da02d85ba43286168e890c24118d1e0058ace00e80322aa80269c4892e87c8cc608f988d185d0ca4378d1e005803a00c80262068616623896a42c8cee097861e8e890c1187c9ce24c8a7a2009f0d185c7da3158c7231b90aa25c90d516ed0be101808a0369a0e43744079c58089038c9aa8cc40d70368d1e03580b60058ace00e8aaa8e89222038a6c28bf892e48b922633183a616d823f08f8615038c08a03590060c590b5022c0d602d840616e80e2187921e29ca356005803a3b0823e42d90628bf808a489461f10180d616e90620cb90b5038c5ba03580da0388406187924242d906234780162b3803a2aa923a384a6c248b8cc608f8c6e086a075187d0b6418a63a0cb921d16ec0e28a38aba26ba32e03884060b485ba00c802622e861e9a045bb03684060388b062ae89ae0b485ba2a5a6c224b8ac61ef8ac22de912642499ba4114b7b2de90892c1c0e22ae89be9334abb038a34a2ae4ac71a4866a4174abb03882d216e84060368d1ea0489c62788aba8c9a1a641a927a47d926a4a087022c14abb0368d1e038a81227889ee27182d216e840602da10e86987022ae8e1e2b191fe41792161a4a4492b1c7021ef8ac219a8e1e005803a00c8026912908a0cb988d2aeca7a42492de48391c684492964be89320968be62008f4a3f79b45101c0e20368d1e09984062ae89f634e4abb038a392101c0e209980da34780d62b18ace2aa89f687d8cde36c921e101a25647b90b648e881a19a8a6a387922e331a5ce23489ce31b82128dfa21e8eb8a360bf922601b88a27e0440703580da36c921e09989f687d8d1e02d8ace2ae9242346a25648e881a489922e37c8a8a23e892e2489006488840686b4df361787026924db327d8d1e2498d8f28da3ad352ccee0968f4134ee28ea044ccb2f9872637c4b733d082520c04ac34a0918e438493f31b8db106ae4ce26fa349038c1aa451909e29c80e2443832e8eb904d06ac0e244380da3478da606a881a427832e41341ab03680e244380d6441801624f803a1f78032009912e427832e41389f606a866a1a3867e43f90e643ea6de5cd915643c83cb1c99a4906ac0e2443912e0368e1e0359106427832e41389f631b89ce3698ace3478aaa331801600e80322ae802608e91569be90fea098fae3b9878e06a90f20ea9fee1c5a0fe12a87cd08ecc6e3878ce64a684e5038c0e244b823a451a3b23b0423b038912e1f6a73e03591060368d1e2b38aaa36986c633240e342780d644180da02d911e03883ca08e45d331b9f790f2e81a8de8c6e08691468ec904d038cbda9f59156038823b8e89115038c8fe2008bda21e8a5e2f990f215380e208886c643e40e3923a4d635240db03587da0058ace00e8aaa03880da08e91060f2909e420911e445a26e451a2aa44b87ea1b190fa0928cd6320822281842e38928f1a3c08a6621e8a7a1faa37a9e982e222a43cb036823a038a33a4278ffe0cc910d08ec3ca2b080e208e8a6e29c85d29c48ace2aa86c645d423b038a33a08e43cb36880e108ec23a0f245d303880d642d83168ce900516ec7e224f8a729bd45b329691a108ec0e20c6a33a46140db0368ac208e440742d8126489423b10180d608e833242d423b101823a0cc90cd101c0d6401823a3fc832e3fe40db2b080e203690be40380d6487823a0ca9069036d08203580b6005803a00c802639ca2aa23e80da3fe90b643290c262384ce9b589ca0538f1641140db8aaa63a00589f24208bbe0bb80d602d8ace00e802616c9226401924247c85ba488922e17489ca41880da08f840516ccda22948e7223ea2aa27ca25642080b62b38aaa9b5a32a1b18cd63558b3a16c907a41c9092422905a3208d5116cc5b2085821a47845b3)) (q (ReplayFast.packedGroup 6 0x26b81128408502439e2fe4d2402700987d5436d50a58395be5818d7e1cf8c86339a36a3f69dc22e895fd009e3b22a886ce1b986e2a70a96229ca25627883062a48242a4f81ea436950a4c3960e56f8122108873e7c2a5d600950db43990da5e990e30ca9445436c4221cf90e243650e75d5832a4fd50e30a5a115115c46211550df0b09005044c436a4f81120bf500735f84221cfa88e93b4aa31b386e25e18a728ec95ee0ca86225094a771cd874e63545ab29d8b0aa7a85a9117c22208596b110ec43a113845e809443b7ad84527b1437f10e84362a8837d400d006400445711590de11b947d437dede1169f01179c5e66c587366c445e71cf874a6f145e39c1a092114a0c5171d056114a001170c5c2171a009177e0da17985de178a009179e04e179a0cd436c4221cfa0190fcc3f28cd50cf116a025417e7028405057807a0121199ff13e1c87a22e4edb1cd8889038c0e28954e9329aa741365cd729d0a75534dcd8e8fd4c4f33e800e3804bef056a4852b8cae23e1420b099820a8fd4b7b197a419041d8b20414b4f2ad8ac33b68f3d290cbb636f48b323988ea2f6814e86c8df516bc5aea4e8c4ea4a402b00a8bed1f7c9f693c477b35c8777370a282a1a476f09982a51cec0a68fd4457118a0a684284567c9470f2968d7238586923398c6e907a59510fc7d280c42db10f8b7a10e82da29345cf9f1939e10e45571c38ac2155872e1d1991d155dc2e63f410f26c810d14ac5061f343e39cfa212908410b042819d0d8cade0f883610fbca1e288a32222c43d7416953d0a0c9e29ac400f4248d82366800e1de87d615986f904fcd92365a2ea9a7402704f8006205400f9b0800e3a4873a1dd87de090a9a600942770f58529009cd8228c8aa600990ce63498ea54f98ee19d8c6e086a049009cd9a36485ae3608aa600985ce0d582760c4828231ca6864179622088a2c24f983ee34d8b4e81b428358996aa1608222320a03509dcaa652c8276557955a99e954109dc21680da04a1a2a0b1009c3461738025003d0921db83520034027415831243d400f34490921db8d92366800e0a080ea8c48bf200990921db8d823668555009c3a209d400f29080ea00990da28c862200350db28ca355433c622416c3120dac3164c3400f424876e3448d92366a9ba34490921db8d9236682768c4a2ea2fc80ea3a48d82007800e0e8905a15ca3de0da86f9430c32a4e050bf0ca93a1286ca1a8e245c783385c682f50b70888216597400b002a3d142cc32a51350ab79a832a2c1c31655248f70c5949d193cb3219347df36687de36086f11f7c73a1f783123668a3298e86220ca93891f7cd9a28c8e9242a862299840271f780162c180262fe88f542ae63a551505b03a8b4e0e8473b42a8a328eb873a36895291ced0aa366905a28ca3ae544950a98e94fe1dd8d823478c729a1950e1db80ea188a8ae54192fe068a1d61ce9fd29b08aa5416d05a42a8e9254545571f585561be50aba6990aa416978a28ca63a5b386220c7934942ad09298e90a9000ce2600050ab360a6c22a9828609090aa42c8aea5ba50b328c86222baa94142aca325bb831e1889369424cd8236686f1420c21e5fe4d6f15987d52bac68a0878c7a812491b2baa3411ddcd6e36087763a4952e366905a600a63a42496f20c7936d1ddcd8235b8e9254b8d9a5f9905a600908228c876e1dd877a5f1977a5bca9a66148ebe0c7815e2a4936e246983d35bce9235b4dfb0c594a135bd0b237ea31242a8d6e4208d8228c8da29b082422a990b61a2865a71f50b7085831252ca04942cd0aa35b905a36090af0c4995142acd82366a63a1bc4d6f37e90824168d825998d6e98e956135bcd82366964a35b8a328c4962a82d8da25ad4dfb37e905a3608a3242aa3ae59950ab28c8d6e3608bda37ea3ae98e95620c58a929b0a3564cc88fa24696ae59f96920b896a137ed0aa37e8d8236690921bc50ab3608d9a28c8a8e1bca6360ca90970c493a5420d05a3609bee420a63a63c508336097a23a49081424c7d615886f9423c31651050830c496092bacaea359420f21ba6e2083507b4eb82a541cca6a0b0a1b68e250630cb9561416cd9a360a789414c77e2c647ef280a341110c7f211087ed136c4daa4f504f35d82c2a2f86a9214c85233350471b48101138cb2e13883a940ecc8231c9af940dda6231b9a5d406cc2a359501328a89a22a350075c0a6ea113a11d400d70284b4463400846211a844e82550034009ee61129f11400c4521199ed93fcc31666641973fc9d0500cc68e19a9865009c02600c81953ffc9ca8d94ffb084a5f93fcc9367614f1753c8e1653d4eef387a5cd3b0dcee1fa9d1d34fe8ca054a8e92aac7ee9519e4d20bc12e7d7480731ba8851f8c0161f787e224588e62f6a8ae4738aaa39c8ba287c91be47191b63398e1234e89ce31b8a5a3f68fde8728f6e2548d3e2ce880620b4ac31c3945d2aece122b044ab2968ab9074c1d212a44c329884c1354ca563544e4b) (ReplayFast.packedGroup 6 0x7689d9228d8ce621e880223f9e422318be66ec4b1b40e8f462c68da228da2de9cca33a35ca3a20f9a98659d969a588989a4694b1b0f991962c6a9865904b1b03b8d720f9a9865aa8c8a5888b1a449918d322cce68e89676242876a617a5d65a6887a32291a7a7095d9465cd728e8a6aa188892e28d8a968b789ae27182fe0c0814e1c080a64659c3672791a36269cbd465cd7229982c294e88da71b9d8e6ba8b7a1b79c0d236ca7e21e8be60be8fda2368fe13d1d03a8e8a63a0f98a665ac9cd275582c235d8a467658a7a21e880223fa9868ce9da68e8a63a75589da188892e28d9dfe8b78f4e71ea5ea0968f45461c73e924503b461955a40ea33a43d503b461955a2a096ae5908d7645d83e629996aa46596220978cee1cc903a8e880ee59d862224b8a2e28c8a9626989aa46896b290188b23f9969a21e88fe77f8f5d468e8ae8e78dfe5a695da2f6919f23f8b1d465d6ae0f9903a03b862228ca22a5ac8ce6901a5aa3f6a5c689c96029f2918f1b795ad455c6de4555187461918b8cea985461c3e6299832a0c490fe03b992e6668d76461999e462824a6438fda3daa2722ce8dba15e892e673518b43f8312461999e339905e666992e0ca80ee45d857a1b787d662787660e498c1461c312666992e35d90fe277832a03b91760f98a669879962461990e0968cee24ba8ae6618a7a21e88fe2009dfe79b51870caa60a03b517f0c4998545dc2be0b0992d455c00e88a512735da7ca3ee8ec68af8b8a89f95daa6496b12adca6a0b093ba2ad511f0298305445c2c635f874222c43df7708be605683dd04fc13e9d4505f41798e943ed0fa03b510f66683125ab48731da835221c510740e955943fe66e5aa50fb40e832a55650f740e80ed439e5b2a6150b70c5999d420d84e9019845417d6ea556999e666a4aa665503b0c78316549424b9a5990d060c2720608309007c24a00783a140dccf2401501b1cd87067484fff3b1a351180e3962d98a022d186013e3cd7e35d9da9366c70a1cf9d212e2c72e3214b1b588a6765804987003a501180c98618043971df82d61648395092ca022d1a51a0924ab31c787266cd424b0e88b8a001824a0ab45a309b8b1a1684aa37479d1a6db9d0a7488a132f98d391e4c192005464b64b831259043fb0c499490c3c27e1da8d02192830e8b782ca0c286e21f58f9a0fe43eb913a985043cd9a04343e71e4997640d9d7a0fa8a128eb83a628da3a224b891674c80ee75983e673e8e163879d7e4099d750f9c79265d82660bf814e0f99c5e98ea6d61ce9d7e72b8be633c83de7704a130fa879265d903675e968a2849cfa98e9d7e3849d768ce8ffd26fc30226f901a1f54a130fa903675e8e1e75da33a2ac80ed0fac79265d83ea03ba6aa188a61e8ce892e7598a3674c9d760e98a966098802275968a26b83020bf870205381766e38a120cb9cf9284c79265d903675ea63a8b79d7e97a9c5e35c8be69378a1269343eb3e3903675e879265d8aa273ea63a75f8d728e89d320f983a634d9c5e24580a633c9d662f9815a0fa47931e4903a03b47931e4915a5a2503b0c5982540de3b28bf8fff03b8f8f5a28ab30ca98251e4c312609410f0b48792933810e86f4a170bc80ed0f9d29e4a8887273e89f676f879e75f83e68959d7921cc9f6172e52a3e380529d643e717283e66e345cb3ffa5b221c43e70f9997623585ca75d43e70f98ffd21cd9760c69825172e33a3ff43e71728bda2f983e675945cb4a8929e609832e5a289f617284f62859b8e05da95e21c4a1727d85066848653031a4f1172d8260cb968a3858d722ac8dee3faa4163858d722ac8dee3f6a2728da89f64a8929e40d85ca6099cae0cca28e03b9c5e8e386526ff45cb27d92a24a78a8a29498268bc833228580ee172a38e6ff503727d92a24a7a95e3ffcaa203b4ab31c0871288f9cad2a8c3326094a4f130a42aa1a4a470ca831203ba6aa66746bf0c4999d1aed85a66a83125af41171af86ba0458a4d1dbc9f61db492b40e903523cd0b6420951523bc1f601381f1137e25a8cf43cf06f83ce16343e705e891e23b88f2291a9150f4e302885411b28b8a3604643cf0f3a0ce82b83e679443cf0f49e720f39e650f4c3da0f440ff1b880fe5ca447b30e84de11e81f123aca563ff45e3a009635051c02e05145cf29ea821171c5c67fd44373728455101c91e23a43d724aa3b90f1c2228e983ab871a6c5009e2fe009437f178905d08fc3c6191402703f8aa200986e20f540ff00986e2101401b9f1a03267684da1738b8e82e80fe10d837e2ac801a0ea823d101d6ce8ec950a0c790e508fc40608f4603280a34209ba2d6180830d43cc222297a6fe8e950db39082e9417d05e82640db0e380d90f5e3b20f54aa30ca831200986e28bf9381009caa21b8a9628eca26e00980a61dc90da43ca2562788a728d5a5d68bf832a50d80ee511942e50c8be646050f31b88aa2a58a3b289b80261dc90da02984221f4876a1b386e65e7978219da256))) (q (q (ReplayFast.packedGroup 6 0x267473302287325ef984a2c7984e8ab8fe23c8897326280ee022864a0f9a3a20e989726044b1f02287325ef824a26280ee0bb87626aca7d65dc8bfa9694733092864a1b18c39092c98a03b808a0f997de09287325efa3a29cc981260d815695aa4bea4d473302297de0928602192424b26280ee022984a6118b1e5ef825e33b824a384984e8e8a8ae60494ee60d424b022984a6118b1e5efa6865e687320b183e609290823f6a2729f286de5d1424b02283e6a6a86de0924b1f0229846612864a2c78e123c9984d2c7c08a61183e66128a622c790823f6a2729f2a31a5d186de5e64b1f0b1808a61283e603a91565dca82a5d1424b5dca53a5d1408b192a3b2192808a9b583e68e883a6245892e03b8b1e30e8d8e1a88249363c08a1d8a7d6322cc1e1f54c3b0e9892e8e889f61d5a75a1f5a52a15c80523df80dd2c7c6c6022424b0c58f45022c3e6192824a022922e8eca63a8e883a621c8d367339cd2727891670d80a635c91a1022c64a8ec8089247cbce30e408b192824a099891e8a4808a014a9c28e883a6368892e9cc8a360bf802a01d80de1838189247c64a092826698e891e8eb8a360bf83a6245a3a227d83e62918c8a45680ee049a56e0ac805200a806e01d86de04280de06f85722b1c4221409f01247c3e6192824a98e891e2918f8e099915a03b812627d83a695ba3ae0ac8d362458a3602982fe00a806e01d86de0429f161089a7a6ba842a6269b01291c4963638739247c64a092876a617a3ad092c64a8ec864a0928a4664b424b19283a624b80ee3fc9176092891e3e383e619283a624b80ee049891623ea3a22998a4666799626618a7e384887a6658fc23d1990e1538ac61b798ea16ba3f21608ed23b58f223d79dea38d4ac70f9887a03b8142627949a3bfa3b63d68e360709db9291e97a0e9491f19283a624b80ee24588fa27d8a8e28ca3a20f9a22aa6a8ff235d8a460c59962661990e21e815a1cb8e363c6a36a2e2a35206f86de63a417f247817d092d17619283e62c7a3a20e988fa24b891603b8ac61539e620c583e603b812635f8dd629f8a66661887a643824a99d8fda63a8f4e1b781427714b1f45d864a0f9898a03b89f68e88a8e0e98a3223e89162b1a39e42d4ac703b81a23fc8a6635d8a460c599626618a7a21e815a7764a470c598c1262d15a19248b30d98ac51d6e282901464b0f9864a1d6a3a260488b24f484ce8c9984a05389ae2a588fa24b891603b983621e8e363c686ca3c084c25d148b3192875a8e8981298e984e0f997de35f88b25dc873e262984a89b8ba2291498b0f9864a1d6a3a2604a63a61397de35f88b25dc873e2c780ee2429526298898a60d8916975a73228d98468b78e125ef867685b498b0f9864a1d6a3a2604a63a61397de35f88b25dc873e2c780ee2428a7e21e815a626a49238d97be2628f1a8b782ba3d34b1f8cea6aa291d846466983522ce9c21d6c64a5ba875a8bf90f51d6c64a5ba984a1d697de22c90f525ce56a245983522cc64a549857a8ce8a46611984e3398e12a739772a3d8fde3db89721b197991d6c64a5ba90f619296ea0b1984a54982560f9862224ba33a8e88a9628b8a32611981226989aa1d6984ea2ba39e3808dfe60da8b65dc87022f68b1d1d6c2c635d8a622a08742339885638488b23f69836a2d887a429464b0f9864a417875a0b4875e4f484ce0c0a3a25ab814e26b96762a588fa24b891603b969a21e8e363c68f021b284c256b475b417864a0f9955a43d82be8bf862215e892e8cea61e5ab8a2e2918a965aa96765ac89a63398d721f587021d5875a58895da097989a22c9699417c64a41782d21d7830226b8a9624ba985417da7ea61864a15ea33a29183121b1905d3d1d99a667996266198c268a990d322dbb26ed8e126eb4b1b001a2b5076c75e86989ae1338a9607a81d9243c90e2a54a471d887d5192c64a8bf80ee43e83e61928b1a29ca5d68d5a26e98e8a4659d96b25aa969a35f8ce6a7091865764b1b192a2fe03b9106291da7e192c3e6192a63a29196ae7338f8ea61862228da2de71da63a76aa6aa9879e427649d526269bb1291c64a98e8b1a29196427348e124629cc9291e3a298e83e635d8a465ac967638496aa27c8e72368a73228d969a8b7962262680a626f4a470f98a464628e1235d83e6a61a3a2753a6aa1889d8e28da2de7909c726269bad291d18a8e8a63a7558a4676588fe21e8a7a2008d760b08a66769a9868e8a63a75589da188892e28da2de97a9c7a09686bf19d8f45192d10e2c6864a32286bd43ec32a59046bf38490fd192d1760f9864a1af8c8b8ce80ee4628c8940ec56630c46bf43e862224ba61e28c8a9626a86be55696b259da8aea02a22a3808dfe5a695da58887022f6880223f815e4ca46bf1af892e2a589c61888a32987a8ae88a917e35d8a6629e887a0c499966439962096867633b880223f8f4777c9e6d322c3165564b1b0f9903a98ea3a22c696ae7339daa7548f8ea61a33a9aa8622) (ReplayFast.packedGroup 6 0x306c6d20504b8f0cc93212dfc32e8ce80222114b5b1c4864905ec17a3e54b331ef871e31198ad2c7cd023a04ae30e695752b6c08e1914ad3084a25d2abd9221fa99252a8d7266384a9f0cb96bd263c31a4e2498b0cb931520fcef620f494f09b905123bd38616c9381023c9c22cc808d211c3324cd480b0cc832e4cd47a30c693a90ecc2220ec479f35f82c289fa6763f69c061739c151afc2fa195c5ce3f6464b3858a5e320a91a96046371c9871e570462f97d8959149cd0209b9a4619044131b48af9008c02210483320c6a3b245685264e8462720088fe8eda461162c2c253545278e4826652094f20b08d76a2b83a68eba3a253694ca23e8a3652d887a1739f4e0bf44a31fa996511fca9e2d68419114c94a3698c829f44413008832e1048022114820f5ada2fe083445300881aa5918d76008a8ae5a783328e8932e5a3967a188a32e23f82e228c89aa98944130c6955d083c3324cb419b344879e9b640df11f8b8d008c7be2528cfa114a91e45684120669092940820e2ab8ad221ba8320088df2335a76230784a1008c01200b834e0d18022424a5022d88426037420f1148cfa0839e55013c04e0e2813913cc3324dd420f97b80164088e71066e5ee005915aa478cfa3e9a432795802200b80120d1834e109819a037894e940820e28c84f230aa499037cc1a03744a337286da0f3c34e0d1a3e60518455037c13a037845612483cd114c7be11484a10f0ca5e4c393120f0931512dc80a6a344a3424849b94089f29438c1639c44530cba5ee00589f290ca7669438fbe3158b3a41f9076354906d109cc22302a52e92643c308883c1083ccfa382820e1e944132808cfa09990260e9a3ae28a89c2211a4b50fec02a1db43eb024a2210f0c5823dc8eaa3a7898225fa1a10e4ca360bf438355883164cc427b0cc82790d7c32e0cfc3324cc427b0c69301092cca69d9418f1e88d35061c186063803d04cc13209e835e19241f336986da12c413309e824a0cf827a04c835e07c81aa5ac41f307c83828a396210e0cce629a95da1c9a28631c9602386a46e3fa8ee635c861a19a87ce0cc84f614184fe03b83e655f95ae9aa83665a6a49259d8b6a033c0ce950880a104433f09e824a09e8132022833e0d7964207c82c229a8e1e35da8ae5a68a7a0cca3a203b83e659d892e188a32e21e88fe28d89ae77f82fe3d9814e3c88e350d7c32e09e433f0cb833e07cc1f25ab433f0cb96425ac8d7e0b095da1c9a75e3f6a36a1aa8fe63868ce629a964257696b20b0900656b8d7e1c98a7e0cc80ee24ba6aa15a969a0f988da21ea49205384a212d8f5e59da77e779833e18d87a909ec08a59783fa09e808a5979a7e06a808a72382c209e965e7478a6aa61808a7239d1e35da8ae7428a7a746965e277892e188a61e9119ce60f99c4a200887a23f825a33b86bd09ec1320229d1a597827a69f808aa619d227469d1e92a9be635c8e122779b6e9aaa28e7428aa27128fda3f7874a096867689c8eba3de8fd2a499a022ce838215d83e6626a47a739842a03392bd09ec08a5979a7e7489c8e35f9b6e36682c23399d1e29a8e120e4a4aa2158fda3f7a36a89c8eba1aaa2f23168c6a09e827ea61a6aa742833e739a4920f9433f8778a360f982fe05388d909edb6e72384266f981023669d22499925e1ea9c4a09686767968f6aa499a022c4849a1578366389a09e39e835d082c12603b413304c820a381865504cc132082864a0cb820904cc20a092820a04c81f38bf91dd04cc20a262820a04ca5b247741330cb908642296b25ab96425888a7e386871e29a8d7237082c219a8fda3f78fe63fa83328daa2723ae8ee603b86aa56087ce24ba6aa05d8552114969a07d88ee07c95ae04c83e609e887a0bf8f5e0b2898e25d80baa498fd20f0957d082c33e38182090cfc08a0cf9d1a7488e127479a7e597433f0229d1a5978b1e0828c3a71283ea19d825a0229d223398a7e723a27e406a5c235f8f6a3f68fde3ae862618b858a69f8b1289ca36a2b6808a72382c2499925e1259d1e29a8dba1aa8b7e3898e963a2832a03ba6aa05d85527428d8e2b8833e149887a7748f4d363e47a0f94c3b02290e65974b1f38183f928fc9f61e7985e567a4d268ba1de28f8b2a9b7499f056a53102ac36694280c602aa8ce089813607b498b91391dd082c08a0824733a61965d082c20a65246570cb864b0c69559092c32e5aa420b0c4965d022c656022824a5ba864a9b597de43590d2082876a8c3984e5ef8cf235f8989195c08a19287320229846192824a5baa6d65f78d7619597be33b898b192808a09296ea9b583e698ea3a2613a60e34d83a660480a6245a49260d47338ec9849195c08a192824a5ba90d621c424b192a3b2022864a0f9984a092873289d865661397be35ca3a29cc86a2604897360d989a5dc47331cc824a26280ee022984a2a082ee6118e12613a3a21b1a8ae88b9ab29318972604979a2a9983606897be3378f222758c720558802775825e)) (q (ReplayFast.packedGroup 6 0xcc82ae385820d0abd4f645696b909ec92e05d862228d8a9626b82fd09ac32e09e417300784320cc831a05c85be09a84f227d82ae257864a89588b26ee9cd676094f29aa82c235f86be76642af13c89f609a81720cc8432007a2560ab8d9a53c8b5a52042af09a81720c6843200782ae32944f309a81720cc832e10c801e4cb96461c4864a8bf96b509ac1720cc8432007826a27d85fa13c864a185a25653c461705c8432007826a17e84f2192822216f831a185a2fe22c46179aaa2fe7609bba7668be68dea42e75645fb09a89f605c822216f831a0cc84320078a5e25287be1e293a265ea2fe24b85522a994b26688a8a35ca1fa1928db628a89ca1f18fca659a02a84f8f3a8808dc62588896852426b05c831a0cc832e0078d8e1858c2a5ad41730c683320cb8432007817250f91ea47998ee5819a6e9aa89f609a9c110b4c2c235f86bd09adb222f99c0209982aa084a37a90b9bf505cc2d205ca3b205c83320cb801e18541730c6833210c801e00887be1dd89f609a895e1a993a201f99a263199321ec892e35c997a15d8a8a1afa53a4ef8a2e66298a2141881205c856a0e8a0e20e1991217ea25d1a9c01e10c826a257877627d83320088a5e1ef82661a9902a40b94f250594825328d720b08b36897822a08986be536891606183922a24b3727d94ca50587aa69aa3f60538a362368a8a24594d91a9c9f6099a6aa24b80162a28a368fd82fe1ea814e94aa42e8e380924a292a64b0851727288fe145426b1dd89f6007831a0cc843229f8a5e24c8c024e882ae01f99a264c892e35c997a2a28a2a28b817e662887a1738f5e3f68ed689fa46e1a99912337857e09ba52a270826a5be8b35300c7760cc843229f801e2978932366902a40b94f252094ca1768d720b094623708fda3d385ce21d94da0648c01366c9f6492892e9de4777007831a0cc832e10c932e55796469aa82c235f87125a78d9a57787760be4d9b00783320cb932e10c831a557a6aa5a7964635f82c25ada5b25898dc21ddcfda173968d0b4c3320cb801e0b4a3b2185e2fe4cb42d30c683320078dba0b4861653c42d3007843236684f227d831a0cc8d720b493a224b997a15d8a8a28a8776a1a86d2628477735c8fba8afa2b291b9912337859209b8ad90b4c2d60b4a28e3e586d210c8d720cc801e0088df253294621dd93e937cc9f69aa86529da93be83d803e2af8aca48091ba4a9917a05192c2301cc060e1812e2f99efd13cc70288f84f136ecd9a0c683320cb8432007932e55795de5ada6aa1c98d725a782fa3f6a27236e86d256c4dbba1a968d366c31a0cc832e10c801e36389f61e2913644c93a26688d7265e892e2a28a3228d83966448dc23f6a272a1a86d2a754d8f4cba44e55748b300788b1329c64a6684c2b10c801e35c889219287265774b338afa46d257c7261c49b5922cd8ee66884f219246170b599a24ba8f9605ac16a00f440b942822615480c6a33840a25781f6005816515dc8b20318576a33a58692781f500fc2668b4a6aa005803d10cc01e00887be0cb83320c696ba53d99a610ca6aa76789f62529c2624ba2fe76b8aa6320861523bc7a23ee461706582660aaa42e23b44b70318576185886a2da84b523bc94a757a99e1fa88fe85f443327d92f24bda38d0e5c5921df84320e547a329ea52500fd3ae00f822a1db44f31c9872a63142af1c4872a64c407f0af82c264c401f008807e2cc87a20ab831a280a25600743cf2308df5007c94a0f3801e13c43cf8ce833223b93a5007d3ee6918a022d1826e3408642191877e00742af1e88b3201f80221ef82ae0f3831a13c43cf2808b4632986ea0f3a3ed13ce33a3f087be1eb852213c84de385a16619883324e144f329784de13c9a1a0628cde315a2850abcb321e8807e0c682ad137c3324e942af28084de340886e09b894e164a6e24fb87ee7978646889860e0ab44df90ca33a1b58a5e0cc8e724e193a64e4939623e83b68a943cf9d88a722458c2230a8d8a00583ce13747a3008807e8ce83321e849431df8646250808d2ccc07e0cba33a09e433f1c98b3101fc33e8ec807d316cc5a70e870a6d04c6b7c59eee1169f7d316c7161c19b61311c7261c793f9078c38614182660aa81e2837407f0cf802201f4ba7099a3ae28d82fe0e989168e8a33a2e5c02a1db8b8f9478ba501fc2668eb8a360bf814e8fd870228a83a624588fa8e8a33a280a2922d1a4f2024807e01d89c28158cde0628c560cc8a5e2e3a28653394ba2e594dd2e3d4d252f8b9653849572f38491211d41a51994de33c8cc90cfc9f2895833d195c9ca1fa8222870a48a255433f008833e0cb884690ca33a195833239c8da2617a7324cc93224c7932623e879635c82e22f99309195cb8e0cca7324c4933226293263708d720b08655211e33a211433f8a3833d2dfc9ca960433f0cb833e2df4c3b0cc930d0cfe4328ce8b8e0cf8a7e8ce893235c83329cc93124c793263708cf2272989a2008fde4c28f4a094a10d) (ReplayFast.packedGroup 6 0xce832e00783329b080ea02c816a55082b633b80fa1e3954505ae44e18540b31e3857d008c0860078e1e0ce8c6e0cc8a5e012816a02c81e209b86b61c8802224d864e61e40b30e480b2366991a0e6993902cc39224d8e1e31ba44e16f98f64538cee19a88d20b584aa93a8bb61fa821262a996e24b80b22b343934ea946a981878a19a80fa522416b021833a0cb83324cd8392913a5b20f040871fe915a0ce833205a84f21f287fa02189f60078e1e18693891fec33a0cc816a13c87ca0cb801e297893223895460b08d760d88fbaa2b95561e895511f2c7ca45687ca00787fa263839a4e147fb0998a5e24c801ea2ba3ae8e88a360bf814e1fe944a51694560b08d7623b83611fece1e31b89ce33b866aa0980fa3e7947651e862651c47cb0cb801e15f87ca2c295420ad8cee03e47cb007832e9b086179aa8c6e8cba61e18889aa28c8dfe2f686163878cee19a84aa03e85e1185d61e586a81a585457f4c4839a4c544f305a833a0cc99ae0cb801e012857e456801e012832e15fa3923878c6e29793864e08cee19aa4ea0b984f115fce1e31b89ce06a953e54e95421c584e613f86d254d416b0078e1e0cc833a15f816a18589f61ad80221869939008c01e27d833a012a6aa00580223f28f3a2b4a8a9008c01e3878c6ea27802248fa38d1adc9f6522861b2b493e5185c57e0ce832e007833229789324cd8392593a6aa0b08d760d896a63ee87a224d416b0078e1e31b8a5e273804a1ef83c231687aa27d816a33b866a139a4ea03e8c12084993a48f924209c88b105ad46a6469bd64849a6a09c8169139c66a139457f0ce8332078801e01289ce31b8e1e0cb857e297a6c218585be33b866a234a82693a8fa2084a1ca24d88062ed842a36186d263d46173879336579962e979850619a84aa56287e621aa7f9078c33a0078e1e31b8332186861627da28e09b93aa0788936193c68e6ae96fa65b46178a3839115fc57e16f866aa098fae3b987ce1c0871688f98cd16fd46a6469bd64848f960b5816915fd5e658b866a1c584e7878a8250e6ccee0e643c3007832e979962e593839b19a80f90e4c32e559433b9b087f62c841730b5803d012c31a05c8049078d87a440991905cc332007867e16fa6c21fd87be3868ce632680ee04c892e8bf89f60f98a8a2998a3228d81721c6999a8a9a41a9e884e664389d61c087261c48fc609b9962630992e3a980ca19382a615f861505cc9f62a28a360f98ce638682669aa924a8fd82fe1c0814e9e89d926ec887a2f985466939d521ffa20603287f9012c04a8ec83c1012c04a05c417b0e4a3ad05cc7be16f86f1012c01e9b083320f0817a28089ce8e9a1ca3e8804a45693a63878f9266b9385012c01e1fda6c20cc83c2280a3a68a28fc63cf8e5219fa2c20ce822229786b616f8aa666a93aa454892e387a5ce05c891224d8d4233a8ce22ed8bb22eb8a2262a8a9a0ba856a39b889e012a13d05ec01e0cc83c219fa3928a3817a088915a53ea6063bb417b3e5814e1e2a28e8e489f60cc801e19fa6c21fd80ee76a9c7a05e892e24d8e1e7658a8a28a81e212d9d56275864a3738f91078dbb671e92e2099a812689839a07846b716f915a4f143c30cc8cfe1ad832e0f0a2fe09a43c329c801e9b087f604c8c7a19f85be1f2a4422a4892e0f047cb8bf93351adccfe369801e9b087f604c89ce297822231e867e3aa857e8b0835616f824281286da37284b21708b9e1f2845a80f86b68054cff007a6c21fd81320888c7a19f85be330c2429f44c9b29782226cb40639328d69002c9e229b806204e800a16d40fb29680f928fc71a531408728f80850c3e28e0c3491b340891908ec23a00743632968c9903fc6e603f4047011836132aca5e392404b2b780492fec08a5fe47f734787f52b5cbf22fa8bfa0058ad5329e5062fa8bf2a4b8016896403b00ea7bd283ca6228340fb38780f9234ca5a234487f33f887d24fc9de352417324f81710b8c8fe0b84c9b387a8c5323c6766a24c2b23fa1ad1c6cd1e1c6496f0879a1d0adc66a1a4954108cca6e25b8c9a3308232278893a09b85920d4a3e288682b63f5807a38e4c1b863a8b1304d48a1439b611b0c7261c495c5193da321b042b70ad8d161934c0329aa2468e299392c2c31a55146132c286112f1e6c245681312d6d646581a6765ae4b53631815a66245472f985463324b3708b8181007c01e1fda6c22c8c1320cc8a0345680ed279c92e4e8499f09b8796060495f2f9899d019c0620198491192c87a19248b3099a2d241e48973048c262c848132f1a35aa0147f700783328ce87c79b080ed1a9ccfa1a98cb2323a2ea26147b32ea88a51ddc50661b42b736782b62b542fb35da351091ca0232c823209182a290f82f91a9c9e632a8b52355464b23f8e35185c21217b45fb3b1a3f113ccc1a7d142fb1fd8d610abcbe615182f9083cd0288d40236f7a38a70a401f05c801e008832e0cc82ae385820e8ec84330e9892e53c420f05c8022007832e)))) (q (q (q (ReplayFast.packedGroup 6 0xcba5d64c8932602a887a4c582c2a0740b3860a5227da40ab1b58021021c0228bf80cd012cccea67876d00cc0328bf802100fe8629028dd100cc02200c803e8ec8332012832e008a3fa4c0404b02183329b087f604c8a5e00789ce008804a0cba8ae9008d8229c8da64c2930e4c793261ba932212c87ea23f8c6213f8422870a5623c48c563a38dd22ea8471021c332262407368b879276f403f202a3b20084033008a3b20cb8332008826a3489335008c31a00780223398e1a9b0803202189f602c999a273803e645826e032872265fa25e5be9876084996a1a3817100fc03202ca6c2666803e0088a7e00780ca65f807264d82c235fa75e3f6a7a6173887605f998d01cc086032803202c804a9b0999a00f801e00898f20b5914644f807213d80aa61d80c6a33816624b81f502ac5121b484b101cd8f20b5869a1c7866a273914644f914244e8ce638684e61f38c5e31d8ede3b88eb28af8f6e8ac9b463538d7a2c38e2639f8e9a07f813661d807202a80c6150a8ce7e7a49e07b413719a87ce3b88f6e8f5996a24b85521b4a3b9032c03213780b30cc801e9b0802200c803e021878a36691de09989f652194ce0b08d7e9d78fda17394de06482fe28d89162a2408700c906200c803e021a44e0cba6aa9b087f604c801e00896a259282c235fa75e3f685ce5a440870d7803300f801e0088e1a9b08a6a02c89f60218d9a00c826e1c880ca1a382aa61b821205140cb00c872209b89f635c801e386804a9b0823a44a912e63a986e24b8a8a5be8a3228d99620e589d62cf916664b403329a801e38680ca08e81469f88031032c9f635c801e386804a9b0990e44a912e63a83e624b8552370840a3f68fde61ba2723dba86a8f5989e65880caa1ba3be098816d021c0220078136021a6c247741379b08135051c9ce9f7413708e91dd033c32e0128c3902cc01e008a6c21fd80b204c403f012813603389f605a803e63291c26c987e28e3403f033816a27d813600780223398e1a012a6c224b8a8a00f999a63c997e273857661d868e051826e89796fa084996a05ccb3e1e1a5f9051c136033816a27d892e2a2803e01298f215d9876007868e28a802237587be1ed8ae2645403f28d80221c989f60078e1a012a6c2099a6aa8fda76a0bf8016053803e8a3814694aa42e8e380924a492ae4b285164b641477069bda70582d2701403f053a6aa27d8022375804a9b0801e1ef87aa05c86520b5a0f61b4803e2be8abe2b292ae4b2920a45b814630141731c98ce63869bd27069c16701866a2738be6209887a1518b3a6939bfa1ff80ca98c416b04d8172033813605a84de27d802229fa6c2007a28e0cc80ee53394862738a5e89782c235fa75e0848fda390a1ca9e9a59e0ba416b033813613789f600780223398e1a375804a9b087f61ef826669aa8120538332510903251994ce19a816a2458a8a0788a36061a3f60b587a9078d466099822aa33876e12ba0f64f0806e333859e0e19ef60b9a00d05ad4661c994de2118be621e85463f79a4e52e8eba2659a423de93c1033c136033832e57840cf05a813603380221c9a6c21fd81320078e1a0cb95628a3a6aa59296a20b08d7e1af9691033c0221c9816a007a6c21fd813227381363398e1a012832e582956258aa6aa19a96a22098cca2ce8fea3b982b61f3958613d84fe12c8366033967e151969105cc332506416b0d78137008816a07889f629a801e386804a9b087f624b8a8a28d81361c881729aaa3f6005870269288563fa8ee60ce82b646ca38e6c7433b9da872267a916a3e0803d0adc68e14a4173007817208e9a4a1a38726618417338698c261b87261a38506894885504dc92e27d8a8a28d8e1a37587be04d87aa8fd85226928856630990e63a8fea19a85763b9817104dc136692870288f833d04dc92e27d8d723868ab22158fda3faa2723b995822ea8136630990e63a866a15d81731dd87cd04dc92e27d8a8a28d8a2a9aa8f969da813646c81726c741373868ab20e487ce13d8dd6099a81214182b612d83d6880916a67a82d604d42b70e482662ac8dd60ad83390e4c68e19a865267c433b38687ce13d850630d8b3a3f489d61949a090adcb2a2708b262a18d19078e6c200787f604c832e69287261b086368a3953905ac0229b0801e05a833203b9a4a1c987124ff416b05aa6c2007a28e0cc80ee0f2937d05ae6c2007833203b8c4669240b308e80871f09a49008c31a02180220cc833a297801e273a6c245694fa4e9a8ae09994de8eb83a6533a3a228d88fa21e94ba16782fe0538e361458f1a024a1caa30876d021c31a05a80b20218022418a61e9aa8022007833a27386228cb8a3228d89aa26b8dfe0bf8bda053832e5a8967e5a48802192a81a1fa88fea12416b021802205a832e238956105ac0b2008801e418832e58a866a9aa96a224ba61e5a49a6659f40b3008835d021ca9e008c31a0ce8332021802202c80ea456801e063938633b866a03e878e4e240b30088086) (ReplayFast.packedGroup 6 0x33c01e92a80cd036c03200799ca03680f70ca9429036c01e0369c4e92a9c51036c0f61d280d903dc01e6dca4aa6dd40db0ca801e04d949d033c32a5284033007832a87c892e529400300c800100ecbe6240815a9e7403389b8da612ca3b21b98032007966257c966a5528ce61b680f61e5a6c25978c9a16e827203640331b9801e572966257c966a33986da58ca4ee3f6a1ca08e400300c8afa0078102033849600082aa9b0a3ae28d842a1ce82c9000cafa0cc842a00091920b2400300781021e2803a0004333007810256c95ba54d95921dc842a09c89d695c8b7a16395968a38181033c0322be8f0603382aa9b0842a05982cb62098aa2df989d0aac01e04095ba08bd5928aa842a2df8089033cafa1be801e04080ce9b5842a628988262a89d69608269033d5b256e953656481fe8a3874a565403300c80cd060c77203641071e58266617822e267403300c81061bc853279840679dc8192005876609c985e00e827e14c89e225982820608f9a190a68a34284d69ad806508ee3a68bd410700c81061b2877e007a28e552a2aa168410700c86ca1df801e8a398da65499566538d723398c720b58fba3f28fc68af8f3a3db8de68e98bda652853a10b838e61a89fe241993d00cc496041833214c823a27d80028aa87d6008808a1c080a600c82aa63498d663c98e20b08d7689f8fda17384ea63942ab0b299160aa98f90b2e67664d8d72320880e93e403364e99aa646858a63d40030008a4600c98d263598ee63c8a7622282c900cc352645991263e80323f28f3a8e982c90d4ccf299d993205a82c9000c496291993a66a991a452915263d99a60b08d76160803229a865e33b8c723ee8fc68418a1a3ac8ec61618ea625e898225d86ae17a862a2c58ade0ee8b12000433f3208c7a76b423ba6f82390ced64a58aa676582433304186f10cbcc820b5430b0079c960c29bed0c6dc9299d9c4d0c2e67671442d729aa2450b4c9f6099a8120079bf274b927e7159c9a74aa82e0b0858205b865e31c94e629b87022cd410704186ca1e2801e63698fe65499560b4a2aa652a582272a43264f42d3007878a654995633c89f66538b7a05a89d6652993e29ba7a9041c6ca04141ef05a8089041c01e59995f259a81068aa965e96089ca90c9651041c01e599966a5848cf257c96622de816a275965e2419651033c0ce04181ee0b586f29d6803a180821263598f20b498ed0b5c6f29d6821200e86020b5830a66898ca64d8ce635f873e37a8fda872a3a686ea3ad0c2c6020c298c664c873e0aa82c90c2ca6a9d6821205182c90b5d9aa64e99a60b4d3e60b2d192022403b09b876a21c8cd220680390aae5821f6897e2cc8fb907dc01e74b80323ee8fca741a3b63cea3a6748a1f224899ca2459cf25299d16056864907bc10600781ee57c953e56f95ee583960a8b7873e28d82ca368960607d832e05c41ef04186f20aa9562559953a5518d721cf81ee0b0955e27ca58a3158c023ee8ec68af86aa37b84be12984ba15993ee2d1a0ee86a9fa90aae2de09f876a28d82ba0c28da20b582d259295e25ad8d7e1cfa7563f6a1ca0aa42d30538da229a8d720b49646577873e0c6432f3158282022431b368a5d65a388da5a742d329a8c720b4a2450b5e2de28d8da25af964e5ae80320b4cfca3ce82ab8e9826b9b08089041c01e041a28e09a86ca636426b1b2a28e00798b6655826a3f0994d09ac01e8a3995229a8c728918fba3f2a2be3ce8a128e99946a179949041c6ca04141ef29a8c728918fba3f2a2be3ce8a128e99556a178089041c01e8a39549033c0ce04181ee09a87ba35b426b09989f6456a3ae13aa6c228d82fe098c02a95b41ef03381ee041423b550956654fa67655141ff31c817107bc1ee159a3a29b0808a07f823a57a962a2df961508eccf22d6a73208e95be57b85e658295fa57d95fe35da49108ee6765928b7e58d41ff022a5e699387d61c081f6960816a58a41f757b888a58241ef5af95e658b964e5838a6a0b0872e30f8c723208b5a078e2aa022410700780f604198fe647995699d98d9041c7aa68ba3f605989f628d8a8a099a81224b891604140f7007963257c961299d9669033c6ca00780f663f98b6654995663680ce6538cf229a874a91b8fda89ca246320a2aa65240f703d81ee07840cb00799ca8ce80c907be23e1c0801e059a6c2032dd2a7139d26008884a03241e303d801e599966257c95ca584966a29a8cf21d2a46e3f6a2728918c828aa965d03dc0f688f87029b0801e9eea6ca05b81727479bee05a9c5105cca6a365416f007a7ba6fc9c56748816b1978c99059e6c22e940cf00798fe62d995265580ce636413700794a250a94a629a8c7203240f7007966657c95ca584966a033ca6a31c874a032e74293e40c727580f502ac226165a45d021e81aa12a24900cca6a8c6401f0c6801d008ca5e29983e5007c032008a3b200740731e5835201c401f008a2fe9b087f604c8a5e24c801e29f8a720218332)) (q (ReplayFast.packedGroup 6 0xb5a5aa3ee8fca8af8f5a3938f3a8ab82ea258888e70c422f00091920228a5e08b8afa10a892a27282d6960862e3ee82128afa75a8ab9a5108bc08a08ba75a08483161b2848610c833a3398c9a8e986863caa2be90194861c899f5121ca5e0518486456943d121e582320897e272a5aa72895a2520422f0c5822e1b282ca0ced15a51042cb45682c908bc316022822e1b2915a4f1943e9b4817108bca5e088a582320814627282d63eea2be8ab94625689c5907fc0ca07f833a08b8af90cec9f28aa808a090849658282221b2833a8d0891a3358c4a1708486122a1fe5a49ed281c88a281944970c58496022a58232086ca25f89ca96a96369879315125e33a4c341ff03281fe58296065648ce6125808a31ba5aa1b295ed125d9ca41641ff03281fe2be95b229a8d7231c8db63f28f3a8e9808a672a89907fc31607f808a12596b68e98f2a1b2a2be9019649125c222297a582320814625fa5aa1b2964507fd9ca4cb933207f87421b293150eec0020ee83d6583442f45694450f5d15a0c594450eec00203283ba27c83d69b0831608f842e3ed423f09b8d0294a8526691823e8e5442f9b0808a1b285ae10b9c8653e9d8a7378582568867275887ea858442f9b0808a8eb8a520af8c82456946a522a6d230f43d703296be0c59336672a61e0228242117a7fa320a076951a0650eec00203283ba0f59192022833e2a9840b8e8915a52f867253487ea86143d70c580010eec0ca5ae96be56e83164cd99ca022845e4f983971b2964d08ed9ca0c59335032c01e03283960c582390e5c01e6fa82f20c59429032c0ca0ee8fc20e582be2a0801e5998a6a35ca6c259788f224c8c820b58fba3f28f5a3938f3a59582ea22389610eec01e03283960ee9d260bc8df90eec6f235c8a6a00781020af8a820c583ba21282d63ee8fca3938f3a0f58932088a3a62588f5a0ba888e73f43d72859d190eec01e672949e33981fe31c87021d482d65008fba3f1853a8af8f6e34e8bda10b838e4ec89fe241948d0e5c39600c41378ce9319032c3ba032801e90c831610283d604d440b8ce944d0f5e2ae3f6a6c28cea1ca03b948e52483c332088e90eec16e0e5c01e8cea47105bc01e74aa6c205b4393088a5f9032c01e00c8392713874e0c580ca527439300782f203d81fe1d3835f0c5944d03dc01e37e40330079d2a0bca471000c03200080a336986e612c406719d98d1000c03200080668bf801e03d406700c8066000409702593b2028948d025c09a02599f9019c01e040801e01999569b0994a0c6a26e6534067019835e9b0a26e0a182421a2868209f8a72085801e681927249b832a0a68a9252780bb78fa2d2a5680b90d7c2160a183539b082428134283007832a4e342070a1868a19940678bf86da019801e078882242c41e3007832a51b4067085801e7159c9a19685820784033000806600c41e3813820685640670198282078830b0caa33a4e041e30198282078832a8ce93a5078c0660a0830a35c8892078430b62aa2aa02288921b28d7664e4283368a2aa28d808a8b7832a0a0830a2be9c2a5109bd21b2a6aa1e79bd90c2cda228da2de0c283338ce8d728aa808a50894324f286ca50982c289f8fda9cc85ce50d430b8ce94450a0c32a3688a368b782822be86ca0aaa33a0b242ab8ce94f90a0e2aa022821a0ca89d2960a1fa35da33a4fc86ca5224067019828263b98f263d8a6a0aa808a08681450aad9ca4304283019828266899aa0c6808a672832a4e9428308580660a18a6a0a0808a0908aa628f89d218b8aea669428301999ca42f80db92a832a4ea406703680660a0876a617832a18894410a0dc220a18a0a0a0808a090821a8134283672a621019e3a229a80da0a182aa1daa28e617832a019808a274821a0a0862e18893c50a0dc264f99bdd019c76a09c985e8a399ca0a0943e4f294465098c5605c80661cf93f50aac0da0aa830a6949a6214f86768e082690c2ca6a0caa6c202289d208681466fd9bce50f825a33ca6aa1589c124589c010aadc266f5a94619da38202299ca43840db0368afa0ca82aa1da985e0c2a6c2022831a18894f10c6cce6629430b18894f90aac2860c2a6c202282422a98aea1b282a90c2ddae72194fa844816a0c242cb519a67652142ab71fa67673541ef35c82a9036c32a036842a276831a07ba28e0b2431b92aa5824fa830b672808907bdb0a4fc9a86672853e07b40db036a28e0c282cb0a1a6c20b240db036830b35c889209a40db29a82861b280da67282cb02282422a988922ba82ab35d9cd9036d4f6981948a277a7ed00cc00200c801e036832a08ee33a50a40db007a2aa08e80da35c8892462423b0ca81378ce94a1036c01e0caa33a5294033000803200798da654995692a994d00cc032033e28e1bc40330a1801e00c8132090884a2a9821a36ca04a8a286663f1816e0b58a0900cc01e00c80ce0c280da67280f5036c01e92a8319033c01e036a44e03d80da00ca44e00780ce0ca949d) (ReplayFast.packedGroup 5 0x2282422a9816d041c10600981060cee3b229ca6c2022824208886220ccc44631881427b441070cc91920ce844604183ba638a33a8e8812e5c981420cfc6727d7410711181062a9844628f833e63843bb11181050ced19202284460ce83ba0f5997e8cea3a204b814265a83ef19c92b50f5cd361dc8ba50eec4462a9810628f997e0cfd15a04b81427e0433b464808a0888a5e35ca5820cb814625f89ca3ee8fca8af8f0e37a87020ce8d368cea3a29cc939265684c2657433b34da3a265943339b0808a090823a111a33a0508c627b486fa088960a54f95fa35c84ce91ea3a29cc814e3ee95f618995fd08ecaa6090808a8e8816e582960657e95f62ae81ff909880505bc22281d816b320a5c65ad40cb00080ca05aa2fe29ca3ae00781fd032c002032a26e05a40cb00c800203289f68958169059c01e059416b11186fd059c12204b9491032c446007954a59895f2339a6c2597816a584a28e1bb403300080ca00c816605b831610ba3b208e42d32ed9f7d08ece7223ea2aa022a33a90c94fa42894d252f8c8207dcbb6080416f0f5a3b24648aa60c5a3b2022833e1024167059816e89b96bd05bc03205b960e0af8a6a08e808a1178c820ba8e523f3a7da5a5416f04b9695059d60e00c816e9b0808a1b3816505bd6ba58396be31c823a2a9845e090a07500cc03289b816e00c801e6fc82be74b8a6a8aa9d220888c820ba8e523f3a7da741416f007812e74140cb000844600780ca5839bf263da3b2041e6d61be40cb0008446032810605ba2aa022822207da3b21be41f727c82d289596bd05bc106032a6c202281668ec84461be41675ae964e0b083c65a5410703281660418a6a05ba2aa02282220b4a6d639c998223e81f50b4ca6a39c88fa5a581f704b8bb628383ee9b1416f0328166041a6c2022822205ba6d666989ce87e8a220f1998105bd5665aea28e979816a58b41678ec93d2559410766aa6d65af40cb007995659a80ca041a26e1bc4107007995627da2560079d2a0329c9a0b0928249f81f67419b7a0f182d20419d21032c78a059a28e05b40030008312032422f1a2865a72040cb00080ca36984b21b9822d0b2c93a306422f89ba3b200796620bc81ff0c59319032c00203283ba07f89f608b8e728aa823e23e808a0b28afa10a89ca9609a5a6949a3a8ab8c563a442cb8aa808a27d823e1b283160cc82ca5109bd26f68eb61e743331b2a2aa0228da2294833235c89320af8a82088a582320897e))) (q (q (ReplayFast.packedGroup 4 0x113a0728b1a02102ec28602ea26e036808a09089d2085832a8ce84460509ed204b90a296094cd036e2aa02ec2160a180ba036824281383121a2865a64440db278a25602e99ca03683120ca93a692a93a1036d9ca03694f60c599a5036c2860c480da1ae40bb0858286111a6c209081768958cda0caa04e26b86821a2865a0a693be480920602e946105dc08a274828609082161be8aa61d784ce2ba822e9609c7e0ca865a53ca03e05d874a6ee422f08b845276b416f00c800205b84461bfa26e08e84461bba28e0a1801e0cb81320c682810cbc44691f86fd0a0c312653423b11186ee007a28e081c312655416f000803211186fe89b82160a182060d441070c48281032c35a1a185f100cc03200080ca041833a0094107041816e27d823a8aa831608f832e456944250c942235ca2ae0cce28291e432f8aa808a3688a5245683160af8446050a7328e886720cb94ce167882d0cbc93235ca5820cb89ca3ee94aa1e894ad08ec23a464915a022908e27da3a213a831650b943650f943204b8c2908ed192456808a088844605080222a983164f19f8204b8d4605194cd05bc16e08ea33a416423b05ba33a8aa808a09082220cc416f05b905a672823905be6c2) (ReplayFast.packedGroup 3 0x5b80da0c48309036c4ce39c832a08ea44e05881ea077a02e0369ed108ec446050943204b9ed105bc08a08682860908aa6813a07696e866e19d99ee08e808a0868a5e274875e1f5832a15b816d08bd8f218b98f505bd3c6511862e51040bb00c828605b80ba08b86ce9b0824200c82160c4832a81386821a2829a78f830e89b89e6336430f1da827e0c382721f5a68a0fd93bd0a0c2420a0422f00080ba05b803211186fa08582868a3a6c2090822e0a0caa681d823b0c48a3d08bc75627c8d029628d6624685a617083f218e40bb05b803202e800105dcd7222440db111846a)) (q (ReplayFast.packedGroup 2 0x65040bb0c5995500cc17603b400300c8002111801e02e80da00986ee0588286007a6c20909be6086a26e6f29bea19da04d058e28e0c498d9036c0ba00c80029b084461bf808a0868a5e27486fa036a28e058a58a315831208b4163022821a0a18281036c4461bf808a086828609086fa) (ReplayFast.packedGroup 0 0x58c01e2c19319036c01e4e38126)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,34138554397),(2,7508039349379213),(3,66975412),(5,105667),(6,617748710191453439808790061),(7,33309),(8,55622173),(9,34007705645),(10,3826312857559310479),(12,1957953457542369915408),(14,1182883606523211701777),(15,1197068930908651354942114),(17,20080191621641),(18,14595424337561),(19,13766481746569),(24,7508039349379209),(25,1681901869892786732057),(28,24607800985),(31,8738527338576411),(33,159987345389664694688725371972),(34,55673428),(35,4439156312191880854),(37,3609646665553687049),(40,66421292),(42,12599999410835),(44,3826384594500880396),(45,2291222083897920880670),(46,4582423495455029777),(48,7613657560721541),(49,1356437338174791301742102),(50,5552700028527858196),(51,17343126005919),(53,4546991803461548048),(54,6766276453612045),(55,31858449579),(56,66976494),(61,8879675265793565),(62,2256065243031828024),(63,34007705628),(65,13215383697945),(66,7259960828305030),(67,34283288223),(68,6556273527832214),(69,15146524702379),(70,15209858668683),(76,17070924277789),(77,8774123207536656),(79,17554119163042),(81,2310320030668073492),(88,6766277557238296),(89,13213478697485),(90,2328764793665724115480),(92,2310320030674353181),(93,4512343800441369),(94,21380803726),(95,27836112529),(96,1783467932368865934994),(97,1912738515754624294532),(99,34271477401),(101,17488083483724),(102,34273578143),(106,66942623),(116,14317310190089),(118,25953123985),(120,6768200606300697),(123,8953897938122360),(124,66418220),(125,1155014171013486500364),(127,13413851963103817),(129,4582423495455029785),(130,7468993781971469),(131,33476144821),(140,3843905732552256153),(143,2328782952935116859545),(145,33476143769),(146,34291970741),(147,34290890415),(152,1959072183070905409679),(154,98900),(157,970257758893682991108),(158,45956753),(170,8954181272008720),(171,1182883747260702948399),(173,5769119446458719785),(178,8811240354029709),(180,4256332673220631052),(181,13378874565257245),(182,4511847916955588779),(184,2201632750865519133),(190,5660923447029295645),(204,6904026835088333341),(207,3826099891331958796),(215,3465177973749464605),(216,13378667591008827),(218,3247949658856372760),(223,8315629300903981),(224,4545198019899832856),(228,11968538019654173),(229,4582459714125198360),(230,4406372993365559),(234,12003168329413652),(235,15966584522793),(236,4582000870678608405),(239,33480855193),(240,11971287873524277),(241,2182738189799930394),(242,4477021452534319),(243,3525620247302144556047),(244,2356526113318666593442),(247,2291985805262741009),(248,32809003720),(249,55617612),(250,17131724417033),(251,1002989129913327305396748),(254,1003044957732716289269384),(257,14252095644302),(260,17342454364204),(265,34290916073),(269,4566275111548688429),(270,4257600687010240020),(271,34291942065),(272,7472857267919019),(276,2290644072760118110740),(277,8315629300946989),(280,8315216172442157),(286,4258729203122394769),(287,8069751821128356),(294,66974969),(296,2291004712230436768286),(298,2310249386641492024),(304,11689812091492881),(310,13150429730447),(312,16449638321798),(313,1182775450380275314224),(325,2996110820121608),(329,4548403927118080153),(337,1182883606523214594607),(341,6768205737049151),(362,8916518181099685),(364,4477016615448117),(365,28640880781),(368,12254117429301),(369,2179892327468521244692),(370,3897949133696745113),(371,14680278366460442),(372,2254759109459098774028),(373,34273574542),(375,16789602893877),(376,3826102160669832216),(382,14539880979524125),(388,28635650213),(390,1021721798097765565494813),(391,1118157802722487996950),(393,28391767314958),(395,1182883855358457063956),(402,22962928652814),(405,435243146983887380691468),(424,50689711),(425,8989158971638946),(451,4477021452534297),(454,4547099902016285214),(460,3825818348161105949),(462,13284240077358),(470,13414058936268319),(478,2310320024755400237),(488,7444245411029359130),(492,5989125334282572868),(497,37791760),(503,41759368),(507,33484271257),(513,11971292707461705),(516,2356471823417666525858),(527,14819778231545352),(532,28509047433),(537,1763956188262882906671),(543,4494291464779302050),(549,17557485871778),(558,1948551218563944980),(564,2310249385299308599),(570,23380213668425),(572,7472301440264725),(573,4474336141520158237),(579,56729289),(580,6849877880154915381),(583,2236351566489428515490),(585,4475184080966464665),(591,7444210364093853209),(592,160029102330767973100937896611990),(595,8773783801650841),(597,1144937565420602396853388),(599,11760318273576465),(602,6777820216993808949),(603,2310108439505037849),(604,513558962170935216609455644),(609,34290916532),(614,13449173914909719),(623,4493199441556749978),(634,8918858812723353),(655,4548368741397228062),(656,6849877879483832877),(659,2310249450124368401),(680,3826101749158275102),(682,8777842688102597),(683,3609434864208868382),(684,3825468013987004991),(685,1154040476428250916881),(688,174907),(689,1626380856105914081804),(693,17556010027170),(694,2272848032462062309526),(698,8595173534886425),(710,37821063),(711,17136699139225),(723,6147312206783207962),(724,2291113364187472470543),(732,1952092667828043727807558),(738,5660817687215626781),(739,1177772877886450363866761),(741,603048103486318153314934927),(744,129743),(753,33324050461),(763,605636478632801317969425),(766,28476211228),(778,2256062974486942220),(787,34290891956),(794,4257390680311093772),(802,32132924094),(803,2256064280956516889),(809,17557489052322),(810,23376048437785),(816,2328764795594575212564),(818,6886012573481468463),(845,49888921),(846,26267918594670),(847,4546888381588585999),(852,4088545417140809),(876,23380213643801),(920,605618033333971494940757),(944,2328115855856634202688),(950,2292234983696002589),(965,2347284861422730773008),(993,1948551218833166868),(1022,23384642853449),(1023,7444243346351745565),(1024,8315629294612525),(1028,211),(1037,2310315486312421914),(1038,16386971763373),(1041,13219285729324),(1043,591164467545044962530333),(1045,2179892327468521247764),(1052,2310249035110557708),(1061,4545197467434758672),(1066,6766277557256221),(1067,4546394698167630361),(1075,2179891545427051039252),(1078,14678209252042764),(1079,2310319541298420253),(1084,4263157299426316),(1093,984165112332262958710294),(1095,25945775150),(1121,1173570162493812405807),(1127,520190349187983817323542),(1138,2310249382205471257),(1150,103065),(1172,4477021452534331)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x872871211297c61f696f201c8d8660b977a08482b697e971e0349819112c01e4db832e112971e5bc80d260b8d863fe98190b3c7c21a640af0078ce62159a4a3fa90d643483e65dc8ee69d282b603b971600e80ae0b39835117c01e5f29a4a5ef40bf19a826600788566928fea43480ee3b987ce0cb850e5c5977202f80ae3d48d850cbc51e19887cd0b5d7ce277980635c844e2fea5c2296864e0cb86be5eb86962ce8fba5c1a2be14b845e215420b3478a6a1b089ce31b820a18b832e05c82d60868b3a1c08fca3ce895259587e61fa965224889ee21889ba869420b31b966a45ca1ca8a38fa22819c55077cd7207740ab27d800229aa82e0cc9d224989c8e49a83e633982c208280aa89785da9d282126db80ee93b81264368fd9082c002a0b833272382c20f9926a4989d2227d8a6a712a27e3f68e42361821208982ea9d282090ccc9c21af4283086893235c8a6a1e88e3e3ca8fba0ba8caa228a8fd077c3320a0416f05b90ee077489331b8891078d1ca0784acb710866e67f4abf0c496612aeca1a1e286352abc3265bc4a9f5e397965b397a6200878a88f8d725d587022fb4a9b0c59941270cfca3ce89c2a2a4a8b0c98a752a1d24e00790c529dd94a00796e9291d46e0079351286d38e0079339285d93e00796dd282d48e0079359262ca0a2624a13193829618b4a0f5e988da54c4a0356e91ca6a749ff0c49969279c32a5af49c30848d85267c32a5ad49970c599a925ec97a4c6498f29f901d262d60a197962925ac96a61449838c2866525fd6ba1e7969525ed42a1a2949d25dd6ce19796d125ad79e54a817661549675e9865e5f2492b61597e21d096ed246c316668491352780ee31e9429243d64a1d0956121cc87255748ef9b49391236c2422ba48d32128cc122cd7a22ba952d114d79e614952a0878451227c7421d397a9081c20659a419306496591c2c70a52948939ca9171223c2f25b648770c796d921cd6ba1d0964521ac316524484765387de598482f00788d65b846b700786b64da48274da974a60a84c260e4823007872a1c796d1206c3265bd480f20393491f8c01e60c951e5b897920f9872a16c8a5a1f897b6084a3e110cc4325b8480f93680ed202c01e1ef82f2102475733b825a86744a71d5862e08684a65b647ff1fe81b6145478707fa2450c3c2f20c3993e652994235c87851feca5685447f724598391f8cd723cc457735c8ce615d89691f6c01e11247cb0cd93711eec01e54987ba692a28e1c7950d1f0c3361eec01e549925254447b700794fe1c396e91eac3364db479f593968256e96b21e4c1fe9f2478707f86bd1dfca620f9462f2738c6e296862d1ddc8d65b445af00785ad1dbd7f220197ed1d9c706528475742b98011d2d4a21d280ed1d4d66a599965e1d2cd72215a2821af47230c5994d1a1c6865ff47170c599511c2c32a59a4707599832a60046c304c8bf91afca5a66d46bb27797f65eb844e2f986768a846b70c996ed1abc01e4da833654a469b00793724db92fe1c380ed1a1c32a59843cb00783ca5d946835dd98562f99839194e66a6dc43cb007981e605981a0f29811193ca5a31b89ce8e1463f2f0a33118dd402007934518ac8f257c46170208109180d82a60c8e1260b45f317c8e1e385985517cd8523869859168c5a23c58e1e38694f9179d532026981d142d7ee5ff97f22fea81a5fd4507142a89214385064cf45c74d5936e385937116fd36e384937116ed7fe60097f65fb97f22fe844ea06450b5d89706142935516bc8d64ce45a74dc8e1a4d545a352994a2384949d103c40e2cb8419165d6ca12e9345163d8025ff8e12601458b27c8d65161d76a608815e5b8457f4d193622f9937115dc63e244456f2729161154cbb623445435d897f25fb82ae5fd453f14fa7765fa871e5ea453f5f398061cd97ad14cc53e14c975e1c1975914fd7ce5d8872e5eb445f117853e1c287265fa453f5d787125df45331c287165ea452b0cd97f1148c3364d7451327b890d13dd76254183364d1417b0998179129d7fe129951513cd30a0579325137e1d24c041531379b6a054815e52544df4e3994605698b5135cfba9f244cf60c981e23f984112fc4ba4d8815e4d144bb05481565db44b7502815e53044af5b896de1fa96e9129c31e0bc9355128d97a1289995125caae64b448b1fa97d1121d8321fa981d11ae8825f38742601445f5d897ce1cf9805113d7fe31b8bf9112d36e0c9980110cd7f20c9935d10bd96a1fa99990fcc1960fc99261c49941102c40a5b6933a0cd94fd102cf760fdd3560c892fd0fcc72a1d09c890f5d36e5bc831e54b43bb54796e20c7935d0d7d6920d4c31265f433b048812e533432f3398d72398431b0078a6629a9d010c3dd260bc99510c2c5c6415844a433429b95999410a0c85693e994e8a39c4d08eca5ea2a8f3e8a28e523f182ea28899b508bc01e0d798fd07ac01e647831651b41df007995264798fe96d82d505bc01e654991e652994e3b698fd) (ReplayFast.packedGroup 6 0x384805a0128192077caa609088b1064c9ce38481ae1b7952e05081be04aa3a2606a8d2026890a1fe8b92245983d051c04a0518089060c2ee0f541470168a56339804a051816e35c864e31b86aa36d8fca3ce88060a5a3a2546416f5e884ee54b414729581ae1b78142051814b35c8c6e36d8fca3ce880610a80bf04a80bd051c1ae050952e12c812a8e882d6606405b01283e601681461b386e21b9800206f8026048832a43c82c258e414701681460ca9695051c05a0c5805a00883e6012814638480b5051c002051832a554414706b86de05086c633980b631b81461c7821a1c0963a56983061f590de1cd8c62574961a7e084ca8a740b70ca9691016c3e601281ae0168da61b386e21b98a7203f8cda12c97d6090a35631e951e60c980a1a2821e29f8ce6026867a09682565ed96e21daa2de09c8a4a24598220f7976a060970e0dc80e60d69e29016d8320f9951e1808a1260b404b064804a016a6c25ff9cfe74687225ff83a605e814e248891673a9d0e1fa864a3eaa261016c192012a6c206b86b6007817a05383a6611982a2488916605983a14580921f7404b06489f6016804a89580b69b09d2102ddd2e6019d0604983a6248891673c8c2a74540ab74183a605e87de2488916053809273c8516745404b06489f6895a6c201681928e8823202d814a0778192016a3a208c80b605289f606b820a01280aa0c581ea29d861a05b404b0498ec21c5817a01287de01b9f5d08cc84a034858e38481e27479cee3b08126273890a958863274440d300097f26008bfa295a5f61db40b78e8805a06486d203480b6077ce121c583a605e87de245814e024863902dc1ae01686d204080d20598192050a3a208c81de0c580b5077c2ee34d804a1c09f5e0778ec108cdd020f98d720cc8a99082dc8a74083e635f888a0cc83f1052d7f25f398021638bfa2958d7e113a2460cc8fba5b6a2be90140b7040995202d80bd034c1ae05081025fc9802163812a11380bf2ed9f827df80af9fd8149016e6c2016407300796de5b389d615d405b06489f61a180728958936007981e242984e295848617c985a31b88062648f368a28b3e3c28fc65c888aea1997525fa86d21578aa6016a18501cc19227da256064820a03480722a28442117407306480d21bc8e1a00789f606ba3ae34d82661f78a361c0807261290d243580be5ef8f82176a25e08a80ad01cce1a00781ae69280725f940d3064820a1a183ca034801e08c9849034c20a18c8a560b38902034845f0c98969034c9ce386801e69285761ca88220348a9d0f2c3a634d878a8a387020f289163398e1a007803a35c9a4a25c845d00ed77a00e983d1a1d1fa0644443295801e31ba78e9e596d50b3c01e262a8ba5b9420b00789f660b83e61648c6e1aaa796084a2665b841930b381921a141e30658e1274041930b3820a078965659a951658c8d7e29982c20648e125998a7290096529b0a5d61b0965a24c87ea0f8c7a23bfa261064c2ce078951608296320b096560498a6606b8002058a6c21b0819229c86ea8d5810205096521fa9f5e87f8442a1e8c69064c9329b0966a35f96661d486be1c0873e3ee830657287a206441e30b389de0788a720f8832a9b08a921b686c2245809a1ff97f51b6e4025fb466b0b087a10f8c2ce0ca97f108de1f26ab8cbe08da73e7e09f462139f710b5c09a1fa9e1e3339f5d078c2ce08286f21bd81e20ca858d078c1ae1c1a6c21b081e20b542cf0b381ae1ab42cf007820a0cd951e54c95129d78fda3f78f023bd82ce29ca6c28d58a92549a64e54688fa2458a561fa952287081c693942cf007953206b82ce54b420b0f886869b083e206b86c219a876616486da545816259a8e1208295151b6c32a601858e0d8c3621aa466b9b086c206b8a721b686d68d58102050824219a965657c8c6259488f231e87ea7b3a5467b0466b090832a5fc978a04a868a23c9eb90f8c1ae007833654a801e0f88e1a54c43e39b0801e102951e54c95268a38ce61ee950e54b866a29c86d68d5950a2379519069c1a60f84a5b007982e60a951e60c870e0f947b75b687b65bd4a0704c984524fc80224f49c3387858d26ed8520079d25262d83e0079d1125ad95200796f1218c5f260047db2888dbd162ccfa16247cf73b9d623869d591f0c6ca06f477f63c86aa63d47272a9960a9f3898a088a0491c7ce1205c46ab38481450f7cce60f746979b086c11a3c58e54582d65ff42cf9b082cd198c96a611463b7479cee74485167404593296877d0d8c296193428b200828a95741ff07f836114bcd7e1aa451f182837635844ff7329ca272c8516730444b4e9999a65a997e66389ce04a87f9104c01e1a4870e5ef97722ac974637084fe894438f339801e8a3a44e9aa99ca5f1977a60f984a19a871e3328fde3fa8f6e3b9915e1f397a213f84110adc33654342332358a75034c5928a3801e1c0872a1c9863a42796ca0e382325b08a761a3864d01cc01e614985a9d78fea3b98fda)) (q (ReplayFast.packedGroup 6 0x8e884ea74d9d6a8be83163ca997a8ed895e1ce41c306b86c61b79cb20509ade35182ba0c5997905ac04a06d808a0648592369805a0db81c204983d61b2832a591960605a82c208882ea391a3a28a2a2fa59e43d707081263698aa6090808a06b81420ca960605a82227b3436f01281b60228192164805a1b186de07b81c28e8a96e2ed81ae050812624c832a591967a0b0890a1fa83e25a789167d5a87a7d841c30ca968d06dc192164805a01281c227d808a615982a2a5893223e836e5e78c8206da3a260587ea272a5620f541b760a81c606da3a260585160f5c4ea60e436f35c89f62a5982a06b86c61b797e2050974a35182ba5bb82c6245983a20987a23bf41cb65994b208041c30648592369805a012808a615982a54a8d720db979e0908aa6320821e936a28a3f18dbe2ed974a159a02a07281ce0709ece78e806e7e1436f012808a274805a60a81ae1b781425d28d468e89816026890a1fa87fa1fd8b910b5c1ae5d28d46050982a022a3a20b59815064c05a0128146008808a064a3b227d9dae4ba9d824bb81260db9c220888316668a6d61729cd671f82c2968a3f10dbe3b2760812606b86c61b79cd605084b224682bb8eb8a3634d817a1ce87d21368ac5064c04a0168146022899e1b386e629c84b28d58026088832a591968e59e82c20eaa5f9051c1468ec9851051d82a02f81ae61486e629c8cda03f81425d2808a54a82428d58d46087981602687ea78288527b040bf1b89851016c04a06b805a27d808a2a5814606480be0008e120ae836e04989160c18c2a0c599910dbc9f60b3c3d62a542bb27d8a9606b89160c59982098cd3605e82661dc826102fc192012805a022814631b89f62a588fa1b780be38481be04882ba2ed82020b383078e8831665b42cf1b781be06b81420c142bb064804a1b780be06f814638481ae01681420c1a5d902fc1ae016804a1b781421b18192022814631ba3b20ae812602f842a20783ed0aecc6e27d820a6b99cba048907208483168999981082cc6e8eb8a521c786aa1c0821234d87d69d6854e20a4193012805a022814627d8a968eb8a52064820a0ae8e128e8891660798422018c2a3caa3b606d86490aec04a016a3b20648aa6022814631b82ba012805a0228146064a3b22a982728eb8a520828c6e06b814202f975109ccc6e8eb8a5227d864e1aaa2460848fba9d6a2660a8a2be25d88561d3870222797821f586ca0db85dd082e3b260c86025e4864e1aa865e084a75a5ed4193051804a016808a8eb8a528ec86c609c81923848209064c04a016a3ae294808a05186c609c81ae1b7814231ba3b202f81921e1842909ccc6e8ec983218097d61aaa2460848fba9d6a2be89f97b5051c1460b3804a016808a09c89f62a5a3b206b83ca0f5cd3605e82661dca56e24580290f2c12623e89ce8e889160c5839728f842e958998d0b3c04a01681460b383961b784b206b81428ec83062654397012805a05182ce02282728e886de12c81ae05086c6022893227d8a968eb8a528ec89160c5830664d842e6638d7e0d6c2c20f843071b786c627d8a9634d817a36187d2136860e18184563088d290b3c6de12c81ae05086c60228272049a3ae28da3b20c582ce66a8d361ce87d21409f2d0b3c4b28eb8a368ec8ce68e886727d7842e38390de1ce427327d8a96273a3ae28da3b276282ce701a3a68e889163ca9d3a75ba3b625782710b3c9f62a5a3ae28da3b21b19cb60b0a3a22459d3a75b83de1ce9b9665f854e79894ea71942731ce831665f4147012805a27d8a9623e808a273a3ae294a3b260b81462a997a231e82728e88916606a8d260fa88621ea562354a81a3cd812a2ce8bda3c281be15987b230c427309c82bb159a14e98081ce0729e8201b9f8109cc1ae05084b204a9f81051e3b260b89f62a588fa02289ce06b86de05084b204a81468e88916a34867260f81d37cd8d2e95841478eca3a2a34833d016c04a06b805a0518da61b386e21b98a728958cda090814212c808a8d589c623e802604a8a5631e814a074a3a643c8f3628782c23c285e222a41d354687ea9588ba2548414b009868a0879eb9051c05a01281ae051802204c812605281d23848c6e0ca82725838aa609083b243c9ece0b0839605042730ca8c6e384804a1b186de06f8bb696b8d7636f8fca3ce88068e89681074c05a051812601281d20ca82330908132582872643c82ba0afa2de55841d305189e601286de06b814605086c604c8932016812600882325928d7e0b0a3a259f890a1fa83e25a889162e4809e074857256142330ca8145052c05a051813201281ae00086c61b7814205289e631b80be280414b06b814601280021b781420168132008814a339804a00086de1b184b20ca964a43795e20c5a9c25584147012808a012805a051820a2a98a0d082ca561b186de61697ea5d48c6e35d8bb636f8fca3ce88068e8981d07ac24254c855a81d419301281ae1b7985a050975231b80bd051c04a0228146) (ReplayFast.packedGroup 6 0x5bc072034801e740801e456966608684a69aaa61e09e898a73ba65e6dd40d301c800201280d21b186de05b94fa52293f2534a7ca3f28f3a9b0a3a2022880652f416f01287c601c804a00080d21b1816e29981b635c862e31b99b6084821a05c8fca3ce88ea07089f69d6a2668e888ed070e3a24c741b701c800203486de12c833a252814201281b68e8859e0cf41b70128072339800203486de12c86c652190de5069332a70909505bd4ce1f1947608291ca4c840d301c801e012831a52994921f1801e5288d72403900a24c894a18b99b631b874a0868fba3f287024c6a2be3ce9dbe34e88ea2868bda52382be2db80bf1e8949501cc04a02f807203440ff532932e50f94f24f180ee2958d7297840d34daa2fe5e7982a61480d217c858e98799ca60598462a9915a24b857a1fa8c8254a82420878169035c7ea2728c8297d8951034d15a9b0866101cc07202f804a034a3b29b082428bf80fe9b0808a31e8cda23ea2562718a728d58da61b984b28ec935e05092fe4d6814a087868a216a5d611b8f864d840d301280d216f99ca01c804a03485be98780be0228aa6035985a1219c1e456892e15e824254c855a05ae0629488cce07e40d701c808a01280d216f80be384915a07740d39b0816a01c80be012808a2a980d2035985a707915a07a40d7987808a339829245680d505ac07202f804a9b0808a2a980d2987a6aa05a985a1339c1e24ba18905ac04a02f80729b0808a2a980d2339915a9aaa61e9b0808a07680d616481b5035c16e60b40d34dc934a4db827205d92fd01cc04a03480d68bf804a02f80d203582269b081c2164888e01c82f25bd407398782f201c40d74ce935616b83224dba3b24bf40d302f804a035a61e9b0a2fe1bc816a8a381c299080d206597a66138966237981d034e61e9b0a2fe05a81c206481ca11380d1072e6c245681c9064c3e65e497f216c97b505ad7a2600981a616982e218984a19fa7b5035d35e4dc93564d280d61bc936e298a7a215d8702277a23e4bf40d74d2937233985a64d7a3b24bf84ee1f140bf01280d605a86c61b780be4da982a5f8974a98799ca2988bb660598461fa81925bb892a0b1828a456892e188952a2a58a2e09589a60ae983a101817e05397767cf82f50aec87a23f8da90a2d9ca611893229881ee5d297e29f2a53a3ee977618887a228b817e60e41939aa983a23f88023ec827a1a0416b035804a5ff936a05a96ee0c8915a54a416b035982a012936a987a6aa605a6c260e984609e915a1a0918254a40d701280d605a87be1b886c61b781920a2a61e67285922fe8c6e0ae860238481be2ed97ea6078d7697788050aec7be2fe829260c97ea5d4879260742931ef8bfa31b89ce1648d728918fba3f2a2be3cea756254870212b87d6a3d854a33d428b4d7933a4dc93424d48e121d6a7c9064d36e5bc985a60b97e614d99ca612a61e6068ce6095892e188857a2a58a2e15b89a6445983d05ae6c206480d6012816a456933a4dc9356a2e80ed05ac19207080d61ed82f205a4193035804a06489f689582274db896a21882f1064c0d605aa2fe25a8862202980105ac0d601283f64ce40d79b0804a035859205a87be1b18bfa06483a605e87de36181e608486aa4dc419331b8da60128192987a6aa06d8602384981e610a81a354892e15ea3fd06dcc6e06d82265fa981e8bca426a21422731b8d728918fba8afa75607fc7029f941b731b89ce24c9832547980a6088a7e33986aa193828a89141934dc92fe384836105ac0d6012816a0e98d3605e87de1c081e64dc80ee692935505ac0d60708da6012816a064a61e06d86f61a381ca5fa984e07f981d072e6aa9878ce61ee870e6049836151827a5dc41b701280d636981929aa816a07086d2913a28e06d41c336989c106dc1b660195325d4984e5f2869215441b706d95161ae976106dc4121ee41931a6935505aca5a5fc40d701280d605a86e21b1985a4db982e5f9a61e339a6aa35f981a60f827a4619779035e3b20e9817a03587dd05ac04a05a819206da2fe29c937203b935629192fe273a75e3f68fde8728ef68d58ba24d693621faa5fa0a4a4e506dc86205a8192012985a4db98025f9a61e9aa871235f981a26282ae09e9779064c04a1b59802616936e218838d05ac04a60b805b29c86224d7404b9b08049014d5020c796c5012e3a2064805a01281ca1b281ee06d81c205a89f6022893216480520c5807e12884ea0f89989014c04a014816a27d81ae0b341cb06d805200081c2049804a05a89f62a588fa0228192369805a1be81be9b58bb68e8831607298ed014c1b60708126012816a02281ae1b781428e8867201481be4ad8429014c04a05aa3a206b81b61b78142064805a1b181ee070812627d808a164805201f84ea24c831666284a20f841871e89d41014c6de1b1a3ae28d89f605e826624987de36182ba0538092014822648c818613f41c3012816a8eb8a3627d81b602281920169d860709c023208222))) (q (q (ReplayFast.packedGroup 6 0x8eca356000948206f932e07494b5010c0b201294f653c8d7224c8a7e01c94ca29980ca044a3a252d89ca010932e8eb89f628d84ea536887a20082e23778be6505873a15393a279882be518825e79b404353294b61fa94f235c894a299801e0a1821a32aa28a3f181662a993c603f824236f81be8188bb2159a1fe86687f280aa00681b804209d41671b186de52081be052c2c205c411302c804a25294ca032807200086de4fa81423518bb67dfa3a252da87a4ad40cb02c8072007804a52780ca6729d19032c07200780b2012949e456966201c80b20079cfe012949e0868312653a6aa9879d0e73aa37a09e865102cc16e29c862201c816e059a3b21b8a6c2090808a02c86e606f80261b3804a05080ca04b83c605282c24c540cb05b81661b9807205080b206f80269b0808a0888c7a8e98f3e3ab80ca8ec86e2090a25626b86ce01293224ed83121a293968b0a9c22ba85720d5811210d416705ba2fe05941db252801e0868629072c8fe1fa894a8dea05e2f6a19aa1e8c2d070c01e5948312285416705b80b201c801e01294a61f18ce629ca3ae00794929008a0a1fa894a2758a66369931a0868caa3cd8efa070897a244942a66f885a2cf81662e89495059c7ea23f887a8dea4e695888ba0598ae5070c6d61ba81da291416f070915a072807205b81c26728022022a61e02c81de31b81ea07f88061faa28a3f1820a24b857a0898aa60ec824205a42271b186de96b81be35d8a41082c16e01c81c2672808a077a61e07280b207a802207f88068a28fc61fa8c6e086820a06f86de1588aa6090a0629488cce24b81f9082cbb61f680d107fd9ca0228932987968224b91720c48a963ca996e26ba6aa8c99d4a72a8d7619a41eb672808a24c9d3e5a591720c486223ca998228da6aa8b79d7271a8a7a24f41df072807205b81c2672808a98780b27629d625af81de2a988da70a41df1b186de73781db06f81d30b080d1072c1c245680b2384816e01c81c2672808a98781ca0748aa609081da582a7ce08c967e088811e24b857a1fa81fa333a061076c07202c816e07081ca672808a086a61e38481d2077a5fa3caa2be8ed824233989ce24b862215e8a9628b8a3626989ae07681ea07f820a05f88e62f6831264d9dce632420b0c4998d07fe5fa3cd8efa1fa856e0a3a4e507ad9ca2a9a6aa0bf814e2ba864a70541db05b807207099ca022821a97e8f363c287ea0908aa6273802202c86ca07681be04b80d228782be22d871a1dfa02a1a2846621641df67282422a9808a2ba9bf9074ce1233999ca0228932008a61e1b186de06f812e074964a59f82c235f892e18887ea2a58a2e28d89a6077890e07896a205f88e65788bda3b28c85078c8fe1e88efe87041df24b8a9626ba6aa09e83025a8886657841d304b821a07487ea034a5fa28782be0b08f3664d8f0a9aa88aa23f9cc5074c21a24c9ca60b08d7e0c4a6c665a8e3e9aa87a275141cb38496920729cb60768351072c62228da61e74e8ce629f99ca02289ce24c831265fa6aa09ea2de75b9b9671988029309dc1070c04a1f1807201281c253e8a6a53480b205b8c6e8e894be20187ea3cd8f0a07289f60e984ea23e94e221e8c2a354a81a229812e2ce8bda2ea903a06f41cb53e94d252f88063cf8e52252933608681ca2a988da51141cb1b186de52281ca06f41c301287c601c804a02c8e125338a6629f816e24c894a8e894ba0658aa64f1a8868a281c227d84ea09894de4e9887aa0682be3768f61070d44225288da4cc4197252a3a216794ba27394ce1b186de52181be05082c204b80d24cc89f60e984ea19c88fa07494dd05bc0b201c801e01281e2168892e456a1f21b0816e74b966a45c83123ca99568eda6aa98786227459cf22a58a3619289ae95d416f01c801e02c804a168915a24ba1f21b0831a0788e12599821a98787ce3b0a5fa3ca8196040816e72586d26fb81b70908aa62ba416f24c801e0b08d7e0c487a205b9951065c21a97e8f363c2801e04b80d228782be22a995223f816f9aa9d1102cc07200080b2012a2fe1ba8da612c86d629c86e20079492291814205982c29008a0a08d80ee034a3ae4c640d31fa817102cc07200080d202c816e1b186de98799ca022819606d915a1e78a022ed889106dd9ca022a61e72e91ca456897d065d9ca022a61e12c9d627629cde1fa82c205c915a5af417308683aa32a416f02c80d201c8002007819674ba6c2748816e456966905bc01e22491ca2ed904672640b3034807205b99ca02280b231b81fe05c40b301c80d205b80021b786c645684b2672808a9878ce624b862228b8a3606d812e07081de59f964a1fa90de02c95e223f817e5a841df08689fe97e83123cf993639481cb0b0a6c5070c12e2a589ae672a61e9aa830202990de7319ca638388fe02c41b70d79cb609e90de6e5416f034807205b8bc635c831a007894a18b99b60868fca3ce81b60cca61e0c341b70079656201a26905bc072007816e9b09d1d) (ReplayFast.packedGroup 6 0x5fb890a0ae87ea06197f61eb89162bba17507be7323858d7207a97f607b978a90c97ee95a8f1a872a6c20f08bf907bc6d290c81be5fb84c23eaa56907ad6da8e8a7323f081125fb97f65eb86f2626878a5d8403b00a85c600c804a010980254b803a2ab41871fb826e061860e0fa403b0e9817a8eb8922245814e29b8112606983e61286f2145878a02483f900ac032012804200a92fe4dc803a9cc936100ed36e35c8e722488a0a00e8a1a1f1880224c89ca954934e8e587ee2ce81df3158d5100eca0a0bb8d3604487021bc82ae2ae402b00c804a010802a54598069cc980229897f639c89225fb803a5b6a56a3c68f2289c8fe2891a2ae31587ee5eb403b6008d7234d81121c086f21e2854100ac0429cc804a00e8a6200c802a54c9842240887a206808f01083a605ea3ae248814e29b981e0448e3661397a63c684862728c8291a402b012803a00c804200aa43202381de0c996de5b380d69b096e9035ca6203541df010806a1b4832653f96d612b87123f086721eba179023cd720c9808d05dc90a240980d023d6e629396c500ac03a00c804227c8e72248a6c202386f28a3817605e82661e2802a2e382a505dd50a54985b2543408f9b08042012803200e8e7205d892223e8d722988d1e1b48112023951214f904240f95225469526543a27e21e880227287ea33ca2a63f78fea2318c7e3198ef63b98be22f788360cb8b4105dc9221bf81420448176540403b00c804a010985a54ba7322ab83a634d89221c08fc204497c61bc8cf21e28039064ca622bc88a5032cefe130403300c85c6012804227c80ca1bc806a0cd8bfa60189322748a7e90c97ee02687ea06197ae33c825a22fa7325fd41873408d663578b3a315936501accb201a40cb00c804a010833621d98022988186032978a600a4da3cf8e2a8a3a3a25eb97ee0268ee9061c6d205081be04aa4325fb890a276809a06197f6245a1f22e487ea2fe41871fea29a2fe87e63e2417704a851a05d8c267cb417704a82d100cc0321f29805023c7828b3808e1bd40cb9b08bf900cc03201280424d5a6c28e8a7322fe97ee5fd89d202687fd00cc0ca0cda6c24d280324db417390c8041032c286102804a01080ca1bd8336291a6c203b89d224c82868e8a732282808e4d8934e200898d023c9f23408bbe09f820e4fb8aaa0398d5e3598b468dc8c9232785fe1828bce2dd864219187962e1808e2c69de277d9e027729dfa76c83da2e0416f35c8d7e5f940cb1b487820cd883a4db877a4d3404b010a26e01280b39b083e5012c04a032982d012c04a60b816e02c894a01089f25fc983260286f25e4951e35c8192272a1fa691a3968a38212170837a1f8416f012982e25280b201089f260c86f2547819269189fa8e587ee340826e1498b5e25040b3012982e60c81765e4404b02c80424d797f2012951e044816b0c996e1044c17a36187de01d860e062a055032d7f2385983102cc04201297f24d7951e0c996e201cc3a636187de18395a9012c5225fc404301c80b2032804298799ca022802224c804a0448a721b886ce1b98cda995800206f88fa009812e088816a1faa5fa3cd8f3e3c28e5287081de9b1416b7579d427288a7e21e82c235fa5fe289416704b81f5044c04a032807201099ca022a61e02c915a24b857a0598aa609081125ad967a58187ea0888c8205a411301c80ca010915a67281660908aa6044892e2a589ae15e804a0228932008a61e02c821a05b87ea072a5fa3ca8f363cf8f0a394817205f81be1b281de07b818629f9dde3209c25077c2c201fa6aa730418700882ea3d6811e22181fa333a05d05fc12e2eda4b29b14173766a6aa999416f672808a24c9d5a7579bf635ca4da0c48f2a659a6aa8c99d4219a9ca1059c112032804224b8a96269862228b915a0128072672808a24c802298780b21b186de06f812e05996ba5ad964659e8d720b087ea078969e9aa817e239840655788725778bda0538c863b5a36a3998fda26682f5059c12e08681661fa80d297e8a1e0b08f367358f0a2ed88b5059c21a24c9d5a7579ca235c82c20c4a6c66598e3e9aa8185044c0ca010862228b915a0128072672808a24c802298780b200086c61b781125ae96b6591967a56c8d720b087ea04b81e25a7a6aa05f887294e95dd044c62228d915a672808a086811297e8f2a8af81662be9a9aa62a6aa8b79b0a0b0a27e0a09a75059c21a97ea28a3f180d228882c291e9cd5044dd5a6b29ca29f2812e0b0a1b5012c0428bf80b276180ca01c8042672808a7608d72012915a24b86225a38a9628d89ae0449c0293683123ca997a8afa6aa98fa2de8c99d6a6e49c6272c8cf27704113672808a9879d362728a7e24c86c61b79cb206f831265ea6aa98fa2de75a9b92718880233c825a03fe6162e2404b02c9d86032804201c80021b186de72c9ade0b0915a24b86225a38a9628d831226b997a98fa2de6e49036718404301287c602c804a53280ca01c804229c86e21b386e6)) (q (ReplayFast.packedGroup 6 0x2aa833a7b0414b2748a7e24c94ce52a9432515a4da33c825a3ca8f4213a8802530404b010802a27ca25639c88fa9b0808a05c80b601386c61b7804a05281e635c8da228da2de13a8112a70931e4c993126269309079d4ba4cc9a3a183a291052c04200a804e05c80b61b186de01281124c8404b3688a368b7a6c2022893227ca25608689d2052804a29f8da228da2de9b0808a24c8a5239c89f213a89be1c080a607987ea97e8f2a3cd8f3e8af8f0a394817e06fa4fa4f341e74f6947207f94ad012d47652a945633c825a29f84eaa7094c20129409052d4ce167948605284b102dc04e07a817200a80423688a368b7a6c202289322948e7223e89f289584ea09880b635c81f6049832a07986ca08389ca1fa82260888c8297ea5623ca961e17e963d089d5fe0d695ed083ca7e59c95f658d8bf658541e7010802a07a81e5082c4c23ea88cd07dc04227c802a8958e7223ea6c20228da22948a368b7804e05c81ea13a826202d8a7e24c81f657e968659b961a0888c8220089ca33c895a3ca8ec63d0a3f2094a32658e41f70ca804d02dc0b6049832a5a8967e195960907ac1ea010802a1b781429b081722bb86c60138a7e3688a3602289322948e7227c84ea04489be1c087d202981f6049832a08187ea7d780ba06f420759c842a58d81ff21e842241341f735c832a5a1966e58e95a6257a94a32141eb05c804e05bc02a1b784b20488042050a6c22bb8da228d808a27ca25639c811226f87d202985027c7832a972409f0b08f59013c1720138a7e00a80423688a368b7a6c2022893227ca25613a8262027934a4db93624d3935a4bfa4da2008cf209689ca915409f00a804e010a6c227c84ea09881720278a7e3688a368b7808a24ca25607a86ca05b81f607f950a548950e5468c82200989a33c89ca23a80a62dc8f2907fc9d207b821e9368f363cf8efa38a81fe1fa809a939a4e25ee41ff5f4a1965ec41ef2748a7e24c978e5e097961fa81ed07dca7e24c952ea34981a5f1983e27481ef096809a33c88bd07ac02a0138042079c9f23688a368958e721be875e26f418b053815a447409f0138a7e00a80423688a368b789f25ed8cf205c980a13a802a010a6c202289ca5e48da228da2de5ed89f2895982e24c98220988802547a4da096a455013c04200aa6c205c8aee01386de05089f289586c605b8da228d808a39c84ea044a9c226f87021f480a602a87ea02780ba4bf936215f918102ec12a1409f1d02ad81a4d697d25ce980e2ed812a140842213084723a38f11027c1be0ab9741013c17201089f200a86c63688a368b7980a5ed97d633c8112013825a547404f9b0808a2728a7e24c84eaa7098225da804b200a54a770402b010a26e00a801e010804a741804e027995602a831602e40ab0078206027c01e6fc809e0e9817a8eb814e29b9d2208891fa73ca5fa3caa3b61928916745409f8ce801e1c2404f00a801e012804e02780aa02ed15a52940ab00780b9027c01e081404f00a801e01280428ce806a74880aa1c2404b013802a01280428ce809d03de19aa1e8c41039c312595409f025809e02fe6c207a409f90c831a00789320278d720398a1a50a8a0a0af822297e8f2a9cc80bd039e732049894a00780ce320831639c9946285829a23e8ca1033c01e0c598d9027c0f625a404f01286f2010a33a01383a605ea3ae1e289222458a6e2e5404f01280ce010a33a00a801e05c804e027a6c21cc409f29f801e24c81da9cc807227287ea97e8f368728f0a027931a513949633c825a8dd409f007832a898965901cc01e282832a594404f00794920ca9655012c02a010804a01380720918a7e0c6801e8cea43207a8932025809e0af80f635c831608ba7322828cf20979496272a3d9027e33a90c824607a80960078a160a6938e03689ca242a73268e8e5e6514097007807b2a6949101cc0420e9817a1f780720798111013c04a00a831a007804227ca33a01a81720139652419906a597931a59587ea2728126242807a2d9818a3158cae359a562596891621f407b59496564c6890a59789ca1fa80e655e809e8a6965a2459e1a9489e79013c06a8ce8a7ea61806a00789f208681ee2aa807a1839a1a0398096013407b086801e27c818a355809601e41ef27489320078cde07b8c5636c8f2a0caa732282944e525825a8d741ef086801e0628096356807b2ce832a39c949228288fa3cb404f78b9e322b287ea70f866e67e404b01089f23408d663578c9217f860a183804a456826e21ba6e28f88b1e19183fe01e83be0e8894e13484c61bda2ce2f3804e124404b010802a012a33a00790a907ac0ee0c58a75012c04234089f235785fe01241870ca9491012cd0209f86421e589f24fb90122b6403b28588ea29d402b010a33a010a26e00a40333ca88e900ac02a1718032012803a6019532616881a023ca620e988fa245984221e808d00ec02a1718032012804227c803a3858d7254581ea0bb81ee1bc97ce11a806a2fea432) (ReplayFast.packedGroup 6 0x11804200aa33a52a939653380d650ca6c29cc808a5308932272822232088020c4a2fa4c88f2a3f0945633ca781035c0ba013802a010a33a5338d7200c8a6a01193960af817252a8a7e1b1806a51d808a0c4874224c89ca4c88fc29cc94565308cf209788023d58f4a79b8e6a3f783cea4d404f00c831600c80d6013802a010a6c2022832a9cc890a04981ae02e8046052998e5558fc205b9a3a64280026398c5623a81663ca81be3b186ca8fc992905bc02a010a6c202287ea00c81721b78aee0509f5e06f81570ed8165052c7ea27281261fea26206e80cb1898efd013c0320c5802a010a6c202289329cc80320358126299817229f80ba011996a657887a03298de088814a0139921052c02a010817201180d69cc995e02e996a39c88fa1b286a210a98ba0568be608240cb21e80ba05c804665a802a9b0808a24c80322998a7e1b186de648842a02780c9035c03202e8046010802a035a6c2022832a05283169cc955265f98e265c8fc23208222641a2fa3ca8ec68eda3f225799261a898bd052c0320c581ae010802a1b7814227c86c600c80d69b0808a0ca89ca24c802239c88fa9cc8a7e02e8046554997e65c9926625a5be3f08d7220082c26418cf21cd814a3d29e6e3b38e4638b8fde14b82ea37d841e08488c20a8a43e024851e7958c2211881d5052c0429b0802239c88fa27c825295b82b2084860e02482ea3568e462ce883d035c03205c80460c5995902ee26e010403302e817229f8046010802a8ce935a4d7933a03592fe9b08fc20228e729cc934e24c89ca23e936233c825e68e88023d08c5600c40d7010802a02e80468ce933a4d781724d68a7e27682569b08da289ba7320228a524db936224c8802044934a20380d63ca91823778f41044c87a24c86c61b793524d082ba95584d502ec11200a80429b0808a39c88fa05c80469cc814a05b8d7206281921fa80ba0558fc268e8c5623a8f2a3cd8ec68ed8f0a95a88ae5ee97965d0874e1b297da0b1a295055c7ea272952254281563208516071a56102ec04200a804605c8e7223ea6c2022811205281921fa8da229480ba68e8c5618382a290f80927958b3a21040bb06b804200a86de050a6c205c8aee0118e7223e808a044814a06487ea05b818a9cc952202e950205587d231885160739f1d064c04200a804605c811239c88fa9b0808a052816e0628d729cc89323688a5229f951a6038fc221e81565ec9fea5f480b61a8820a2f99765062cd729cca6c20228e7223e94fe5b796e612b8fc221e9a3a5b48c5662688ea35481925b28f2a2ce8baa153a3b6a138c3105be73224ca26e29f981a54b96f260f89ca3f0880295a97c62e68f1d052e732547980a5b898223f089ca05588025ed8cf2097874e53a80f22878e35044c31e010802a01181729b0808a274a7320448da2294a26e06b96f25b796e612b809a939a29a1458ef204a815a165a1ca5b1854e798a4da1b781ed044c28606b83b902ec04200a951e01194fe05c951a1b186de01a951205095020228aee1d08c627d240b75f486ca5ce40a787c808a090821e072408f36f88a2258404f0b0809e38f82e9012e1ce1838d5a357885e93d4047010a33a01089f213a8172023804e011804a00a80429b0808a39c88fa02d80a609893365a0a7fa5a9960e04989ca320a561029c1720138046012804200a8da228da6c239c89f21b7811226f8aee05095ba4cda7fa1f480ba02940b701089f205c802a0238046012a6c289596be53e816e098409f35d809d023c04e011804a01089f2895985a54ca316023404f011804a00a80423688a368b7a6c202289f28959832762969671aa6d634da2921cea31672e870208494d235d8ab66b986de0989c0a1448c828d49d3e2b0a2f9011c0428ce802a010a6c2022814a086804a01380b62748da228da2de39c88fa1ef89f234784ea8e8818a000832a388946a52f94e25118fee1fa8802a168c821968e7634981660118859062c02a8e8814a013804a9b0808a1b186de0ca94be52281d24fc414b010802a012804e0a189f24dca6c202284ea8e8984260785e6062851502dc9f2895985a0ca82a9013c0428ce804a60c832a534404b010a33a01089f213a81ea00a804227ca2569b0808a3688a368b7804e05c80b6012814a07981f635c8a7e24c8a5209893264c493162fd930d07ac02a01089f2895a6c20228da228da2de013817202d804a05281e607d800239ca6d6090930e08881e907dd46651094ba4cc822297ea6d63ca85fa52141e7052804a02d802a9b0804227c82ce4c8414b0798d7201089f200aa2569b0808a3688a368b7817202d804a0138002052828609089d20868a7e24c8a5239c84ea07a81f697e8f2a07f8cf20968f422009436791947907fd45a19a944907dd42e5149e4651c41eb1b2875e05081be04b8bb67af9ec63788c0e7b241e7010802a9b0804a0a18242022804e086800202d81723688a368b789f28959466510859e79194861b2a32a05081be)))) (q (q (q (ReplayFast.packedGroup 6 0xa82ee0108002a2ba3a200f804e2fe8a5603580de1b78142014a9aa19c84be06880aa1fa9e9a7f881be04a80ea4db4053010802a000a8ae8e8803e013a6c22fe80d603786de06080fa014952a5f8983a60582ba0b54053010a3a2000a8ae00aa6c20138bfa00f80d6037818203e81761b782ee0148c6e2ed812a080831e54640fb295935a03ac1124d840df295893260097fe5fd97ce7cc876d035c6c61b498024d597fe5fb97f6040812a30a404f00f9a1600a403f013800100dca7236082dea2b8a8e00f89a226a802e00da332220a68d030cc0e82e8455014c0524d040ab02a976502ee35628d8a3228a892227b8002a2b8016344826ea0fa6de3e0a3722fa80ba88380c2035811a123848231040d711d80de31040c38dc8b6a2d2859a2b640bb09b822a030408f8d58a322488002a2b80168e7879a2ff86f6a0c853a3438d06a5f891d00cc9027a7402b00c8a722a4892e00ca25626886d60008d821ba8a72038894626a8a920508da61ba84b20008d8229ca806307802a37440330008032013ccfa368858a39c8a323058dfd00ce6c20108002a2ba3a200c96ea5bc96ee5b996de12b8a562738c6e21e88fe2018c2a354a81a3ca8f362ce8bda8ed8efa3c2864a93988a606c8baa4ce892e30b40338e88002a2ba6c2010a63a06a88e200c8622456a32e24b8a3228d89aa26b89c637f82fe2f6814e0208076013844e142408354a952e549952283e9519013c076020804e611983a4609815013c25a387869233b804e60da8b66048a7a21e88022329dfe9a840835ef97ba46097b101dd84a60f91826064033000a63a06a86f6238a3a2a2ba6c2010806a00c97fe60095165eb8bfa11397f65fb806f0968cee187406b000a8ae005818e0e9817a8eb87de62c807628c806e042819e0e28366157847e204849100cc00223881aa9b0803254a951254b95260e6950d00cc00298e81aa238a6c21ea86ae0cd8e1e1a480ee29180324d3403f3608a722a389aa8cca8722fc8bea314803d016c9e232f81a5013ce1e12a80fa122404b000a8ae005819a8f3a4d217580ea0d28b2e020861686a8d9220583661578955010c00243190ca010804727c8fbd010c042016a3b254786e214a404360a800260b80425b888d65fc86c65f58046987980a45686228cba8ae5478a3226a9822095a22a8e78dfe5ed976a1618bda33b80c6a4d404760b800201096e223597f21b197d69b083e6273935e0ee8f265ed8cee097a9aaa2ba3a260885866b59809010e6c20f9a63a06a88e25fc97d60e697b500cccee2ee402b1828455000c0428ce804a010802a01180ba00c806a013808e9b0808a03583120008e7223e89f2055831651193360888c8208fa5fa059946a3ca81be3b186ca522a6d20be41570c594f9035c04200a804602e8032012806a013808e9b0808a24c802239c88fa27c99aa63d8222320a5fa0598f2a62a86ca64e8d760b087a213a9991023d9820c5a33a534404f010a33a00a86de010806a9b0808a39c88fa012803202e8046013808e0c480d653e93f20559335035c04201180ba00c804a39c88fa00aa6c2022806a1b7804e0c5808f4ea99aa62a832a05983b6559406b010a33a0128032011806a0c5817252f406b0c193a9013c04a00c80466608316534404b00c8042012a33a4dc404b00a80429b0808a00c80ba616804a5e98c8260c817260788ea3caa3b601196f627ca56a013404b00a80429b0808a24c804600c96f602e985a27c86c61b797ea35d82c6012981e121a33a61698325d48a624dc812a078804f13a9841012c04201180325bd8e7227ca61e01293720c7953100cc0428ce803201a800206280d600a80429b0808a05b808e39c88fa01380ba27c84ea35c83120af81ae06f86ca06e932650d947a08f82221d0945a064a5f906ec2be24c8a660ae87a25098f2a0e441af1fa8932299812e05981e2a40418b00c80d600a80429b0808a05b808e0c482be01a800201380ba27ca33a06241933ff8f29062d332510823e088946697e8f2a3cf8ec6394a3f29b187c2521408f00c816e0af802a010a6c2022806a035804e05c80ba8ce8932299942e52e82223208d729cc94ae1e88e3e3ca8fba02382e905bc0428ce804201180ba05c804e00c806a062802a9b0808a24c8e7223e80d62998a7e4e093a60888c8297e81669cc8f2a4de939a1b2887a027938901ac032035802a010806a022819202e817201386c61b7893206b83121fa89ca0afa33a9cc81ba05b812e4c193e206f8fc2200a5524f3416f02e803201380d600a86c61b7804201a808a24c81920af817206b87ea8cea73206e8d720c48e7223e8a6605b81e24c941bb29994de5218afa0ce8d7e07841af0af8e7223e8a6610a812e8cea73252e94ae35c8bb634c4193010a33a010804602e803201380d600a86de01a808a39c8172062819223e93a64de930204b816d064c7ea0868caa3cd8f3e3c28e528ce8a664e9817e4de418b8ce9391035c04e00c817229f80ba) (ReplayFast.packedGroup 6 0x2a0a8ae4c894c23c9a3a2a6a945652a940a33b825e20080fd01dd63a4569475017c00600a803a1b1a6c202280520c5805700e86c6000a63a111a8ae001955264999724568f26a6a81424e5990662f81a296f815a140872e7a387d27a54053000a63a0018a6a1118c6e45c821a0c48f3e8a299263948fc60ca82c235d82ea4e58dbe047892e15e8baa11e80d6310403b00a8da6111800600780021bd805200e9655014c01e456a39201e403b007831206a994100bc002a2b8016011402b00a86e2000a63a65f800600b83125a4402f98e997e4568316533402b00080060078a86740802a32e8c962b580e100ac00600786d67228002a2b80162a1834273f8d8229c84463748d8a2f288962f0863e3029a360f4a2ee82e9b6617d8c52108840e6aa84fa67f4007001a2fe001802e00a80028ce915a00e404f33b825e187403b98e800e88aa61e672808a00e82422a9a8ae24ba32e26a8dfe2f6804e020951d013caea60a9816029983900ed79e5e497825e8950a5e3a47631b8cee187a8ae5e5402f001a2fe001802a00086f206a892e456a1f28ce824266b802e1998452611402f2a999ae0908076014802e33b803a01388d622c9849013d6f229d94fe2988e1e25b403ba2996cd00bc7765f1400700a8002003804e001849a4da40070008006013802e00e80a200a800e88aa63aa2ba39e12698525bb97e25f0840235da906563403b1b2a2765d2402f013803a00ba26e5ff402f8eca26e1ab401329c8bd2374a5029d88ca6307802e00483460d3813a124403b013802a00086f266b81aa00e936a09386364ce934e4d58cfa27ca8ae06884be0c892fe946933e28e85060e1a9227e4403b013800200a86f206aa8ae1e381a210c803a12f840a0c9a6c28e889f65ff8bfa5fb8cfaa48a51a1fa8aaa1419fa100ec002a2b801600a86f21e381aa003909a5bb96e65b289f2313a502240815a1ac8bda8ea88ce31586a63c6a1ca8e88039013c00600a8002003804e98ea22a0288056017936e4d4934a4cea6864d3405f00a8002013a63a003a22a015805e1bea8ae8e781a202a80c2026808612f8ebd021c5821978566003a39ea2ba63a34796f25b996ca2988c7235d887a240872e05680865b78e363c68ea28daa1ca89c85ee17a869e23a8dbe0848356107808a2ea85b6124409b00a804e000a63a015800e88a805ea2ba39e02a80c233b81a234780065b597e65f6975e12f825e31c89021d1808602680b5030d6ce5e897865e58a8212f8a6235d887a7fa893209a40ab003a39e98ea8ae068a22a34797c65b497825ea97ba31c84be21e890202197b29b08aa60228daa7fb405f5e4982e5f596e29a197b5015c02a000800e013a22a98e80061b287625cb81be5b1a8ae1e384be0689fd63c1404f013800200a80561bb86f229c800e2f48dd2017a8ae4d8a40228288022758a7a4d5934a19f93528eca4428fe92fe4d3a93a14c825a33b8582030404f000802a01586f21bb8a720038bd237480aa0178c56900a8ae8eca4428fea93a14c804e5e297ae5f397f65fb95168c28cee1608a7a275880209680c31d59dee20c404f8ec804e0cd9521013e44214ca3b205d82b613d850e03083369b080e2549951a2f6804d030c4e69b0a64d02ad7f28ec83365474057001800207c80564db935623581aa2864077347978a8c288f2234405700a800266b8d1ea2b878e0148056068807612e83265e297ae60097f65d88cee0978c72240874602197ee026c9d620080f295a408724889062a99fe501dd6da5bc89765b296e6387815a7f2405706a8001014d7f260b81aa20b4007111802a000800601486ee1be8da629c80769b08da205140530018002a2b80521e3805689d939e9f5936a60e97766148bda240815a08240570008006a2b8016111802a1bf8a72043805601d83265ff90ba0d04077a2b80163fd83424da4057a2b801642683425bb4007111814200a800200380761bb86fa88aa39e29c8cda10fa0320388c1630380c2374837238c800601584e21054077000807693189aa9f587623228a9501dc0021e399ae01da8ae014844600a86fe4d597f65eb976229ca40205d887a33b815a04397ee38d96da2758802097874603c4077000844600a87be1bf86ee29c810e017e3b2102405343290c6111802a000805260a834231399b21bf4053000a8ae4d7802a5e4800e01497f298ea22a8e796e25ed976a16181a219787463af97d61d89fb1014c00200a84461ef86fe1bb8a720438169013c7ea2728802021404355893a665a99a2026844900ac00200a82ee01086e21b58035010c04e987a6c20108002a2b892e00f915a8cb8a9226a8a3237f8bda2ff8bea2fc808201486c61b7857a022a22a82e807602a8c42017974a10aa0fa5d0405f2ed80d60179e360dd837e0a58309035c1fa0dd845502acbda3028bd62bf841a0e783ae5c6970a83e9711014c0429b0803e000a8ae013915a987a32e26a892e2a48a3237f8bda020802a0c885b9013e6c2)) (q (ReplayFast.packedGroup 6 0x2290f20c4823257f8c2a0c595f6987930d00ee7d62faa4c626c800e8e7844601f400b00c800200a8446001801a04b80261bea7d62f6a63aa2b800a63b998a9b0808a8e882228de9965009c002001802a00380328e784461b3a3b2336a2fe009843e9b080e23038142022824282e822210e9eb1002c006006812e000803298e802a111a8ae1bea4c61d8a7d626a89b200e800a9b0915a0228aa628fa3a20e9814227388fa30383962ed9f79002cbea04b800e8e7a63a111a8ae005904a04f8042022a1f229b99ca18489060028af63078079010e3a2010403b2fa800e8e784460a180860a1812e98e8446252803a0868aa628f824298781427b3401b001801a02683120c58055026c002001802a00380328e7a22aa2b809a8ec8cda8bfa4029b080e223e808a2f680aa0c49685026c002001802a00380328e7a22a111a8ae1bea4c69f58cde2f68312026a6c2456808a8e883a623e80aa0c594c102ac2be02a90f202bc31650c40ab0af812232d940a99494a9026c2be003a39e88aa8ae5a195fa574961a057874609782f639680c6872966e0c5a3a6987890603b4087022807f87c8a6e6728612241800a3078c0e01ec2da115401b000802a00380328e7a22a98e844665e98e264198be197807a1b38cda8bf843e0388c0e050801a400407b000803298e802a638997a001800e8e798bea2b9972111997e31c807a554a6c24568aa60509396068a5be0569ea901ec03200a826a016c28625281b500cc02a11186fe89b8006000802a11186fe1bb801e016803201d915a2af4033001800200a84461bb86fe66b878e29c810e00c812e01682be900800ea2b801e0c4805e43ca2f627d915a050a97605481a224e89ea16a8dca7a19ea611681167a2405f00780ce57c915a50a405b66b8a72043a402a2b801e6369946653993e63f8a7a016a3b2552405b33b865e0a18216096a6c269c813100ce402a2b80160079be22a19cf67109b6673899420d0825e05787460af9cfe0bd8cee2758e5a9aea1ca524a3a624ba1f20f9402b00f800601f82be017805a00ca6c202289321b886c600a812e2998002a2ba3a201e89f64568a9623e80822ed80860c594d9021c2be299831634c8d7652040830c594f101ed6465a796b601e967901fc03e0168032001a6c202289321b886c6000a63a00a812e299a8ae64c807e668a3a2662996601ecd762ed88fe34c405f001831200ca6c2022800298e802aa2b805e27c858a00ba24e2ce8b6244481de448405f0168032001a6c202286c6000a63a00a807e8e880d2659405b00c80069b0808a24c86e21b1802a04b8446000a8ae8e8803a016805e27d915a2a5a9aa05088fa01e8bb631b8202020831652b40830af8a660c58d3235d947101ec002a2ba63a06886e20018d3e7ab8316065405f0af8a8224ca63a04b8446a2b805e188892e28c8a9688aa39e26a8e0237f87022f6807a0208c2a201963e2d395d5020ca6608195cd01ed67e5a8a8d646795e1017c12e0e08c6e017932659c890a059405f30aa649016c08a00e893298e812e299a8ae01089f64568f262a5a9aa23e805a2ed8c6e080995e648990262e8a7a21e84221cb904d016d98e65a814a4e94043555956230a954d00ec31298e8a66a2b821a00e862224b8a322a589aa37f8bda0108bb631b91723cfa28a3948fc61f6a6c5010d98e8de996900ec94a0a18d1e04b80420ca939a30a939100cc00600a812e1118002a2b801e00c803a1bd8d82900824a0169cea7249d1a74389ca1fe82c202480d2211805e456807500ec032001802a04b8446000a8ae00786d61e3803a017915a8e48142068815200d80462ed9ea601d8426162407700788f5017c006007906600b966100ec00200c800606a831200dc006007910a00b994d00cc44600080060078d1e00c86f6360a40201680368ec86c100dc44600180321bd800200e802a01782ee00d405f04b8a66007a3b2900a8ae552965a594a2fe8fe87ea4c695caa14815a032403300e800600a812e1118002a2b801e1b5878e00c805e0bb80462eda2f6456814206881527ab9ea6a5da1f230890e9017c02a00e86d600c800206a80539b08a7500cc0021e38d1e001812e111a8ae007894a00c82ee0118bb631b8052456814206881527a980ae7aa4053007965a0c58c2a89a9319011c01e599831645694a100cc78e111a8ae01181aa651954a30a915a285814228681a2054892200c404725aa392599403b347802a111800600780020a1803a1bd8d82900805a8bf86c20ca946e074948d00ec286347802a001801e00086d69b086c20c48a66007894a086803a45c8f363cfa3a206a8f0a394829a05f403b06a896900ac006000803a98e802a011831201480568ce901600b40575a3915a532405300e802a000800698e8316011c002a2b801665e911a011402b00e80069b0808a24c86c600a8002a2b89ce01480562a0805e01d8d7601e8622456a61e28c968659ba22a8e7880258695d233b825e03f407b) (ReplayFast.packedGroup 6 0x508804e50b402b0af80ae8e98f2a0c58e56502945612d87469db40270048006005a6c202289ce0e988fa8e88002456801a003a22a00280a298ea8ae1c6802600a802e4de93861b2a67a4e2402f0048006005a6c20228002a2b801a98e915a8e883a623e89ce00280a21c6802600aa3a63cd8f0a088802200f81260f290f208e8a1e0b081be22a86ca125402b4e098e62a8a659009c012001a6c20228002006800e88aa63a002989663899061b2a67a64940179b0801600f8002001801a004a63aa2b808a090802624ba61e00a83125a396065a7967a08881c900ae61e24b997a63b998a55780a66594027001801a0908012022801600f8002003a39e00280a298ea8ae00783120c5932d007d8ee08881a22a993a228f8b527e140170008006006801200280a2005a6c2347800e8e7a22a98ea8ae02282422a9802624b857a98780f68cb89aa37f8bda00782be0c4872631b802a08890f281a889a818402b57fa81a57d401f3478aa6090871a0079556a06954d009cd1e2a9824206880260c4872631b836a088831613c9f85009c1a23478aa6090871a00784de54f82227e1401f347821a016806681240170018002006800e004a22a00280a298e801e672a32e02289aa005a4c60c4963a57e96929a19619007c002001801a004800a028a63a09a80160c4a645005cd1e638805a5544013001800200680124568016009802a02f8286017915aa2b801e088802e01d89862f683168e894968de948d00be8ae007994e65189862f6a37a010402b0068012005915a0258005009c01a0048016456800602f801a0048016000915a0a1a8ae001801e2528a5e025805e8e98f2a3cda3b63c280260c5a3a28ec949652386f2192878e054402700799460368a1aa14a3a20a64017000a3928ec86f1004c006004802a0078016009954a0c58135009e33a04140170078abe653401300a8016001801e0028102000801a003a3ce0049662009898228189e229b890667282ca73a949e01899c1004c006007800a0408002006800e88ca33a00486f100ac0060078d1e1a58d1e0058006007800a040801a000a8ae25281da090802600a831259681628e8892e07281c100ac002001801a007800a040801634780262528242076a8ae6369946552810624b802a90081ca285402b3478059009c94a09081da003801e8f389822348a729008bd28bf8dd2951a0421fa8071005c01a000a8ae00580060078a86595802673f8cfa0d086f20c4a4ce6504027001801e59580b200680060079be23478002003800a0c499428f39c42016a67a07c9c89006c03e002801a1b7800298e80068e8802612798a1009c01a09a800a00686de06f84b21b1800298e80062528c6e009802a456842a19c81421faa1867d7860e0b9a06500ac4b231b81be10a88068a28fc68e29889009e63a6258312569915aa65401b0028002a2b800600781021ba86d2006858a88e802e2ce8b622a19276491921a495926220087ea23f89ca0b08d761738ef220d401b001801e00281021ba831a1b48002a2b801a73f89ba7439c9229e887a009803601d892e456a1f2598802a04c4027001801e0069cfe000a8ae743887a29e800a04086d272486ea26e831a009966200aa6c2281402b0078932086809e3caa5fa8e89ce9006c006007800a04086ea1b48002006802a456803a9b0a97500ec002001801a007800a04086ea1b4802a0a1803a011915a0c6a8ae01280520c59495014c932007887a0c5946e523a5563ca8805012c002001801a007800a04086ea1b4802a0a1804631b894a45689f60bba8ae248a3560238a3205481a202ea83215587a626d8d067f48cc62d58b0100ed15a001801e21a402b0c6a8ae007a6c204c893200a8312599965a58c887a955803900ac01e039401b001801e00281021ba8002a2b801a00a915a009896a65180da0148c2a010e3a2285402b001801e1a5801a001801e00281021ba831a1b48002a2b893200a9666596963229e887a027803b3ca88068e8965100ac9320068006007800a04086ea0c686d2000a8ae00a896a651991e45c8a7a21e80330278f2900ac00608689ce007800a04086ea000a8ae00a892e18888e28cb856a9878a3226a8dfe2f6803245c8f3e38a803a19d825a323829e2ce8092310848e07e403b711a37a70f4033007898a8de9ced00ac006007800a04086ea000a8ae012832a1d9a3a2525944e31b806e01c401b001801e0028102650801a595802745683a6012892201a401b001801e00281021ba9d02000801a0f999ca061401b007a8ae73d8a7a24c91723caa3a22389ce224f9c41002c002111802a00c800a27ca27689586f9002c03200a84460008006006812e00986fa9f5800a010803a9b0915a2a983a605080823038bb67de83164f1403b1d8800e8e7a22a00e808a2a982420c496b6577960658987463a140430afa7d604ba63a11180429b0915a0228aa60e9814243c8c0e0158bb6174405702283ca51040430af812ea2b803a))) (q (q (ReplayFast.packedGroup 2 0x4e88a3e00784a22d4a99e7f7402700580120e9a3a2001a6c20228002456803e006800e8e7a22a00280a298ea8ae009802a00b831600d93e251686ca99e947900de3a68728fa23caa3b60c58c7a27380360978cee99e8dae18781be1b2947100dd3faa1d945100bc08a0158c6e0c59436) (ReplayFast.packedGroup 1 0x5a6c24568022022a3a224c80260078a8200a808200b8c820c593ea53694b61b2887a23a8032520402f0c5943d00ac316532401f0688aa6)) (ReplayFast.packedGroup 0 0x6000a8ae002801a003801298e80a28e7803e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3534:=zb 21 5 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3833:=zb 56 0 (by decide)
  have Z3842:=zb 57 0 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3858:=zb 59 0 (by decide)
  have Z3859:=zb 59 1 (by decide)
  have Z3860:=zb 59 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3864:=zb 59 5 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3873:=zb 61 0 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=zb 61 2 (by decide)
  have Z3878:=zb 61 4 (by decide)
  have Z3879:=zb 61 5 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3885:=zb 62 4 (by decide)
  have Z3886:=zb 62 5 (by decide)
  have Z3889:=zb 63 2 (by decide)
  have Z3976:=zp true [7,11] [32] 0 1 (by decide)
  have Z3978:=zp true [7,13] [16] 1 0 (by decide)
  have Z3980:=zp true [7,13] [32] 0 1 (by decide)
  have Z3984:=zp true [7,14] [32] 0 1 (by decide)
  intro h16 h78 h92 h94 h102 h112 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35979 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),(zp false [9,17,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1027,(zp true [7,22,31] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2823 120),(R (zp true [25,37,59] [] 0 0 (by decide)) u102 102),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.1⟩,⟨Z1204,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2053,(zp true [14,26,35] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.2.1.2.1,(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,59] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1343,(zp true [11,25,41] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.2.1.1.1,(zp true [19,31,41] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R (R Z3260 u111 111) u128 128),(R (zp false [53,63] [40] 1 0 (by decide)) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [7,11,14] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1572,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1572,Z1572⟩,⟨bk113.2.1.1.1.1,(zp true [21,41,62] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3672,(zp false [5,20,23] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z35⟩,⟨Z1093,(zp true [7,25,61] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1863,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1863,Z1863⟩,⟨(R (R u120 Z2892 120) u128 128),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [14,61] [32] 0 0 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R (R Z297 u78 78) u102 102)⟩,⟨Z1233,(zp true [11,14,26] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3074,(zp true [35,38,59] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R Z508 u78 78),(zp true [28,62] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1409 u92 92),(zp true [11,28,41] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.2.1,(zp true [21,22,41] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3452,(zp false [3,17,18] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1588,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1588,Z1588⟩,⟨(R Z2650 u56 56),(zp true [22,26,62] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3716,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,38] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u94 Z1135 94),(zp true [7,28,59] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R Z1939 u102 102),(zp true [14,21,25] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2965,(zp true [26,59,62] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z340,(zp true [22,25] [16] 1 0 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),Z340⟩,⟨Z1255,(zp true [11,19,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1427,(zp true [11,35,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [21,26,61] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3517,(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z936,(zp true [7,14,25] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1610,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1610,Z1610⟩,⟨bk49.2.2.1.2.1,(zp true [22,35,59] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3794,(R (zp false [5,57,63] [] 0 0 (by decide)) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z182,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z182⟩,⟨Z1167,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z1167,Z1167⟩,⟨Z2012,(zp true [14,22,41] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2992,(zp true [28,38,59] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z361 16),(zp true [22,61] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1309,(zp true [11,22,26] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [19,21,35] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3184 u30 30),(zp false [5,53] [46] 0 0 (by decide)),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [38,59] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1518,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨bk113.1.2.1.1.1,(zp true [21,35,38] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3579,(zp false [5,9,33] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨Z996,(zp true [7,19,61] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u16 Z1631 16),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u120 Z2762 120),(zp true [22,61,62] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3875,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [7,35] [32] 0 1 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1038,(zp true [7,22,41] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2870 120),(zp true [25,38,59] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,35] [16] 1 0 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),bk65.2.1.2.2.2.2⟩,⟨Z1212,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1212,Z1212⟩,⟨(R u120 Z2081 120),(zp true [14,26,59] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.2.2.1,(zp true [31,38,61] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z459,(zp true [26,62] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1353,(zp true [11,26,31] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk45.1.2.2.1.1,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3265,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z778 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1576,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1576,Z1576⟩,⟨bk49.2.1.1.2.2.2,(zp true [22,25,26] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3679,(zp false [5,20,53] [] 0 0 (by decide)),Z3679,Z3679⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [11,22] [32] 0 1 (by decide)),(zp false [9,30,33] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1099,(zp true [7,26,35] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1876,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1876,Z1876⟩,⟨Z2942,(zp true [26,31,61] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z308,(zp true [14,62] [32] 0 0 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z308⟩,⟨(R u120 Z1237 120),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2176,(zp true [14,31,61] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3078,(zp true [35,41,61] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z512,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z512,Z512⟩,⟨Z1414,(zp true [11,31,35] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨Z2329,(zp true [21,25,26] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3458,(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1592,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1592,Z1592⟩,⟨(R u120 Z2665 120),(zp true [22,28,38] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3722,(R (zp false [5,30,63] [] 0 0 (by decide)) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(zp true [11,61] [32] 0 1 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z141⟩,⟨Z1144,(R (zp true [7,31,37] [] 0 0 (by decide)) u102 102),Z1144,Z1144⟩,⟨Z1953,(zp true [14,21,35] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨Z2976,(zp true [28,31,59] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z346,(zp true [22,28] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1281,(zp true [11,21,25] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk43.1.2.1.2.2.2,(zp true [14,38,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp true [38,41,61] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z576 16),(zp true [35,61] [16] 1 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1432,(R (zp true [11,37,61] [] 0 0 (by decide)) u102 102),Z1432,Z1432⟩,⟨(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨Z3546,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z968,(zp true [7,14,35] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1614,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u102 102),Z1614,Z1614⟩,⟨bk113.2.2.2.1.1,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3833,(zp false [6,18,23] [] 0 0 (by decide)),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z187,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [17,51,57] [] 0 0 (by decide)),Z187⟩,⟨Z1185,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),Z1185,Z1185⟩,⟨Z2021,(zp true [14,25,26] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2996,(zp true [28,41,62] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z371 16),(zp true [25,26] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1316,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1316,Z1316⟩,⟨bk43.2.1.2.1.1,(zp true [19,21,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3205 u128 128),(zp false [6,23] [40] 0 0 (by decide)),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [38,62] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u94 Z1550 94),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨bk113.1.2.1.1.2.1,(zp true [21,35,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3594,(R (zp false [5,9,63] [] 0 0 (by decide)) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z1001,(zp true [7,21,28] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u94 Z1653 94),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u120 Z2775 120),(zp true [25,26,61] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3880,(zp false [6,30,57] [] 0 0 (by decide)),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [9,20,63] [] 0 0 (by decide)) u128 128),bk65.1.1.1.2.2.2⟩,⟨Z1044,(zp true [7,25,26] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1840,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1840,Z1840⟩,⟨(R u120 Z2878 120),(zp true [25,59,61] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z261,(zp true [14,38] [16] 1 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),Z261⟩,⟨(R Z1224 u56 56),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u120 (R u112 Z2092 112) 120),(zp true [14,28,35] [] 0 0 (by decide)),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z3057,(zp true [31,41,62] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨Z478,(zp true [28,35] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1382,(zp true [11,26,41] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk45.2.1.1.2.2.2,(zp true [19,41,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R Z3289 u48 48) u56 56),(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1580,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1580,Z1580⟩,⟨bk113.2.1.2.1.1,(zp true [22,25,59] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3684,(zp false [5,23,39] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1107,(zp true [7,26,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1884,(zp true [14,19,22] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2950,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z2950,Z2950⟩⟩,⟨⟨Z328,(zp true [19,22] [16] 1 0 (by decide)),(R (zp false [24,33,63] [] 0 0 (by decide)) u128 128),Z328⟩,⟨Z1241,(zp true [11,14,61] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2180,(zp true [14,35,41] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨(R Z3102 u92 92),(zp true [35,61,62] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,41] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1418,(zp true [11,31,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk45.2.1.2.1.2.1,(zp true [21,25,59] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3464,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z906,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1602,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1602,Z1602⟩,⟨(R u120 Z2671 120),(zp true [22,28,62] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3737,(zp false [5,39,53] [] 0 0 (by decide)),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(zp false [17,23,51] [] 0 0 (by decide)),Z161⟩,⟨Z1151,(zp true [7,31,61] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1962,(zp true [14,21,59] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2984,(zp true [28,35,59] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨Z350,(R (zp true [22,37] [16] 1 0 (by decide)) u102 102),Z350,Z350⟩,⟨Z1292,(zp true [11,21,35] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨bk107.1.2.2.2.2.1,(zp true [14,59,61] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp true [41,59,61] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1488 u30 30),(zp true [11,38,61] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk113.1.1.1.2.2.1,(zp true [21,31,35] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3564,(zp false [5,6,51] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨Z985,(zp true [7,14,59] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1618,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1618,Z1618⟩,⟨bk113.2.1.2.2.2.1,(zp true [22,38,59] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3859,(zp false [6,23,33] [] 0 0 (by decide)),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z191,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(zp false [18,23,30] [] 0 0 (by decide)),Z191⟩,⟨Z1192,(zp true [7,38,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2041,(R (zp true [14,25,37] [] 0 0 (by decide)) u102 102),Z2041,Z2041⟩,⟨bk43.2.2.2.2.1.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z385,(zp true [25,41] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1323,(zp true [11,22,61] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp true [19,22,35] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3220,(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),Z3220,Z3220⟩⟩,⟨⟨Z676,(zp true [41,62] [16] 1 0 (by decide)),Z676,Z676⟩,⟨(R u94 Z1558 94),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨bk49.1.2.2.2.1,(R (zp true [21,37,61] [] 0 0 (by decide)) u102 102),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3616,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z1005,(zp true [7,21,38] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2804,(R (zp true [25,31,37] [] 0 0 (by decide)) u102 102),Z2804,Z2804⟩,⟨Z3884,(R (zp false [6,33,63] [] 0 0 (by decide)) u128 128),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [7,61] [16] 1 0 (by decide)),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z1082,(R (zp true [7,25,37] [] 0 0 (by decide)) u102 102),Z1082,Z1082⟩,⟨Z1853,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1853,Z1853⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z276,(zp true [14,59] [16] 1 0 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z276⟩,⟨Z1229,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1229,Z1229⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [14,28,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3067,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z3067,Z3067⟩⟩,⟨⟨Z501,(zp true [28,59] [16] 1 0 (by decide)),Z501,Z501⟩,⟨Z1386,(zp true [11,28,31] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk109.2.1.1.1.1,(zp true [21,22,31] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3432,(zp false [3,9,33] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u16 Z791 16),(zp true [7,11,61] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1584,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1584,Z1584⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3710,(zp false [5,24,53] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [9,53,63] [] 0 0 (by decide)) u128 128),bk1.2.1.1.2.1.2⟩,⟨(R Z1119 u30 30),(zp true [7,28,35] [] 0 0 (by decide)),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1889,(zp true [14,19,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2959,(zp true [26,41,59] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z333,(zp true [21,31] [32] 0 1 (by decide)),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u92 92) u128 128),Z333⟩,⟨(R u120 Z1245 120),(zp true [11,19,25] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2205,(R (zp true [14,37,38] [] 0 0 (by decide)) u102 102),Z2205,Z2205⟩,⟨bk45.2.2.2.2.1.1,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,59] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1422,(zp true [11,35,38] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R u112 bk109.2.2.1.1.2 112),(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,⟨Z3489,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z931,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨Z1606,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1606,Z1606⟩,⟨Z2678,(zp true [22,31,59] [] 0 0 (by decide)),Z2678,Z2678⟩,⟨Z3763,(R (zp false [5,51,63] [] 0 0 (by decide)) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z176,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z176⟩,⟨Z1156,(zp true [7,35,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1967,(zp true [14,22,28] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2988,(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),Z2988,Z2988⟩⟩,⟨⟨Z354,(zp true [22,41] [16] 1 0 (by decide)),Z354,Z354⟩,⟨Z1304,(zp true [11,21,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk107.1.2.2.1.2.2,(zp true [19,21,25] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3180 u30 30),(R (zp false [3,63] [40] 1 0 (by decide)) u128 128),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [37,61] [32] 0 1 (by decide)) u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u94 Z1493 94),(zp true [11,41,62] [] 0 0 (by decide)),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk113.1.1.2.1.2.2,(zp true [21,31,59] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3572,(zp false [5,9,20] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z991,(zp true [7,19,31] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1622,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1622,Z1622⟩,⟨Z2751,(zp true [22,41,61] [] 0 0 (by decide)),Z2751,Z2751⟩,⟨Z3866,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [14,22] [32] 0 1 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1197,(zp true [7,59,61] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨(R Z2047 u111 111),(zp true [14,25,61] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z403 u80 80),(zp true [26,28] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1333 u30 30),(zp true [11,25,31] [] 0 0 (by decide)),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp true [19,26,41] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨Z3236,(R (zp false [27,39] [40] 0 0 (by decide)) u92 92),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z727 16),(zp true [59,62] [16] 1 0 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 (R Z1568 u78 78) 94),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨bk113.1.2.1.2.2.1,(zp true [21,38,61] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3653,(zp false [5,18,23] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨Z1019,(zp true [7,21,62] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1779 u102 102),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2818 120),(zp true [25,31,62] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3976,(zp false [9,17,20] [] 0 0 (by decide)),Z3976,Z3976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,28] [32] 0 1 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1031,(zp true [7,22,35] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2839,(R (zp true [25,37,61] [] 0 0 (by decide)) u102 102),Z2839,Z2839⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1206,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z2056,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z2056,Z2056⟩,⟨bk107.2.2.2.1.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u94 Z1350 94),(zp true [11,25,59] [] 0 0 (by decide)),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨bk45.1.2.2.2.2.2,(zp true [19,31,59] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R (R Z3261 u111 111) u128 128),(zp false [3,5,6] [] 0 0 (by decide)),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [7,11,21] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1573,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1573,Z1573⟩,⟨bk113.1.2.2.2.2.2,(zp true [21,59,61] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3674,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z1095,(zp true [7,25,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1869,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1869,Z1869⟩,⟨Z2916,(zp true [26,31,38] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,61] [32] 0 1 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102)⟩,⟨(R u120 Z1234 120),(zp true [11,14,28] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [14,31,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3075,(zp true [35,38,61] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z509,(zp true [31,35] [16] 1 0 (by decide)),Z509,Z509⟩,⟨(R Z1410 u92 92),(zp true [11,28,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.1.2,(zp true [21,22,59] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3454,(zp false [3,17,23] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1589,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1589,Z1589⟩,⟨(R u120 Z2659 120),(zp true [22,28,31] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3718,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,41] [16] 1 0 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u94 Z1138 94),(zp true [7,28,61] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1947,(zp true [14,21,26] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨Z2970,(zp true [26,61,62] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z341,(zp true [22,25] [32] 0 1 (by decide)),(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),Z341⟩,⟨Z1258,(zp true [11,19,61] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk43.1.2.2.1.2.1,(zp true [14,38,41] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z565,(zp true [35,41] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1428,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z1428,Z1428⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),(zp true [21,26,62] [] 0 0 (by decide)),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,⟨Z3519,(zp false [5,6,17] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z941,(zp true [7,14,26] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1611,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1611,Z1611⟩,⟨bk49.2.1.2.2.2.1,(zp true [22,35,61] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,⟨Z3810,(zp false [6,9,57] [] 0 0 (by decide)),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z184,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z184⟩,⟨Z1179,(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),Z1179,Z1179⟩,⟨Z2017,(zp true [14,22,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2993,(zp true [28,38,61] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u16 Z364 16),(zp true [22,61] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1310,(zp true [11,22,28] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2242,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z2242,Z2242⟩,⟨(R u94 Z3193 94),(R (zp false [5,63] [40] 0 0 (by decide)) u128 128),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [38,59] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u94 Z1546 94),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨bk113.1.1.2.2.2.2,(zp true [21,35,41] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3589,(zp false [5,9,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z998,(zp true [7,21,22] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u16 Z1633 16),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u120 Z2764 120),(zp true [25,26,28] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3876,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [7,37] [16] 1 0 (by decide)) u102 102),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨(R Z1040 u92 92),(zp true [7,22,59] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2872 120),(zp true [25,38,61] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨Z1213,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨(R u120 (R u112 Z2083 112) 120),(zp true [14,26,61] [] 0 0 (by decide)),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨bk107.2.2.1.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z471,(zp true [26,62] [32] 0 1 (by decide)),Z471,Z471⟩,⟨(R Z1357 u92 92),(zp true [11,26,35] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3268,(zp false [3,5,33] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z779 16),(zp true [7,11,28] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1577,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1577,Z1577⟩,⟨bk49.2.1.1.1.2.1,(zp true [22,25,28] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3680,(R (zp false [5,20,63] [] 0 0 (by decide)) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [11,25] [16] 1 0 (by decide)),(zp false [9,30,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1101,(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),Z1101,Z1101⟩,⟨Z1879,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1879,Z1879⟩,⟨Z2946,(zp true [26,31,62] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z309,(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z309⟩,⟨Z1238,(zp true [11,14,38] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2177,(zp true [14,31,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3099 u128 128),(zp true [35,41,62] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [31,38] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1415,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1415,Z1415⟩,⟨bk45.2.1.2.2.1,(zp true [21,25,28] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3460,(zp false [3,18,23] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z883,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1599,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1599,Z1599⟩,⟨(R u120 Z2666 120),(zp true [22,28,41] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3724,(zp false [5,33,39] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z158,(zp true [11,62] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),Z158⟩,⟨Z1148,(zp true [7,31,38] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1955,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1955,Z1955⟩,⟨Z2979,(zp true [28,31,61] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z347,(zp true [22,31] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1283,(zp true [11,21,26] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨bk43.1.2.1.2.2.1,(zp true [14,41,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z577 16),(zp true [35,61] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1433,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1433,Z1433⟩,⟨(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(zp true [21,28,41] [] 0 0 (by decide)),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩,⟨Z3551,(zp false [5,6,30] [] 0 0 (by decide)),Z3551,Z3551⟩⟩,⟨⟨Z979,(R (zp true [7,14,37] [] 0 0 (by decide)) u102 102),Z979,Z979⟩,⟨Z1615,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1615,Z1615⟩,⟨bk113.2.2.1.2.2.2,(R (zp true [22,37,61] [] 0 0 (by decide)) u102 102),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3842,(zp false [6,18,54] [] 0 0 (by decide)),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z188,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),Z188⟩,⟨Z1186,(zp true [7,38,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2022,(zp true [14,25,28] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2997,(zp true [28,59,61] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨Z376,(zp true [25,35] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1317,(zp true [11,22,38] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk43.2.1.1.2.2.2,(zp true [19,21,61] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3211,(zp false [6,57] [40] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [41,59] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u94 Z1552 94),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u113 Z2521 113),(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3595,(zp false [5,17,18] [] 0 0 (by decide)),Z3595,Z3595⟩⟩,⟨⟨Z1002,(zp true [7,21,31] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R (R Z1676 u80 80) u92 92) u128 128)⟩,⟨(R Z2785 u102 102),(zp true [25,26,62] [] 0 0 (by decide)),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3881,(R (zp false [6,30,63] [] 0 0 (by decide)) u128 128),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [7,41] [32] 0 1 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1057,(zp true [7,25,28] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1841,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1841,Z1841⟩,⟨(R u120 Z2882 120),(zp true [25,59,62] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z262,(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z262⟩,⟨(R Z1225 u56 56),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u112 Z2093 112),(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3059,(zp true [31,59,61] [] 0 0 (by decide)),Z3059,Z3059⟩⟩,⟨⟨Z488,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z488,Z488⟩,⟨Z1383,(zp true [11,26,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u45 Z2312 45),(zp true [19,41,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,(zp false [3,6,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z785 16),(zp true [7,11,38] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1581,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨bk113.2.1.1.2.2.1,(zp true [22,25,61] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3688,(zp false [5,23,53] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [9,33,63] [] 0 0 (by decide)) u128 128),bk65.1.2.2.1.2.2⟩,⟨Z1108,(zp true [7,26,61] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1885,(zp true [14,19,26] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2952,(R (zp true [26,37,61] [] 0 0 (by decide)) u102 102),Z2952,Z2952⟩⟩,⟨⟨Z329,(zp true [19,31] [32] 0 1 (by decide)),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u92 92) u128 128),Z329⟩,⟨(R u120 Z1242 120),(zp true [11,14,62] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2202,(zp true [14,35,59] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,41] [32] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1419,(zp true [11,31,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.2.1.2.1.1,(zp true [21,25,61] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3465,(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z920,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z920,Z920⟩,⟨Z1603,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1603,Z1603⟩,⟨(R u120 Z2672 120),(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3738,(zp false [5,39,57] [] 0 0 (by decide)),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z172,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(zp false [17,23,53] [] 0 0 (by decide)),Z172⟩,⟨Z1152,(zp true [7,31,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1964,(zp true [14,21,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2985,(zp true [28,35,61] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨Z351,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),Z351,Z351⟩,⟨Z1293,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1293,Z1293⟩,⟨bk107.1.2.2.2.1.2,(zp true [14,59,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3158,(zp true [41,59,62] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [37,59] [16] 1 0 (by decide)) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1489 u30 30),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3566,(zp false [5,6,53] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨Z986,(zp true [7,14,61] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1619,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1619,Z1619⟩,⟨Z2731,(zp true [22,38,61] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨Z3860,(zp false [6,23,53] [] 0 0 (by decide)),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z192,(zp true [14,19] [32] 0 1 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z192⟩,⟨Z1193,(zp true [7,41,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R Z2043 u111 111),(zp true [14,25,38] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk43.2.2.2.2.1.2,(zp true [31,35,41] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z386,(zp true [25,59] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1327,(zp true [11,22,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk107.2.1.2.2.1.1,(zp true [19,25,31] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3232,(zp false [18,23] [40] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z682 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1560 94),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3619,(zp false [5,17,53] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨Z1006,(zp true [7,21,41] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1731,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1731,Z1731⟩,⟨Z2807,(zp true [25,31,41] [] 0 0 (by decide)),Z2807,Z2807⟩,⟨Z3885,(zp false [6,39,57] [] 0 0 (by decide)),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [7,61] [32] 0 1 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1089,(zp true [7,25,38] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1858,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1858,Z1858⟩,⟨(R u120 Z2889 120),(zp true [26,28,41] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z285,(zp true [14,59] [32] 0 1 (by decide)),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z285⟩,⟨Z1230,(zp true [11,14,21] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [14,28,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3070,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z3070,Z3070⟩⟩,⟨⟨Z505,(zp true [28,59] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1403,(zp true [11,28,35] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk109.1.2.2.1.2,(zp true [21,22,35] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3433,(zp false [3,9,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u16 Z794 16),(zp true [7,11,62] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1585,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk113.2.1.1.1.2.1,(zp true [22,26,41] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3712,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),(R (zp false [9,57,63] [] 0 0 (by decide)) u128 128),bk65.2.1.2.1.2.2⟩,⟨(R u94 Z1123 94),(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1890,(zp true [14,19,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2960,(zp true [26,41,61] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z334,(zp true [21,38] [32] 0 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z334⟩,⟨(R u120 Z1246 120),(zp true [11,19,26] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,61] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1423,(zp true [11,35,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.2.2.2.1,(zp true [21,26,38] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3491,(zp false [3,30,33] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z932,(zp true [7,14,19] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1607,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1607,Z1607⟩,⟨Z2681,(zp true [22,31,61] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3765,(zp false [5,53,54] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z178,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [17,24,53] [] 0 0 (by decide)),Z178⟩,⟨Z1160,(zp true [7,35,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1968,(zp true [14,22,31] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨Z2989,(R (zp true [28,37,61] [] 0 0 (by decide)) u102 102),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z355 16),(zp true [22,41] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1305,(zp true [11,21,61] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk107.1.2.1.2.2.2,(zp true [19,21,26] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3181 u30 30),(zp false [5,9] [40] 0 0 (by decide)),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u94 Z1494 94),(zp true [11,59,61] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨bk113.1.1.2.2.1,(zp true [21,31,61] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3574,(zp false [5,9,23] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z992,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z992,Z992⟩,⟨Z1623,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1623,Z1623⟩,⟨Z2754,(zp true [22,41,62] [] 0 0 (by decide)),Z2754,Z2754⟩,⟨Z3868,(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zp true [14,25] [16] 1 0 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.2⟩,⟨Z1201,(zp true [7,59,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z2048 u111 111),(zp true [14,25,62] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.2.2.1.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z404 u80 80),(zp true [26,31] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u94 Z1338 94),(zp true [11,25,35] [] 0 0 (by decide)),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp true [19,28,61] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3237,(R (R (zp false [27,63] [40] 1 0 (by decide)) u92 92) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z750,(zp true [59,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨bk113.1.2.2.2.2.1,(zp true [21,38,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3654,(zp false [5,18,33] [] 0 0 (by decide)),Z3654,Z3654⟩⟩,⟨⟨Z1021,(zp true [7,22,25] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R Z1780 u102 102),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2819 120),(zp true [25,35,59] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩,⟨(R Z3978 u78 78),(zp false [9,17,23] [] 0 0 (by decide)),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),bk65.1.1.1.2.1⟩,⟨(R Z1036 u92 92),(R (zp true [7,22,37] [] 0 0 (by decide)) u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2867 120),(R (zp true [25,37,62] [] 0 0 (by decide)) u102 102),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,31] [16] 1 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1207,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2062,(zp true [14,26,38] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨bk107.2.2.1.2.2.2,(zp true [31,38,41] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [26,61] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u94 Z1351 94),(zp true [11,25,61] [] 0 0 (by decide)),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨bk45.1.2.2.2.1,(zp true [19,35,41] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R (R Z3262 u111 111) u128 128),(zp false [3,5,9] [] 0 0 (by decide)),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [7,11,22] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1574,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1574,Z1574⟩,⟨bk113.1.2.1.2.1,(zp true [21,59,62] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3675,(zp false [5,20,30] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z1096,(zp true [7,26,28] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1870,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1870,Z1870⟩,⟨bk113.2.2.2.1.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [14,62] [16] 0 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R (R Z299 u78 78) u102 102)⟩,⟨Z1235,(zp true [11,14,31] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z2155,(zp true [14,31,41] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3076,(zp true [35,38,62] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z510 u78 78),(zp true [31,35] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1411 u92 92),(zp true [11,28,61] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.2.1.1,(zp true [21,22,61] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3455,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1590,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨(R u120 Z2660 120),(zp true [22,28,35] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3719,(zp false [5,30,33] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),bk65.2.1.1.1.2.1⟩,⟨(R u94 Z1139 94),(zp true [7,28,62] [] 0 0 (by decide)),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1949,(zp true [14,21,28] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2973,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z2973,Z2973⟩⟩,⟨⟨Z343,(zp true [22,26] [16] 1 0 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),Z343⟩,⟨Z1267,(zp true [11,19,62] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨bk43.1.2.2.1.2.2,(zp true [14,38,59] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u102 102),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z568,(zp true [35,59] [16] 1 0 (by decide)),Z568,Z568⟩,⟨Z1429,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1429,Z1429⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp true [21,28,31] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨Z3525,(zp false [5,6,20] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨Z959,(zp true [7,14,28] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1612,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1612,Z1612⟩,⟨bk49.2.1.2.2.1,(zp true [22,35,62] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3813,(zp false [6,17,23] [] 0 0 (by decide)),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z185,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z185⟩,⟨Z1180,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z1180,Z1180⟩,⟨Z2018,(zp true [14,22,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2994,(zp true [28,41,59] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R u16 Z367 16),(zp true [22,62] [16] 1 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1311,(zp true [11,22,31] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk43.2.1.2.1.2.1,(zp true [19,21,38] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u94 Z3202 94),(R (zp false [5,63] [40] 1 0 (by decide)) u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [38,61] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u94 Z1547 94),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨bk113.1.1.2.2.2.1,(zp true [21,35,59] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3591,(zp false [5,9,54] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z999,(zp true [7,21,25] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u16 Z1635 16),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u120 Z2771 120),(zp true [25,26,31] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3878,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),(zp false [9,20,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z1041 u92 92),(zp true [7,22,61] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1833,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1833,Z1833⟩,⟨(R u120 Z2873 120),(zp true [25,41,61] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z244,(R (zp true [14,37] [16] 1 0 (by decide)) u102 102),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z244⟩,⟨Z1215,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨(R u112 Z2084 112),(zp true [14,26,62] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3047,(zp true [31,41,59] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z472,(zp true [28,31] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1360,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3271,(zp false [3,5,39] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z780 16),(zp true [7,11,31] [] 0 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1578,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1578,Z1578⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [22,25,37] [] 0 0 (by decide)) u102 102),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3682,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [11,25] [32] 0 1 (by decide)),(R (zp false [9,30,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.2.1.1⟩,⟨Z1102,(zp true [7,26,38] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1880,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1880,Z1880⟩,⟨Z2947,(zp true [26,35,59] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨Z310,(zp true [19,21] [16] 1 0 (by decide)),(R (R (zp false [24,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z310⟩,⟨Z1239,(zp true [11,14,41] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2178,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z2178,Z2178⟩,⟨(R (R Z3100 u92 92) u128 128),(zp true [35,59,61] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [31,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1416,(zp true [11,31,38] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3462,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z894,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1600,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1600,Z1600⟩,⟨(R u120 Z2667 120),(zp true [22,28,59] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3733,(zp false [5,33,57] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z159⟩,⟨Z1149,(zp true [7,31,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1956,(zp true [14,21,38] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2982,(zp true [28,31,62] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨Z348,(zp true [22,35] [16] 1 0 (by decide)),Z348,Z348⟩,⟨Z1284,(zp true [11,21,28] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk43.2.1.1.2.1.2,(zp true [14,41,61] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.1,(zp true [38,59,61] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1466,(zp true [11,38,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u49 Z2505 49),(zp true [21,28,59] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3561,(zp false [5,6,33] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨Z983,(zp true [7,14,38] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1616,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1616,Z1616⟩,⟨bk113.2.2.1.2.2.1,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3854,(zp false [6,20,51] [] 0 0 (by decide)),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z189,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),Z189⟩,⟨Z1188,(zp true [7,38,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2029,(zp true [14,25,31] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2998,(zp true [28,59,62] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨Z380,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),Z380,Z380⟩,⟨Z1321,(zp true [11,22,41] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk43.2.1.1.2.2.1,(zp true [19,21,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3213,(R (zp false [6,63] [40] 0 0 (by decide)) u128 128),Z3213,Z3213⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [41,61] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u94 Z1554 94),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨bk49.1.2.2.1.1,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3596,(zp false [5,17,20] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨Z1003,(zp true [7,21,35] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2787,(zp true [25,28,61] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3882,(zp false [6,33,51] [] 0 0 (by decide)),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [7,59] [16] 1 0 (by decide)),(zp false [9,23,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1065,(zp true [7,25,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1847,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1847,Z1847⟩,⟨(R u120 Z2885 120),(zp true [25,61,62] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z263,(zp true [14,41] [16] 1 0 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z263⟩,⟨(R Z1227 u56 56),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2094 120),(zp true [14,28,38] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3063,(zp true [31,59,62] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z499,(zp true [28,38] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1384,(zp true [11,26,61] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk109.1.2.2.2.2.1,(zp true [21,22,26] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3339,(zp false [3,9,17] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z788 16),(zp true [7,11,41] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1582,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨bk113.2.1.1.2.1,(zp true [22,26,28] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3707,(zp false [5,23,54] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [11,31] [32] 0 1 (by decide)),(zp false [9,39,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1111,(zp true [7,26,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1886,(zp true [14,19,31] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2957,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z2957,Z2957⟩⟩,⟨⟨Z331,(zp true [19,41] [16] 1 0 (by decide)),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u92 92) u128 128),Z331⟩,⟨(R u120 Z1243 120),(zp true [11,19,21] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2203,(zp true [14,35,61] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1420,(zp true [11,31,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk45.2.2.1.2.1,(zp true [21,26,31] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3467,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z922,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨Z1604,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),Z1604,Z1604⟩,⟨(R u120 Z2673 120),(zp true [22,31,38] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3739,(R (zp false [5,39,63] [] 0 0 (by decide)) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z173,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(zp false [17,23,54] [] 0 0 (by decide)),Z173⟩,⟨Z1154,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z1154,Z1154⟩,⟨Z1965,(zp true [14,21,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2986,(zp true [28,35,62] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z352,(zp true [22,38] [16] 1 0 (by decide)),Z352,Z352⟩,⟨Z1301,(zp true [11,21,38] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨bk107.2.1.1.1.1,(zp true [14,61,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3169,(zp true [41,61,62] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1490 u30 30),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.1.1.2.2,(zp true [21,31,38] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3569,(zp false [5,6,57] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z988,(zp true [7,14,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1620,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1620,Z1620⟩,⟨Z2734,(zp true [22,38,62] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3861,(R (zp false [6,23,63] [] 0 0 (by decide)) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z193,(zp true [14,21] [16] 1 0 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),Z193⟩,⟨Z1194,(zp true [7,41,61] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R Z2044 u111 111),(zp true [14,25,41] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk43.2.2.2.1.2.2,(zp true [31,35,59] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z389,(zp true [25,59] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R Z1329 u30 30),(zp true [11,25,26] [] 0 0 (by decide)),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨bk107.2.1.2.1.1,(zp true [19,25,41] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3234,(zp false [23,24] [40] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R Z696 u30 30),(zp true [59,61] [16] 1 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1563 94),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨bk113.1.2.2.1.2.1,(zp true [21,38,41] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3620,(zp false [5,17,54] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨Z1007,(zp true [7,21,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1742,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1742,Z1742⟩,⟨(R u120 Z2815 120),(zp true [25,31,59] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3886,(zp false [6,51,57] [] 0 0 (by decide)),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.1.1⟩,⟨Z1090,(zp true [7,25,41] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1859,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1859,Z1859⟩,⟨(R (R u120 Z2890 120) u128 128),(zp true [26,28,62] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [14,61] [16] 0 0 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R (R Z295 u78 78) u102 102)⟩,⟨(R u120 Z1231 120),(zp true [11,14,22] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [14,28,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3071,(R (zp true [35,37,61] [] 0 0 (by decide)) u102 102),Z3071,Z3071⟩⟩,⟨⟨(R Z506 u78 78),(zp true [28,61] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1407 u92 92),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.2.1.1,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3439,(zp false [3,9,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1586,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1586,Z1586⟩,⟨Z2628,(zp true [22,26,59] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3713,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(zp false [17,18,23] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u94 Z1129 94),(zp true [7,28,38] [] 0 0 (by decide)),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨bk45.1.1.2.2.1,(zp true [14,19,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2962,(zp true [26,41,62] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z335,(zp true [21,59] [16] 1 0 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u128 128),Z335⟩,⟨(R u120 Z1247 120),(zp true [11,19,31] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp true [37,41,61] [] 0 0 (by decide)) u102 102),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1425,(zp true [11,35,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [21,26,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3496,(zp false [3,33,39] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z933,(zp true [7,14,21] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1608,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1608,Z1608⟩,⟨bk49.2.2.1.1.2.2,(zp true [22,31,62] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3767,(zp false [5,53,57] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z179,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(zp false [17,24,57] [] 0 0 (by decide)),Z179⟩,⟨Z1161,(zp true [7,35,61] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1969,(zp true [14,22,35] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2990,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z358 16),(zp true [22,59] [16] 1 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1306,(zp true [11,21,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.1.2.2.1,(zp true [19,21,28] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3182 u30 30),(zp false [5,23] [40] 0 0 (by decide)),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z618,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z618,Z618⟩,⟨(R u94 Z1500 94),(zp true [11,59,62] [] 0 0 (by decide)),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨bk113.1.1.2.1.2.1,(zp true [21,31,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3575,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z993,(zp true [7,19,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1624,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1624,Z1624⟩,⟨(R Z2756 u56 56),(zp true [22,59,61] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3873,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(zp true [14,25] [32] 0 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.2.1⟩,⟨Z1202,(zp true [7,61,62] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2049,(zp true [14,26,28] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk107.2.2.2.2.1.2,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z405 u80 80),(zp true [26,38] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u94 Z1339 94),(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨bk107.2.1.1.2.2.2,(zp true [19,31,35] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3252,(R (zp false [33,63] [40] 1 0 (by decide)) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z767,(zp true [61,62] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R u94 (R Z1570 u78 78) 94),(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨bk113.1.2.2.2.1,(zp true [21,41,59] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3656,(zp false [5,18,53] [] 0 0 (by decide)),Z3656,Z3656⟩⟩,⟨⟨Z1022,(zp true [7,22,26] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R Z1782 u102 102),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2821 120),(zp true [25,35,61] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩,⟨(R Z3980 u78 78),(zp false [9,17,24] [] 0 0 (by decide)),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [7,31] [32] 0 1 (by decide)),(zp false [9,18,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z1037 u92 92),(zp true [7,22,38] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2869 120),(zp true [25,38,41] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1209,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1209,Z1209⟩,⟨(R u112 Z2080 112),(zp true [14,26,41] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk107.2.2.2.2.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z455,(zp true [26,61] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u94 Z1352 94),(zp true [11,25,62] [] 0 0 (by decide)),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk45.2.1.1.1.1,(zp true [19,35,59] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3263 u111 111),(zp false [3,5,23] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [7,11,25] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1575,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1575,Z1575⟩,⟨bk49.2.1.2.1.2.1,(zp true [21,61,62] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3677,(zp false [5,20,51] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,14] [32] 0 1 (by decide)),(R (R (zp false [9,27,63] [] 0 0 (by decide)) u92 92) u128 128),bk65.1.2.1.2.1.2⟩,⟨Z1098,(zp true [7,26,31] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1875,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1875,Z1875⟩,⟨bk113.2.2.2.2.1.2,(zp true [26,31,59] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z300,(zp true [14,62] [16] 1 0 (by decide)),(R (zp false [23,57,63] [] 0 0 (by decide)) u128 128),Z300⟩,⟨(R u120 Z1236 120),(zp true [11,14,35] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2175,(zp true [14,31,59] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3077,(zp true [35,41,59] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,(zp true [11,28,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R (R u109 Z2328 109) u111 111),(zp true [21,22,62] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3456,(zp false [3,17,51] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1591,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1591,Z1591⟩,⟨(R u120 Z2661 120),(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3721,(zp false [5,30,53] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,59] [32] 0 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u94 Z1141 94),(zp true [7,31,35] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1950,(zp true [14,21,31] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2975,(zp true [28,31,41] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z344,(zp true [22,28] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1279,(zp true [11,21,22] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.2.1.1,(zp true [14,38,61] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z570 16),(zp true [35,59] [32] 0 1 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1431,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z1431,Z1431⟩,⟨(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(zp true [21,28,35] [] 0 0 (by decide)),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨Z3534,(zp false [5,6,23] [] 0 0 (by decide)),Z3534,Z3534⟩⟩,⟨⟨Z967,(zp true [7,14,31] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1613,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1613,Z1613⟩,⟨bk113.2.2.1.1.1,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3830,(zp false [6,17,53] [] 0 0 (by decide)),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z186,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u92 92) u128 128),Z186⟩,⟨Z1182,(R (zp true [7,37,61] [] 0 0 (by decide)) u102 102),Z1182,Z1182⟩,⟨Z2020,(zp true [14,22,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2995,(zp true [28,41,61] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨(R u16 Z370 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1315,(zp true [11,22,35] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk43.2.1.2.2.1.1,(zp true [19,21,41] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u94 Z3204 94),(R (zp false [5,63] [46] 0 0 (by decide)) u128 128),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,61] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u94 Z1549 94),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨bk113.1.2.1.1.2.2,(zp true [21,35,61] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3593,(zp false [5,9,57] [] 0 0 (by decide)),Z3593,Z3593⟩⟩,⟨⟨Z1000,(zp true [7,21,26] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R Z1647 u30 30),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u120 Z2773 120),(zp true [25,26,59] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3879,(zp false [6,30,51] [] 0 0 (by decide)),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [7,38] [32] 0 1 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1042,(zp true [7,22,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1837,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1837,Z1837⟩,⟨(R u120 Z2876 120),(zp true [25,41,62] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z247,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z247⟩,⟨Z1218,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z1218,Z1218⟩,⟨(R u120 Z2085 120),(zp true [14,28,31] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3052,(zp true [31,41,61] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z475,(zp true [28,31] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1362,(zp true [11,26,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk45.1.2.1.2.1,(zp true [19,38,59] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3277,(R (zp false [3,5,63] [] 0 0 (by decide)) u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z782 16),(zp true [7,11,35] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1579,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1579,Z1579⟩,⟨bk113.2.1.2.2.1,(zp true [22,25,41] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3683,(zp false [5,23,33] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1105,(zp true [7,26,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1882,(zp true [14,19,21] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2949,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z2949,Z2949⟩⟩,⟨⟨Z320,(zp true [19,21] [32] 0 1 (by decide)),(zp false [24,33,39] [] 0 0 (by decide)),Z320⟩,⟨(R u120 Z1240 120),(zp true [11,14,59] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2179,(zp true [14,35,38] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨(R (R Z3101 u92 92) u128 128),(zp true [35,59,62] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [31,41] [16] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1417,(zp true [11,31,41] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk45.2.1.2.1.2.2,(zp true [21,25,41] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3463,(zp false [3,18,51] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z905,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z905,Z905⟩,⟨Z1601,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1601,Z1601⟩,⟨Z2668,(zp true [22,28,61] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3735,(R (zp false [5,33,63] [] 0 0 (by decide)) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [17,23,30] [] 0 0 (by decide)),Z160⟩,⟨Z1150,(zp true [7,31,59] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1959,(zp true [14,21,41] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2983,(zp true [28,35,41] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨Z349,(zp true [22,35] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1286,(zp true [11,21,31] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R u43 Z2225 43),(zp true [14,41,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z589,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z589,Z589⟩,⟨(R Z1487 u30 30),(zp true [11,38,59] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk113.1.1.1.2.1,(zp true [21,28,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3563,(zp false [5,6,39] [] 0 0 (by decide)),Z3563,Z3563⟩⟩,⟨⟨Z984,(zp true [7,14,41] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1617,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨bk113.2.1.2.2.2.2,(zp true [22,38,41] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3858,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z190,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z190⟩,⟨Z1190,(zp true [7,38,61] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2038,(zp true [14,25,35] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2999,(zp true [28,61,62] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z383,(zp true [25,38] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1322,(zp true [11,22,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk43.2.2.1.1.1,(zp true [19,22,28] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3216,(zp false [9,57] [46] 0 0 (by decide)),Z3216,Z3216⟩⟩,⟨⟨(R Z665 u78 78),(zp true [41,61] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1556 94),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨bk49.1.2.1.2.1,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3614,(zp false [5,17,23] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨Z1004,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),Z1004,Z1004⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2801,(zp true [25,28,62] [] 0 0 (by decide)),Z2801,Z2801⟩,⟨Z3883,(zp false [6,33,57] [] 0 0 (by decide)),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [7,59] [32] 0 1 (by decide)),(R (zp false [9,23,63] [] 0 0 (by decide)) u128 128),bk65.1.1.2.2.1.1⟩,⟨Z1070,(zp true [7,25,35] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1849,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u102 102),Z1849,Z1849⟩,⟨(R (R u120 Z2887 120) u128 128),(zp true [26,28,31] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z267,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z267⟩,⟨Z1228,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1228,Z1228⟩,⟨(R u120 (R u112 Z2095 112) 120),(zp true [14,28,41] [] 0 0 (by decide)),(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,⟨Z3065,(zp true [31,61,62] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z500,(zp true [28,41] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1385,(zp true [11,26,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.1.2.2.2.1,(zp true [21,22,28] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3394,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u16 Z789 16),(zp true [7,11,59] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1583,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨bk113.2.1.1.1.2.2,(zp true [22,26,31] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3708,(R (zp false [5,23,63] [] 0 0 (by decide)) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,35] [16] 1 0 (by decide)),(zp false [9,51,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1114,(zp true [7,28,31] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1888,(zp true [14,19,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2958,(zp true [26,38,41] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z332,(zp true [19,61] [16] 1 0 (by decide)),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u92 92) u128 128),Z332⟩,⟨Z1244,(zp true [11,19,22] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2204,(zp true [14,35,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3105,(R (zp true [37,38,61] [] 0 0 (by decide)) u102 102),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,59] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1421,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1421,Z1421⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp true [21,26,35] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,⟨Z3488,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z930,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨Z1605,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1605,Z1605⟩,⟨Z2674,(zp true [22,31,41] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨Z3741,(zp false [5,51,57] [] 0 0 (by decide)),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z175,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),Z175⟩,⟨Z1155,(zp true [7,35,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1966,(zp true [14,22,26] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2987,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z2987,Z2987⟩⟩,⟨⟨Z353,(zp true [22,38] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1302,(zp true [11,21,41] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk107.1.2.2.2.1.1,(zp true [19,21,22] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3179,(zp true [59,61,62] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [37,61] [16] 1 0 (by decide)) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1491 u30 30),(zp true [11,41,61] [] 0 0 (by decide)),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.1.1.1.2.1,(zp true [21,31,41] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3570,(R (zp false [5,6,63] [] 0 0 (by decide)) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z990,(zp true [7,19,21] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1621,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1621,Z1621⟩,⟨Z2742,(zp true [22,41,59] [] 0 0 (by decide)),Z2742,Z2742⟩,⟨Z3864,(zp false [6,24,54] [] 0 0 (by decide)),Z3864,Z3864⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u128 128),bk1.2.2.1.1.2.2⟩,⟨Z1196,(zp true [7,41,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R Z2046 u111 111),(zp true [14,25,59] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk43.2.2.2.1.2.1,(zp true [31,35,61] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z400 u80 80),(zp true [26,28] [16] 1 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1330 u30 30),(zp true [11,25,28] [] 0 0 (by decide)),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp true [19,25,59] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3235,(R (zp false [24,27] [40] 0 0 (by decide)) u92 92),Z3235,Z3235⟩⟩,⟨⟨Z724,(zp true [59,61] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨bk113.1.2.1.2.2.2,(zp true [21,38,59] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3652,(R (zp false [5,17,63] [] 0 0 (by decide)) u128 128),Z3652,Z3652⟩⟩,⟨⟨Z1008,(zp true [7,21,61] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1778 u102 102),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2816 120),(zp true [25,31,61] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩,⟨Z3889,(R (zp false [6,57,63] [] 0 0 (by decide)) u128 128),Z3889,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨Z1091,(zp true [7,25,59] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1862,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1862,Z1862⟩,⟨(R (R u120 Z2891 120) u128 128),(zp true [26,31,35] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),(zp true [14,61] [16] 1 0 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),(R Z296 u102 102)⟩,⟨Z1232,(zp true [11,14,25] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [14,31,35] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3073,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),Z3073,Z3073⟩⟩,⟨⟨(R Z507 u78 78),(zp true [28,62] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1408 u92 92),(zp true [11,28,38] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(zp true [21,22,38] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3451,(R (zp false [3,9,63] [] 0 0 (by decide)) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1587,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1587,Z1587⟩,⟨Z2648,(zp true [22,26,61] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3715,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,38] [16] 1 0 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨(R u94 Z1130 94),(zp true [7,28,41] [] 0 0 (by decide)),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨bk109.1.1.2.2.2.2,(zp true [14,21,22] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2963,(zp true [26,59,61] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z336,(zp true [21,59] [32] 0 1 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),Z336⟩,⟨Z1254,(zp true [11,19,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.1.1.1,(R (zp true [14,37,61] [] 0 0 (by decide)) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,62] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1426,(zp true [11,35,61] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [21,26,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3506,(zp false [3,33,51] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z934,(zp true [7,14,22] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1609,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1609,Z1609⟩,⟨bk49.2.1.2.2.2.2,(zp true [22,35,41] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3774,(R (zp false [5,53,63] [] 0 0 (by decide)) u128 128),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z181,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),Z181⟩,⟨Z1164,(zp true [7,35,62] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2008,(R (zp true [14,22,37] [] 0 0 (by decide)) u102 102),Z2008,Z2008⟩,⟨Z2991,(zp true [28,38,41] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨Z359,(zp true [22,59] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1307,(zp true [11,22,25] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.2.1.1.2.1.2,(zp true [19,21,31] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3183 u30 30),(zp false [5,53] [40] 0 0 (by decide)),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [38,41] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u94 Z1501 94),(zp true [11,61,62] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk113.1.1.2.1.1,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3578,(zp false [5,9,30] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z994,(zp true [7,19,59] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1625,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1625,Z1625⟩,⟨(R Z2757 u56 56),(zp true [22,59,62] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3874,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.2,(zp true [14,26] [16] 1 0 (by decide)),(R (zp false [18,57,63] [] 0 0 (by decide)) u128 128),bk65.2.2.1.1.2.2⟩,⟨Z1203,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1203,Z1203⟩,⟨Z2050,(zp true [14,26,31] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk107.2.2.2.1.2.2,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R u94 Z1340 94),(zp true [11,25,38] [] 0 0 (by decide)),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R (R Z3258 u111 111) u128 128),(R (zp false [39,63] [40] 0 0 (by decide)) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨bk113.1.2.2.1.2.2,(zp true [21,41,61] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3671,(zp false [5,18,54] [] 0 0 (by decide)),Z3671,Z3671⟩⟩,⟨⟨Z1025,(zp true [7,22,28] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1784,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1784,Z1784⟩,⟨(R u120 Z2822 120),(R (zp true [25,37,41] [] 0 0 (by decide)) u102 102),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3984,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3984,Z3984⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
