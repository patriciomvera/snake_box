import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s41948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 6272613645666841002010) (lf 90117)) (node (lf 2886000675) (lf 131950724382792) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 7822257255745224917044) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 9150639019429028773972) (lf 14967038111) (lf 14967038111))) (node (node (lf 221195) (lf 3350935) (lf 8781559999676346351658) (lf 221195)) (node (lf 128104984289417) (lf 774704902646890524) (lf 128104984289417) (lf 128104984289417)) (node (lf 129206509478091) (lf 8855473082258443518004) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407277777095) (lf 1103492970789290026) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027202705) (lf 3342703) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645356941328) (lf 9150593952646429409308) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178595533) (lf 8265096213702441074752) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411962027) (lf 7674728314962298044424) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10671595675) (lf 1116985075625295912) (lf 10671595675) (lf 10671595675)) (node (lf 105015911276715) (lf 7896161319033439420456) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401685) (lf 1144039658134208584) (lf 5973401685) (lf 5973401685)) (node (lf 132507192107217) (lf 7969930265536739541004) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1204359) (lf 3326231) (lf 7453232291282698944544) (lf 1204359)) (node (lf 11611218053) (lf 1008922874092453972) (lf 11611218053) (lf 11611218053)) (node (lf 1026937276964839556) (lf 9150449850652492824628) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709622460577) (lf 9150666042126304673878) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112710479093893) (lf 3244363) (lf 7674728344649111994430) (lf 112710479093893)) (node (lf 8633913991695816810634) (lf 9371756723147742019612) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082885) (lf 954865381221662778) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498665) (lf 7969660047360073564168) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3557007381) (lf 3473785) (lf 3557007381) (lf 3557007381)) (node (lf 132504104607889) (lf 9150359772062875484200) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745107) (lf 8634085138372831739968) (lf 1745107) (lf 1745107)) (node (lf 15906676909) (lf 7969930263337716285448) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521223348365) (lf 963869285364187188) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719070832476190) (lf 8634103139577201721384) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 8120901705) (lf 9150539935839179931724) (lf 8120901705) (lf 8120901705)) (node (lf 811091) (lf 8781370836397368541204) (lf 811091) (lf 811091)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8560054953404329705510) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1080987064931844192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 8486421107193269551156) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772475619) (lf 9372063005305799114848) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 3178845) (lf 8560226107782356140102) (lf 1433745)) (node (lf 1062946280693907596) (lf 963856087936204828) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 8486466146488078221370) (lf 7449747535) (lf 7449747535)) (node (lf 66527500509225) (lf 7231844327605877866504) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1237015) (lf 810733703893778460) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 8633913988392851816488) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109332) (lf 9150666030031676768320) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192090855) (lf 7453151215494289850380) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6375858207) (lf 1144013270727770164) (lf 6375858207) (lf 6375858207)) (node (lf 17114325151) (lf 9371756731943835041836) (lf 17114325151) (lf 17114325151)) (node (lf 14899888282) (lf 8634112166567665778764) (lf 14899888282) (lf 14899888282)) (node (lf 8121147495) (lf 8560181044298291658772) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1630343) (lf 3391797) (lf 8560262118987189125158) (lf 1630343)) (node (lf 7046766631) (lf 1117024658043895920) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 8634040095779488186420) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 9372063010803357253738) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435957261) (lf 3424615) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 8265096193911231774748) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1026926274868215872) (lf 16040845519) (lf 16040845519)) (node (lf 1080992019110461608) (lf 7010528434717234380808) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2214764553) (lf 774711504212951080) (lf 2214764553) (lf 2214764553)) (node (lf 4362510377) (lf 1008898681950765096) (lf 4362510377) (lf 4362510377)) (node (lf 122610110881991) (lf 1144030862041055304) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372026984762366017742) (lf 7453205258689818394636) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6509830161) (lf 1026926277485690944) (lf 6509830161) (lf 6509830161)) (node (lf 5033730115) (lf 9150503889449974857772) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 8412724220483030745172) (lf 69825364418639) (lf 69825364418639)) (node (lf 1720444884563640382) (lf 7453250300183650320406) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 7453250302382673575962) (lf 155659)) (node (lf 1859747) (lf 139647305891912) (lf 1859747) (lf 1859747)) (node (lf 117111747289283) (lf 8633913994989921583156) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579551) (lf 9372062998708729348180) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1269899) (lf 3547567) (lf 7453340386469849055280) (lf 1269899)) (node (lf 58827831877675) (lf 6862999529118679597084) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198019) (lf 9150639001836842729524) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526567) (lf 1103509466550960216) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 8855464061865049227292) (lf 106114751783081) (lf 106114751783081)) (node (lf 132505178579089) (lf 8855392024062220468288) (lf 132505178579089) (lf 132505178579089)) (node (lf 1071986469458690218) (lf 8781532959386884407304) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12550660251) (lf 810742500255236140) (lf 12550660251) (lf 12550660251)) (node (lf 104466155454634) (lf 8855392010868080934952) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882121) (lf 1144040757645852744) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507191877809) (lf 7305586274501646270484) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335435) (lf 3293467) (lf 7453340377673756033056) (lf 1335435)) (node (lf 15369314437) (lf 1117009264881107028) (lf 15369314437) (lf 15369314437)) (node (lf 98530627489893313900199942) (lf 963869282075738164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976446263456) (lf 8855464099248444571744) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7526974222789667537028) (lf 3211601) (lf 7969903271426765963326) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 7527136358968959959068) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1053944574500208698) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755017) (lf 6272568599774962565128) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 7822230227550390878248) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134467) (lf 8486529200181396406336) (lf 14430134467) (lf 14430134467)) (node (lf 62129856929895) (lf 8191327221019652587528) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86321998758028) (lf 1026919680147488820) (lf 86321998758028) (lf 86321998758028)) (node (lf 140200686117051) (lf 8855473075661373751336) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904298930389) (lf 9150548943038434689100) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007267) (lf 7453250299084138692628) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1155205) (lf 3309867) (lf 7453340380972290916390) (lf 1155205)) (node (lf 11342766243) (lf 1035953267949748324) (lf 11342766243) (lf 11342766243)) (node (lf 57729259987013) (lf 9371864822732938641460) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772442787) (lf 9371981942711529554020) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 3375457) (lf 8781695123058330501190) (lf 1695883)) (node (lf 4228259887) (lf 1053928081825792028) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 9371954898024021098554) (lf 6375989319) (lf 6375989319)) (node (lf 132506789404901) (lf 7969714090555602108424) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10671546515) (lf 918820095219302428) (lf 10671546515) (lf 10671546515)) (node (lf 169328347856916) (lf 7822284270745919422504) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 1008918473160097864) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 8559955859918876213260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14966595743) (lf 1008908580172857402) (lf 14966595743) (lf 14966595743)) (node (lf 4362592289) (lf 864785691287486508) (lf 4362592289) (lf 4362592289)) (node (lf 794709) (lf 8855491109851092566092) (lf 794709) (lf 794709)) (node (lf 7986798679) (lf 8191264177221939052564) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4899086345) (lf 3211577) (lf 7453340383171314171946) (lf 4899086345)) (node (lf 57727649128457) (lf 1144050654123114616) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 8412724202890844700724) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1103509461182251016) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3309929) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8855392004271011168284) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 1116998268757803072) (lf 62127843434569) (lf 62127843434569)) (node (lf 1925227) (lf 7674611221371986198536) (lf 1925227) (lf 1925227))) (node (node (lf 729109) (lf 864783496760524840) (lf 729109) (lf 729109)) (node (lf 8120606761) (lf 1080956277062434856) (lf 8120606761) (lf 8120606761)) (node (lf 122609976631447) (lf 1053959967663112264) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372026984762097385646) (lf 7453250294686092181516) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 123705863954589) (lf 1116998270033264704) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 9371900847131911159852) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382309134366) (lf 9150593983432754987092) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17114710238) (lf 7453367393773962166294) (lf 17114710238) (lf 17114710238))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 7453376403172240179226) (lf 548899)) (node (lf 12013887651) (lf 1026932874555457612) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 7527136372163099492404) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338081) (lf 9150593984532266614870) (lf 6510338081) (lf 6510338081))) (node (node (lf 42334217805837) (lf 3227975) (lf 8191264192615101841456) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 7822230220953321111580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 9372062981116543303732) (lf 1679437) (lf 1679437)) (node (lf 1071984270166999206) (lf 7453115184498247565320) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 97318390276241) (lf 9150620974244193681436) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080978823360118928) (lf 8412679173491640680512) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175177963) (lf 8191246156226359771144) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143888236565) (lf 837768496066019380) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 8412679160297501147176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 1117024657037197384) (lf 66526963769429) (lf 66526963769429)) (node (lf 132506789224625) (lf 8559964871516177481748) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597603) (lf 3162407) (lf 8191264183819008819232) (lf 1597603)) (node (lf 810742502202294404) (lf 1008923973335646294) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 98531217821735768159698950) (lf 1053941275965325364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 8855473106447699329120) (lf 7181475939) (lf 7181475939))) (node (node (lf 385041) (lf 3391829) (lf 8560181070686570725444) (lf 385041)) (node (lf 11879686315) (lf 8412580074508629049372) (lf 11879686315) (lf 11879686315)) (node (lf 936861435992506508) (lf 7896125300132025040954) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454227529) (lf 7674521149379438624776) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117110136348821) (lf 3408255) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 8486313014205142695976) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 9371972915721065496640) (lf 1744981) (lf 1744981)) (node (lf 62129856897071) (lf 5682263784414951669772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214846487) (lf 1053941277911760948) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117039) (lf 9372062974519473537064) (lf 140200686117039) (lf 140200686117039)) (node (lf 136354006221012) (lf 8855446073854818779212) (lf 136354006221012) (lf 136354006221012)) (node (lf 1859763) (lf 8560081965106489327636) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1613957) (lf 3522861) (lf 7453376409769309945894) (lf 1613957)) (node (lf 15503515811) (lf 1117018061242564708) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 8486457135990288580660) (lf 44535120453641) (lf 44535120453641)) (node (lf 195720049893474) (lf 9150666049822886068324) (lf 195720049893474) (lf 195720049893474))) (node (node (lf 1433759) (lf 3375461) (lf 8781623070961850581072) (lf 1433759)) (node (lf 7449468971) (lf 7896125283639350624284) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 9150620990736868098106) (lf 14027448519) (lf 14027448519)) (node (lf 132506789404841) (lf 6494001586253917896712) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1543675913) (lf 1008892087766876188) (lf 1543675913) (lf 1543675913)) (node (lf 12819259543) (lf 8486367057400671240232) (lf 12819259543) (lf 12819259543)) (node (lf 52232641372183) (lf 1117004865827602504) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203907735727) (lf 7453160222693544607756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12819095703) (lf 105562176553024) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 8412580083304722071596) (lf 106115691323553) (lf 106115691323553)) (node (lf 696349) (lf 9372062994310682837068) (lf 696349) (lf 696349)) (node (lf 16712106216) (lf 7453178242589612261398) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 756683911430455428) (lf 3391803) (lf 7969876238833885413418) (lf 756683911430455428)) (node (lf 11342766217) (lf 7527028272577902870556) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527527676485877768) (lf 9150593965840568942644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 61029808136231) (lf 1103478675661520916) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 3441003) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 8412679153700431380508) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 8265060184905422045248) (lf 62128917192781) (lf 62128917192781)) (node (lf 1630363545428901930) (lf 7453277314084833198088) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 729097) (lf 963862688294420520) (lf 729097) (lf 729097)) (node (lf 991297) (lf 7896125290236420390952) (lf 991297) (lf 991297)) (node (lf 999917878962176150) (lf 1053965465221333064) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 62129856913457) (lf 8781532961585907662860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123708011454621) (lf 117656804573256) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 9150611975841031946284) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 8855464092651374805076) (lf 15101321375) (lf 15101321375)) (node (lf 140203706269886) (lf 8191246163922941165590) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 8191264180520473935898) (lf 1204357)) (node (lf 15369314467) (lf 1117004867103031372) (lf 15369314467) (lf 15369314467)) (node (lf 954875284410613892) (lf 8412580087702768582708) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738332016672) (lf 9150611998930776129622) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112709673787525) (lf 3424585) (lf 8560262124484747264048) (lf 112709673787525)) (node (lf 129205167038635) (lf 8486313007608072929308) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 8265006138411358617658) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 7231790284410349322248) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 9372026939125384740892) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 9150548936441364922432) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 7969903241739952013320) (lf 16175177957) (lf 16175177957))) (node (node (lf 10477894764999764770828) (lf 98965375221812) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705583) (lf 8855446054063609479208) (lf 69823216705583) (lf 69823216705583)) (node (lf 8120901717) (lf 8412670172889455689804) (lf 8120901717) (lf 8120901717)) (node (lf 1085498367650955440) (lf 8781343814799604269076) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 8191327234213792120864) (lf 1409359877)) (node (lf 1026919682631024772) (lf 1117010364392734806) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 127008023109831) (lf 7822338320538517733428) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504023779) (lf 9150639026026098540640) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 3408215) (lf 8781695121958818873412) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 9150449837458353291292) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 57731139051561) (lf 6272586614173472079880) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 954862087519248530) (lf 3539327) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12148170899) (lf 9371756729744811786280) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 9371981922920320254016) (lf 119311307530389) (lf 119311307530389)) (node (lf 110620845065368920025317422) (lf 6493920523659648335884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4228112411) (lf 1080962875944468532) (lf 4228112411) (lf 4228112411)) (node (lf 17114325179) (lf 7822230229749414133804) (lf 17114325179) (lf 17114325179)) (node (lf 14967005339) (lf 8634103159368411021388) (lf 14967005339) (lf 14967005339)) (node (lf 2007269) (lf 7674728321559367811092) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3260721) (lf 8191264187117543702566) (lf 581639)) (node (lf 3288670247) (lf 1117019160754192486) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852101) (lf 9371900851529957670964) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425541) (lf 9150639029324633423974) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187857) (lf 3506533) (lf 8781695136252470034526) (lf 1187857)) (node (lf 11879702699) (lf 8633995046589074866204) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 918839882200711232) (lf 14966972619) (lf 14966972619)) (node (lf 136904835899561) (lf 7674593206973476683784) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5972959255) (lf 1080949681804935196) (lf 5972959255) (lf 5972959255)) (node (lf 12752142486) (lf 9371810772940340330536) (lf 12752142486) (lf 12752142486)) (node (lf 103367511432038939215052822) (lf 1035944469373550664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203773485263) (lf 7453178237092054122508) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 4362346525) (lf 1008911878707740736) (lf 4362346525) (lf 4362346525)) (node (lf 106115624206496) (lf 1008900880974020652) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825498701911) (lf 8634040113371674230868) (lf 69825498701911) (lf 69825498701911)) (node (lf 1999084) (lf 7969714098252183502870) (lf 1999084) (lf 1999084)))) (node (node (node (lf 92368641532038) (lf 3211583) (lf 7674755355251759988778) (lf 92368641532038)) (node (lf 128104447402121) (lf 8412471988117571960860) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 8855464075059188760628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118569510) (lf 1103500665894404116) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11879456905) (lf 3244399) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446953) (lf 8412724189696705167388) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 8855355995265201438784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407546245291) (lf 7453340364479616499720) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10404098780955983101962) (lf 1035920282600914984) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576050203) (lf 8633995053186144632872) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1035953265466703944) (lf 1777753) (lf 1777753)) (node (lf 1657386792662138928) (lf 8781541968785162420236) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1008911880453079196) (lf 125353654517832) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 8855473099850629562452) (lf 140202833862863) (lf 140202833862863)) (node (lf 3318163) (lf 8191291199919214952470) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 7453205266386399789082) (lf 155653)) (node (lf 1368227) (lf 136348502523976) (lf 1368227) (lf 1368227)) (node (lf 55530236715013) (lf 8264979113515059462196) (lf 55530236715013) (lf 55530236715013)) (node (lf 17114587343) (lf 9371999948313946046548) (lf 17114587343) (lf 17114587343))) (node (node (lf 352267) (lf 3408193) (lf 8781587021274110623786) (lf 352267)) (node (lf 1044931881915957384) (lf 7527046286976412385308) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13758980291) (lf 9150620987438333214772) (lf 13758980291) (lf 13758980291)) (node (lf 131407277777063) (lf 1103500667370799146) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7674638256168252833928) (lf 3375473) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524526761) (lf 9371954881531346681884) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353743) (lf 8412670166292385923136) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411765419) (lf 7969876220142187741192) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 102814874558611) (lf 1116985075893731368) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 8265096200508301541416) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348809) (lf 1053968763756265544) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192107185) (lf 8781587004781436207116) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1335431) (lf 3195163) (lf 7453250305681208459296) (lf 1335431)) (node (lf 15369347241) (lf 1026937272333533268) (lf 15369347241) (lf 15369347241)) (node (lf 1630279) (lf 9371810779537410097204) (lf 1630279) (lf 1630279)) (node (lf 123709958062288) (lf 9372026971011221946454) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112711552835717) (lf 3260747) (lf 7453376422963449479230) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 837755297430192156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 1008908577555415098) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642343) (lf 8191020976244990836744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5704491029) (lf 3506553) (lf 5704491029) (lf 5704491029)) (node (lf 7084346957107568115856) (lf 7084360464600666636328) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916739) (lf 8855446067257749012544) (lf 14295916739) (lf 14295916739)) (node (lf 15906480301) (lf 8191291192222633558024) (lf 15906480301) (lf 15906480301))) (node (node (lf 720662262378037388) (lf 963869285632622644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575611) (lf 8855464068462118993960) (lf 12953575611) (lf 12953575611)) (node (lf 123709622509781) (lf 9371900864724097204300) (lf 123709622509781) (lf 123709622509781)) (node (lf 811059) (lf 7453232284685629177876) (lf 811059) (lf 811059)))) (node (node (node (lf 1122437) (lf 3195179) (lf 8781415882289246978086) (lf 1122437)) (node (lf 10847144904496058220550) (lf 1117015861950873696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 8633995059783214399540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 8634112179761805312100) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3277151) (lf 8781587036667273412678) (lf 1695889)) (node (lf 1433647) (lf 1008892084880998428) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 9371909862027747311674) (lf 5302214727) (lf 5302214727)) (node (lf 108807456308923179341512744) (lf 7305631303900850290696) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5838659603) (lf 810733704162213916) (lf 5838659603) (lf 5838659603)) (node (lf 12550824083) (lf 9150422822457658785832) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 9372026958916594040896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735787) (lf 7674512144379207122956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805829787) (lf 102263641669690) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588751483038) (lf 837764093523214380) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14899822746) (lf 8855473095452583051340) (lf 14899822746) (lf 14899822746)) (node (lf 8121147479) (lf 8781541973183208931348) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1122313) (lf 3424565) (lf 8781695105466144456742) (lf 1122313)) (node (lf 57727112241161) (lf 1117024658312331376) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 8855401024664405458996) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 9372063014101892137072) (lf 15638241477) (lf 15638241477))) (node (node (lf 2214731785) (lf 3457383) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 8412670146501176623132) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 1035933474257174592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117020816129425576) (lf 7231889363602151653384) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 270357) (lf 810740300963545128) (lf 270357) (lf 270357)) (node (lf 532533) (lf 1026913080728682536) (lf 532533) (lf 532533)) (node (lf 122610110881943) (lf 1008923970718318664) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372026984762366017710) (lf 7969714092754625363980) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6510092321) (lf 1080969471201902599) (lf 6510092321) (lf 6510092321)) (node (lf 5033746499) (lf 7896161321232462676012) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393488019486) (lf 8486511196778003169364) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1720444884563509310) (lf 7453277321781414592534) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 7453277323980437848090) (lf 286731)) (node (lf 11476983971) (lf 954875280517398604) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 9150422829054728552500) (lf 125907840311491) (lf 125907840311491)) (node (lf 9371954918370892693662) (lf 8412724221582542372950) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1400971) (lf 3227973) (lf 7453376415266868084784) (lf 1400971)) (node (lf 58827831861283) (lf 7084360458003596869660) (lf 58827831861283) (lf 58827831861283)) (node (lf 15772278987) (lf 9371999930721760002100) (lf 15772278987) (lf 15772278987)) (node (lf 127008828350631) (lf 5460866824533992112136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 9150611967044938924060) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353681) (lf 9150539929242110165056) (lf 132506252353681) (lf 132506252353681)) (node (lf 1071986469458493610) (lf 7453376393276635529224) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12550627475) (lf 954857688062918700) (lf 12550627475) (lf 12550627475)) (node (lf 104466155454618) (lf 9150539916047970631720) (lf 104466155454618) (lf 104466155454618)) (node (lf 5973401673) (lf 1080992560946430024) (lf 5973401673) (lf 5973401673)) (node (lf 132507057856721) (lf 7453160227091591118868) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597579) (lf 3326235) (lf 7453376406470775062560) (lf 1597579)) (node (lf 12148121733) (lf 1117009265149542484) (lf 12148121733) (lf 12148121733)) (node (lf 98531217785703672605851654) (lf 1008905279020531764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709555343520) (lf 9150612004428334268512) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 7527046280383705464964) (lf 3244369) (lf 8191264200311683235902) (lf 7527046280383705464964)) (node (lf 164929965760554) (lf 7822284264148849655836) (lf 164929965760554) (lf 164929965760554)) (node (lf 130306155323533) (lf 1080966172667084858) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500754985) (lf 7231799291609604079624) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497287824) (lf 7896017203845363302440) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430134419) (lf 8634103152771341254720) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574827) (lf 8560262102494514708488) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87971467526284) (lf 1026919680415924276) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953575599) (lf 9150620980841263448104) (lf 12953575599) (lf 12953575599)) (node (lf 1117015867454570708) (lf 8412724216084984234060) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007251) (lf 8560054943508725055508) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 7305793449980110340134) (lf 13221601413)) (node (lf 11745435815) (lf 1053967666459263076) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 7896161325630509187124) (lf 40136939708425) (lf 40136939708425)) (node (lf 8634112179769926238370) (lf 8855491123045232099428) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302663) (lf 3473761) (lf 7969930299621600002122) (lf 1302663)) (node (lf 7449485359) (lf 1080949679992668188) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8486529196882861523002) (lf 7449731143) (lf 7449731143)) (node (lf 136904835916005) (lf 8191075019440519381000) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642899) (lf 954848891969896476) (lf 14429642899) (lf 14429642899)) (node (lf 12148170901) (lf 7896071247040891846696) (lf 12148170901) (lf 12148170901)) (node (lf 48934106488855) (lf 1026932871938015304) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058063) (lf 8781316788803793485836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579287) (lf 1080966174479351866) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 7822284272944942678060) (lf 35738356162593) (lf 35738356162593)) (node (lf 794701) (lf 9150639015030982262860) (lf 794701) (lf 794701)) (node (lf 2039929) (lf 8191291198819703324692) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4899282953) (lf 3227961) (lf 7305793452179133595690) (lf 4899282953)) (node (lf 7046766601) (lf 6641584557038233780252) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745161) (lf 8486511179185817124916) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616135) (lf 1103463281961631756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436088337) (lf 3342697) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 9150539909450900865052) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192783) (lf 1144019866924679232) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076604459) (lf 8191120055436793167880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 270345) (lf 92368037019688) (lf 270345) (lf 270345)) (node (lf 991285) (lf 1116985074618269736) (lf 991285) (lf 991285)) (node (lf 118211661586583) (lf 1117010363385823304) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372022478413690945710) (lf 7453277316283856453644) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 123708011454623) (lf 112159514787912) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 8265105209906579554348) (lf 15235326147) (lf 15235326147)) (node (lf 15101321431) (lf 9371954912317672259668) (lf 15101321431) (lf 15101321431)) (node (lf 17114710206) (lf 7674728322658879438870) (lf 17114710206) (lf 17114710206))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 7674737332057157451802) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1053954472319729740) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 7822284277342989189172) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 9371954913417183887446) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 8560199074089963962416) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 7896017197248293535772) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 864793387868880954) (lf 44535388921925) (lf 44535388921925)) (node (lf 1044962122311188646) (lf 7674476113383164837896) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 9371981903129110954012) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966672) (lf 8486466149786613104704) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906726117) (lf 8560181037701221892104) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143888236557) (lf 864790093561856052) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 9150548923247225389096) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 1144046255204073544) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367919587536) (lf 6272586620770541846548) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8781559994178788212768) (lf 7158066364012550996100)) (node (lf 1026919682631073954) (lf 1008923970718318603) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 118211393151171) (lf 1080962874132201524) (lf 118211393151171) (lf 118211393151171)) (node (lf 6778806339) (lf 9150621011627589025888) (lf 6778806339) (lf 6778806339))) (node (node (lf 647185) (lf 3473749) (lf 7969930296323065118788) (lf 647185)) (node (lf 130304007577771) (lf 8486367050803601473564) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 8265060181606887161914) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129454227497) (lf 7969669054559328321544) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 117110136283269) (lf 3441023) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482931) (lf 8633886966795087544360) (lf 1482931) (lf 1482931)) (node (lf 5704818709) (lf 8634112159970596012096) (lf 5704818709) (lf 5704818709)) (node (lf 69826438324327) (lf 5903624713299868942348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 4228128799) (lf 1053941275965161483) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117023) (lf 7084360466799689891884) (lf 140200686117023) (lf 140200686117023)) (node (lf 136354476007638) (lf 9150593979034708475980) (lf 136354476007638) (lf 136354476007638)) (node (lf 1728691) (lf 7453340371076686266388) (lf 1728691) (lf 1728691)))) (node (node (node (lf 73735) (lf 3178801) (lf 7674737338654227218470) (lf 73735)) (node (lf 15503581351) (lf 1144039659006836836) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 8634031088580233429044) (lf 57730333745223) (lf 57730333745223)) (node (lf 1603338648727339076) (lf 9372026978707803340900) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1695903) (lf 3391845) (lf 8781695128555888640080) (lf 1695903)) (node (lf 4228243495) (lf 8265060165114212745244) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 9371981919621785370682) (lf 14966989007) (lf 14966989007)) (node (lf 136904835915945) (lf 7231871349203642138632) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 188437) (lf 1026906486007955484) (lf 188437) (lf 188437)) (node (lf 12013854871) (lf 8633941009990616088616) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151174) (lf 963886874261880904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773485287) (lf 7674521151578461880332) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14966579351) (lf 105562444988480) (lf 14966579351) (lf 14966579351)) (node (lf 106115624206496) (lf 9150449846254446313516) (lf 106115624206496) (lf 106115624206496)) (node (lf 630813) (lf 8265105231896812109908) (lf 630813) (lf 630813)) (node (lf 16712106200) (lf 7231844335302459260950) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 79174032212100) (lf 3440955) (lf 7453376411968333201450) (lf 79174032212100)) (node (lf 15637749927) (lf 7822176177757792567324) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485861384) (lf 9371954894725486215220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118798918) (lf 1103490770289606676) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 3457387) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 8486466129995403804700) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 8412634137495366893632) (lf 62128917192777) (lf 62128917192777)) (node (lf 1630361895557480490) (lf 8560081958509419560968) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1269787) (lf 1008898684568207400) (lf 1269787) (lf 1269787)) (node (lf 991273) (lf 8265060171711282511912) (lf 991273) (lf 991273)) (node (lf 972895731106496662) (lf 1080987063388209224) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 62129856716849) (lf 7453376395475658784780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 123708011454609) (lf 117657073008712) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 9371972904725949218860) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 9150611997831264501844) (lf 123710025162959) (lf 123710025162959)) (node (lf 3187075) (lf 7674755344256643710998) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 8781559990880253329434) (lf 1335429)) (node (lf 12148121763) (lf 1144026464598868044) (lf 12148121763) (lf 12148121763)) (node (lf 1026932878448541828) (lf 8486367063997741006900) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179345) (lf 9371972927815693402198) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293082253) (lf 3490121) (lf 8781623053369664536624) (lf 95118293082253)) (node (lf 129205167022243) (lf 8633886960198017777692) (lf 129205167022243) (lf 129205167022243)) (node (lf 5167996941) (lf 8412580091001303466042) (lf 5167996941) (lf 5167996941)) (node (lf 62129454243941) (lf 7305577260705321746440) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 106114751733905) (lf 9372062967922403770396) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 9371909865326282195008) (lf 5839167571) (lf 5839167571)) (node (lf 16175177933) (lf 8191264170624869285896) (lf 16175177933) (lf 16175177933))) (node (node (lf 88521223397525) (lf 918833289358835764) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 9150593959243499175976) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769417) (lf 8486457149184428113996) (lf 66526963769417) (lf 66526963769417)) (node (lf 1085497268139327664) (lf 6272613642368306118676) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8560262115688654241824) (lf 4630585349)) (node (lf 1026919682631073924) (lf 1144031962157006934) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 963883583311200390) (lf 7896125296833490157620) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772459235) (lf 9371999954911015813216) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187979) (lf 3424599) (lf 8781560015069509140550) (lf 1187979)) (node (lf 15906250925) (lf 9371810766343270563868) (lf 15906250925) (lf 15906250925)) (node (lf 5436465227) (lf 7896161328929044070458) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642313) (lf 7453178234893030866952) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954862087049461892) (lf 9060286475) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1532083) (lf 7084387486198430908456) (lf 1532083) (lf 1532083)) (node (lf 117112149942421) (lf 8855491103254022799424) (lf 117112149942421) (lf 117112149942421)) (node (lf 110621361578709332567638062) (lf 7010429357724455305228) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6375596059) (lf 1116991672695062580) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866543) (lf 8412526040109193527340) (lf 140200551866543) (lf 140200551866543)) (node (lf 14966939803) (lf 8855464088253328293964) (lf 14966939803) (lf 14966939803)) (node (lf 2007253) (lf 8560172037099036901396) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1122439) (lf 3309873) (lf 8560199068592405823526) (lf 1122439)) (node (lf 26940786663433) (lf 1080992562758418538) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 8265105214304626065460) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241507) (lf 9150666050922397696102) (lf 15638241507) (lf 15638241507))) (node (node (lf 1140957193) (lf 3539301) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 8855355975473992138780) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 954868679756546112) (lf 16040714443) (lf 16040714443)) (node (lf 136905372803241) (lf 8560036922513145774088) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 188425) (lf 1116978478555529244) (lf 188425) (lf 188425)) (node (lf 11946737814) (lf 918826688061177896) (lf 11946737814) (lf 11946737814)) (node (lf 122610110882003) (lf 1053958868151468104) (lf 122610110882003) (lf 122610110882003)) (node (lf 140203773485231) (lf 7969687071156861091852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6509830173) (lf 1008911876090232843) (lf 6509830173) (lf 6509830173)) (node (lf 12953452704) (lf 1026915279751938092) (lf 12953452704) (lf 12953452704)) (node (lf 53332690001951) (lf 8855401042256591503444) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8191075027137100775446) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92368641532036) (lf 3244351) (lf 7969903260431649685546) (lf 92368641532036)) (node (lf 11879653513) (lf 9150341751067296202780) (lf 11879653513) (lf 11879653513)) (node (lf 12175328513094859710474) (lf 9150611980239078457396) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407277777123) (lf 1103509461987557396) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940553) (lf 3260783) (lf 14026940553) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 8486511165991677591580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553901350691461298487312) (lf 9150503900445091135552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 130307900334283) (lf 7674701293364533772296) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 10404224882845128286218) (lf 1053934681110429736) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1414164371814629418) (lf 8855355982071061905448) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287348821) (lf 1053967664244621384) (lf 53332287348821) (lf 53332287348821)) (node (lf 1657386792661942320) (lf 7674755338759085572108) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1008911880453079184) (lf 126452897726536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530236715075) (lf 9372062976718496792620) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202833862815) (lf 9150621005030519259220) (lf 140202833862815) (lf 140202833862815)) (node (lf 3350935) (lf 8191327228716233981974) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 7969714100451206758426) (lf 286725)) (node (lf 1400995) (lf 136348770959432) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 8412553066105004310580) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587295) (lf 9150666041026793046100) (lf 17114587295) (lf 17114587295))) (node (node (lf 614411) (lf 3473729) (lf 8560262121186212380714) (lf 614411)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 9371981916323250487348) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608413863) (lf 1103492971191943216) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 8486529180390187106332) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 8486457142587358347328) (lf 132506252353741) (lf 132506252353741)) (node (lf 129207851638955) (lf 8191237149027105013768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10537361555) (lf 1144006673389568040) (lf 10537361555) (lf 10537361555)) (node (lf 105015911211163) (lf 8412670153098246389800) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 1080990361923141704) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192074449) (lf 8781695091172493295628) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597575) (lf 3244315) (lf 7305703374689027883040) (lf 1597575)) (node (lf 12148088965) (lf 1026937272601968724) (lf 12148088965) (lf 12148088965)) (node (lf 56630151028807) (lf 918833285130944564) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958062240) (lf 9372062999808240975958) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 112711552966797) (lf 3342667) (lf 7674737351848366751806) (lf 112711552966797)) (node (lf 8633913991695749628042) (lf 9150422815860589019164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 1026922976333332538) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243913) (lf 8559955857719852957704) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5704687637) (lf 3539321) (lf 5704687637) (lf 5704687637)) (node (lf 8855301943827497320616) (lf 810740296735686696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 9150593972437638709312) (lf 14295916691) (lf 14295916691)) (node (lf 8855504637150434525356) (lf 8560226073697495678984) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87971467575444) (lf 1008905281637974068) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115691405487) (lf 9150611973642008690728) (lf 106115691405487) (lf 106115691405487)) (node (lf 136903762043093) (lf 8265105227498765598796) (lf 136903762043093) (lf 136903762043093)) (node (lf 679987) (lf 7969741118750436147220) (lf 679987) (lf 679987)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 7453277330577507614758) (lf 13221568645)) (node (lf 10847144907794660253702) (lf 1117015862219309152) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535120453701) (lf 8855355988668131672116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 8855473108646722584676) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 3318163) (lf 8560262136579375169606) (lf 1302667)) (node (lf 3288719403) (lf 1026906483658915868) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 8486511182484352008250) (lf 6375989323) (lf 6375989323)) (node (lf 108807751488355205487591464) (lf 7453205256490795139080) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5838725143) (lf 85770967253020) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 864783492264230952) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 9372062987713613070400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192090831) (lf 7969660049559096819724) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805829783) (lf 102263910105146) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 8412553061706957799468) (lf 1581121) (lf 1581121)) (node (lf 14094516378) (lf 9150621000632472748108) (lf 14094516378) (lf 14094516378)) (node (lf 8523800679) (lf 7674755343157132083220) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4899020805) (lf 3473717) (lf 7305703380186586021930) (lf 4899020805)) (node (lf 3288670217) (lf 1144046255808168048) (lf 3288670217) (lf 3288670217)) (node (lf 57730333810761) (lf 9150548929844295155764) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 1103463281693196296) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473609) (lf 3506535) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8486457122796149047324) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1053947873035092032) (lf 1712209) (lf 1712209)) (node (lf 1117024664621465768) (lf 7305676339897124077576) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 172041) (lf 810740301231980584) (lf 172041) (lf 172041)) (node (lf 8120705077) (lf 1035920280117641256) (lf 8120705077) (lf 8120705077)) (node (lf 119311441649815) (lf 1026938369496236104) (lf 119311441649815) (lf 119311441649815)) (node (lf 8855513644349823500462) (lf 7453232280287582666764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87046201075363972919820304) (lf 1080969472745799744) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 8634031084182186917932) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357932668928030) (lf 8634085149367948017748) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1720444884026638398) (lf 7453340372176197894166) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 7453340374375221149722) (lf 548875)) (node (lf 12013854883) (lf 1008918473160097799) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 9371783757939645825076) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 8486511197877514797142) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 3162439) (lf 8781541988576371720240) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 810733699665920028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246211) (lf 9150666023434607001652) (lf 15772246211) (lf 15772246211)) (node (lf 131407143297191) (lf 6272523563778688778248) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 9371972895929856196636) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670284) (lf 9371900858127027437632) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1062978719843958954) (lf 7674737322161552801800) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 6862900449933387776138) (lf 1080958477897957420) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155389082) (lf 9371900844932887904296) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120901719) (lf 1117021358502264904) (lf 8120901719) (lf 8120901719)) (node (lf 132507057856689) (lf 7674521155976508391444) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335443) (lf 3391773) (lf 7674755349754201849888) (lf 1335443)) (node (lf 15369412781) (lf 1144030862645379156) (lf 15369412781) (lf 15369412781)) (node (lf 98531217821732469624815622) (lf 1026919677798449204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 9371972933313251541088) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980775231620) (lf 3293521) (lf 7674737355146901635140) (lf 7527046286980775231620)) (node (lf 164929764409356) (lf 7896071240443822080028) (lf 164929764409356) (lf 164929764409356)) (node (lf 130305886822541) (lf 1116994970222919738) (lf 130305886822541) (lf 130305886822541)) (node (lf 57731273269289) (lf 7305586267904576503816) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827363070096) (lf 8264952085320225423400) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1728707) (lf 8855464081656258527296) (lf 1728707) (lf 1728707)) (node (lf 62129856929871) (lf 8781695088973470040072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302559) (lf 1035926879402246196) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9150638995239772962856) (lf 12953575583) (lf 12953575583)) (node (lf 123159866687700) (lf 8486511192379956658252) (lf 123159866687700) (lf 123159866687700)) (node (lf 2007219) (lf 7453277320681902964756) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1220741) (lf 3391789) (lf 7453367402570055188518) (lf 1220741)) (node (lf 127005338443943) (lf 1080989264223535204) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852103) (lf 8265096207105371308084) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 9150639028225121796196) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 3490145) (lf 8560262138778398425162) (lf 1433735)) (node (lf 3154468903) (lf 1116978477548503068) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 9150611983537613340730) (lf 7449862223) (lf 7449862223)) (node (lf 128108608659625) (lf 8560009900915381501960) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429708439) (lf 954848892238331932) (lf 14429708439) (lf 14429708439)) (node (lf 134152566751380) (lf 8265006128515753967656) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232641470487) (lf 1053954470104891464) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507192058031) (lf 7231799293808627335180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819095707) (lf 1116994971229945914) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 7896071249239915102252) (lf 4362477601) (lf 4362477601)) (node (lf 794653) (lf 9150666036628746534988) (lf 794653) (lf 794653)) (node (lf 1693419988264484952) (lf 8560262109091584475156) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 79791760605864921497911300) (lf 3277113) (lf 7453367404769078444074) (lf 79791760605864921497911300)) (node (lf 10920940892388331929608) (lf 7084306414808068325404) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485877828) (lf 8634085131775761973300) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029942616103) (lf 1103473178103300116) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436219409) (lf 3359083) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 9371900838335818137628) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 7822338327135587500096) (lf 53331750395977) (lf 53331750395977)) (node (lf 1630363545429098570) (lf 8560054936911655288840) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5972959241) (lf 92368305455144) (lf 5972959241) (lf 5972959241)) (node (lf 532521) (lf 1144006672785145896) (lf 532521) (lf 532521)) (node (lf 122609976533143) (lf 1026943867054456904) (lf 122609976533143) (lf 122609976533143)) (node (lf 1974385) (lf 7453340366678639755276) (lf 1974385) (lf 1974385))) (node (node (lf 106113677893777) (lf 116557292929096) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 9150548925446248644652) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 8486529211176512684116) (lf 15101321423) (lf 15101321423)) (node (lf 17114579134) (lf 7674737329858134196246) (lf 17114579134) (lf 17114579134))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 7674755346455666966554) (lf 1106053)) (node (lf 11611218083) (lf 1080976070084001868) (lf 11611218083) (lf 11611218083)) (node (lf 125908377182341) (lf 7896071253637961613364) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332689952801) (lf 8486529212276024311894) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 7969930285327948841008) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 8264952078723155656732) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 7822284280641524072506) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071984270166769830) (lf 5534689829625983565832) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 12013723795) (lf 3473779) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 9150638988642703196188) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 8634040102376557953088) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 15906726093) (lf 8781541966586139164680) (lf 15906726093) (lf 15906726093))) (node (node (lf 15944730714125) (lf 864790093830291508) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 8412724196293774934056) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426865737) (lf 1144050653250650184) (lf 66526426865737) (lf 66526426865737)) (node (lf 1085498367919587504) (lf 7453178241490100633620) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8191291205416773091360) (lf 1089541)) (node (lf 1026915284316078212) (lf 1026938372113596502) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 127007486173379) (lf 1116991671688036404) (lf 127007486173379) (lf 127007486173379)) (node (lf 6778806307) (lf 9371981940512506298464) (lf 6778806307) (lf 6778806307))) (node (node (lf 647199) (lf 3490133) (lf 8560226106682844512324) (lf 647199)) (node (lf 11611234445) (lf 8633941003393546321948) (lf 11611234445) (lf 11611234445)) (node (lf 1062962225558880396) (lf 8412634134196832010298) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66527500738633) (lf 8191029983444245594120) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 810733704834072708) (lf 3473791) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550840499) (lf 8855247895680004816936) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 8855473088855513284672) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438324303) (lf 6124985642184786214924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6375612447) (lf 1053941278180196404) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 810742495758942252) (lf 12819325103) (lf 12819325103)) (node (lf 136354476007636) (lf 9371954907919625748556) (lf 136354476007636) (lf 136354476007636)) (node (lf 134155586912434) (lf 7305793440084505690132) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 188423) (lf 3211569) (lf 7674755353052736733222) (lf 188423)) (node (lf 8486285992611741450374) (lf 1053968765970890854) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 8855392017465150701620) (lf 48933166964745) (lf 48933166964745)) (node (lf 195719848542276) (lf 9372063007504822370404) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1695919) (lf 3424613) (lf 8560289168072744091736) (lf 1695919)) (node (lf 7449468967) (lf 8412634117704157593628) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 9150666026733141884986) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803301) (lf 7305658325498614562824) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214780937) (lf 1053928083772227612) (lf 2214780937) (lf 2214780937)) (node (lf 12819161239) (lf 8855301938875533361192) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038939215151126) (lf 1008922871206674504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 131407411994831) (lf 6272586616372495335436) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14966841503) (lf 954868683179196480) (lf 14966841503) (lf 14966841503)) (node (lf 12953567408) (lf 9371810775139363586092) (lf 12953567408) (lf 12953567408)) (node (lf 1567305452520833052) (lf 8412679184486756958292) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 136905574121688) (lf 7453205264187376533526) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 756683911430455428) (lf 3473723) (lf 7674737340853250474026) (lf 756683911430455428)) (node (lf 97318121824393) (lf 7895963154052764991516) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 8486529193584326639668) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1103492969312894996) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 3539307) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 8855401011470265925660) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843385361) (lf 8486421113790339317824) (lf 62127843385361) (lf 62127843385361)) (node (lf 131407546245347) (lf 7231979435594699227144) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 32437673631771) (lf 1008898684836642856) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405189058732654632) (lf 8412634124301227360296) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 999917878962077846) (lf 1117015860944044104) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 62129454063665) (lf 7969885229540465754124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 864779649745649808) (lf 123154362794056) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 8634112148975479734316) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862871) (lf 9371972926716181774420) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195139) (lf 7969903249436533407766) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 8781587012478017601562) (lf 1597573)) (node (lf 15369412771) (lf 963886877550231636) (lf 15369412771) (lf 15369412771)) (node (lf 1026937276495052932) (lf 8633941016587685855284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025179297) (lf 9150621006130030886998) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112710479126669) (lf 3162443) (lf 8781695110963702595632) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 8855247889082935050268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 9150449853951027707962) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 7453151213295266594824) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 7822194198753371848744) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839151171) (lf 8412724209487914467392) (lf 5839151171) (lf 5839151171)) (node (lf 16175177901) (lf 8560199052099731406856) (lf 16175177901) (lf 16175177901))) (node (node (lf 88521223397517) (lf 954862086109429812) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251527134608856825886) (lf 9371954888128416448552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510288969) (lf 8634031101774372962380) (lf 6510288969) (lf 6510288969)) (node (lf 974947) (lf 7453205263087864905748) (lf 974947) (lf 974947)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 8781695102167609573408) (lf 4630618117)) (node (lf 1368103) (lf 1026943869403299936) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 8265060178308352278580) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789635) (lf 9150666047623862812768) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 3473751) (lf 7969930297422576746566) (lf 1187975)) (node (lf 130304007577741) (lf 918820090991411228) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642281) (lf 7674539163777948139528) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822230220957683957892) (lf 136348770959367) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 7822257249148155150376) (lf 1466531) (lf 1466531)) (node (lf 119311307415701) (lf 9150639008433912496192) (lf 119311307415701) (lf 119311307415701)) (node (lf 110621361578709332299202606) (lf 7231790286609372577804) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 4228112407) (lf 1116991672963498036) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866527) (lf 8633886968994110799916) (lf 140200551866527) (lf 140200551866527)) (node (lf 14161633435) (lf 9150611993433217990732) (lf 14161633435) (lf 14161633435)) (node (lf 2007221) (lf 7674737328758622568468) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1237127) (lf 3326257) (lf 8781559997477323096102) (lf 1237127)) (node (lf 57727649128487) (lf 1117021359509012586) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 8412679166894570913844) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676963) (lf 9372063008604333998182) (lf 15906676963) (lf 15906676963))) (node (node (lf 2214731789) (lf 3359079) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 9150503880653881835548) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 963875879145504832) (lf 14966972615) (lf 14966972615)) (node (lf 1117024664621465828) (lf 8781397851398063046664) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5972877321) (lf 1116978478823964700) (lf 5972877321) (lf 5972877321)) (node (lf 12752044182) (lf 954855485617012776) (lf 12752044182) (lf 12752044182)) (node (lf 119311441748167) (lf 1080980466318344264) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773452495) (lf 6272613637970259607564) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 53328528777233) (lf 1008911878976176192) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 1116987273641525292) (lf 1597507) (lf 1597507)) (node (lf 69825498701903) (lf 9150548947436481200212) (lf 69825498701903) (lf 69825498701903)) (node (lf 69826438225983) (lf 8560009908611962896406) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1138699) (lf 3277119) (lf 8191264189316566958122) (lf 1138699)) (node (lf 15637815465) (lf 6641602571436743295004) (lf 15637815465) (lf 15637815465)) (node (lf 12175328513094792527882) (lf 9371972909123995729972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108608643271) (lf 1103492969715548186) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 8634085118581622439964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298454544) (lf 9371864829330008408128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 130307900137643) (lf 7305793433487435923464) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10404224882845061103626) (lf 1080956277062172679) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814629402) (lf 9150503887250951602216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106603593) (lf 1080989262411497544) (lf 48934106603593) (lf 48934106603593)) (node (lf 1657386792259289136) (lf 7969903243938975268876) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1008911880453062800) (lf 126453166161992) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412161093) (lf 7084387492795500675124) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 9371981933915436531796) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 8560262110191096102934) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 7453232287984164061210) (lf 548869)) (node (lf 1466531) (lf 139647037456456) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 8486340042399976734772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699579599) (lf 9372026969911710318676) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1155211) (lf 3522881) (lf 8781695107665167712298) (lf 1155211)) (node (lf 58827026571307) (lf 9150359765465805717532) (lf 58827026571307) (lf 58827026571307)) (node (lf 15772262603) (lf 8855491096656953032756) (lf 15772262603) (lf 15772262603)) (node (lf 131407143526599) (lf 1103500669115629636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 8634103132980131954716) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 8634031095177303195712) (lf 123709085556881) (lf 123709085556881)) (node (lf 1071986469458690250) (lf 8560172030501967134728) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12550643867) (lf 1144006673658003496) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 8486457129393218813992) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288983) (lf 1117019159478976584) (lf 6510288983) (lf 6510288983)) (node (lf 132507192074417) (lf 5903633724897170210836) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1204363) (lf 3277083) (lf 7453277327278972731424) (lf 1204363)) (node (lf 15369412777) (lf 1053958870097805396) (lf 15369412777) (lf 15369412777)) (node (lf 56630687899719) (lf 954862082686779444) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709957996704) (lf 8486529217773582450784) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 6346382602072256233604) (lf 3178833) (lf 7674755366246876266558) (lf 6346382602072256233604)) (node (lf 1417261) (lf 864776895194464284) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1035930175722291258) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243881) (lf 5903633718300100444168) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855234388183685070992) (lf 7527082322370501181480) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761491) (lf 9371954901322555981888) (lf 1761491) (lf 1761491)) (node (lf 1957999) (lf 8781587002582412951560) (lf 1957999) (lf 1957999))) (node (node (lf 87971467575436) (lf 1008905279020367883) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691405471) (lf 9371972902526925963304) (lf 106115691405471) (lf 106115691405471)) (node (lf 136904298930391) (lf 8855401037858544992332) (lf 136904298930391) (lf 136904298930391)) (node (lf 1666396739890462770) (lf 8560036929110215540756) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 8560081975002093977638) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1144037459715145824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 9150503893848021368884) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442819) (lf 9150621013826612281444) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 3342687) (lf 8781623065464292442182) (lf 1433739)) (node (lf 3288719399) (lf 1035913683047874588) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 9150593969139103825978) (lf 7449731147) (lf 7449731147)) (node (lf 108807751488355205353373736) (lf 7674566185375712411656) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10256777031044682629126) (lf 85771235688476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187605) (lf 7527136365566029725736) (lf 3557187605) (lf 3557187605)) (node (lf 1098997070629994644) (lf 954875276826345544) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132507192090799) (lf 8191020978444014092300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12819112095) (lf 963872583899070522) (lf 12819112095) (lf 12819112095)) (node (lf 4362592305) (lf 9150422824656682041388) (lf 4362592305) (lf 4362592305)) (node (lf 122059885199514) (lf 9371981929517390020684) (lf 122059885199514) (lf 122059885199514)) (node (lf 8523800663) (lf 7969903248337021779988) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2751602697) (lf 3178809) (lf 7453277332776530870314) (lf 2751602697)) (node (lf 7046832169) (lf 1144050653854679160) (lf 7046832169) (lf 7046832169)) (node (lf 48933703852041) (lf 9371909858729212428340) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041039229124) (lf 1103492968507588616) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5435957257) (lf 3228009) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 8634031075386093895708) (lf 12819226791) (lf 12819226791)) (node (lf 44535523156041) (lf 1080969471201968192) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117024664621449384) (lf 7453250292487068925960) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5972860937) (lf 864783496492089384) (lf 5972860937) (lf 5972860937)) (node (lf 434217) (lf 1053934678895558696) (lf 434217) (lf 434217)) (node (lf 122609976631495) (lf 1035945568885194824) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762365821102) (lf 7231889365801174908940) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 106113677910173) (lf 1116998269764829248) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 9150539918246993887276) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 8855446078252865290324) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140203773386943) (lf 7305793441184017317910) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 7674728324857902694426) (lf 286739)) (node (lf 15235080355) (lf 1008918473160097803) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 864790089333997620) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338129) (lf 8855446079352376918102) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3211591) (lf 7969903263730184568880) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 7527082315773431414812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 9372026952319524274228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071984270166999238) (lf 7231754255613330292744) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766697) (lf 8634112140179386712092) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322190992) (lf 8265105220901695832128) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1071985919098699946) (lf 7969885227341442498568) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1286173) (lf 1116987274916986924) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 8265105207707556298792) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332425) (lf 1144042956669141064) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507057660081) (lf 7969669061156398088212) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 3277089) (lf 7969903254934091546656) (lf 1597587)) (node (lf 15369412741) (lf 1008923970718318599) (lf 15369412741) (lf 15369412741)) (node (lf 98531217821735768226848774) (lf 1035926877187407924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 8634112177562782056544) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 3342673) (lf 7969885260326791331908) (lf 253969)) (node (lf 164929965760524) (lf 8265006121918684200988) (lf 164929965760524) (lf 164929965760524)) (node (lf 1062963875027697860) (lf 1144016568389795898) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528037642341) (lf 7453160220494521352200) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 8412526037910170271784) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 9150611986836148224064) (lf 1728659) (lf 1728659)) (node (lf 69826572574823) (lf 5534689831825006821388) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214846491) (lf 1053941275965161479) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 9150666016837537234984) (lf 17114341567) (lf 17114341567)) (node (lf 1117015867454570708) (lf 8634085144969901506636) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1859795) (lf 7969786154746709934100) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13221666949) (lf 3440941) (lf 7674728331454972461094) (lf 13221666949)) (node (lf 15503532199) (lf 1117018060974129252) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874311) (lf 8412670159695316156468) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603338648727339076) (lf 9371999957110039068772) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1695879) (lf 3514795) (lf 8560262142076933308496) (lf 1695879)) (node (lf 4228243499) (lf 7822338307344378200092) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 9371972912422530613306) (lf 14027448523) (lf 14027448523)) (node (lf 136905372803303) (lf 6272640657369000624136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 963857191810515078) (lf 1008892087498440732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819259559) (lf 8412580081105698816040) (lf 12819259559) (lf 12819259559)) (node (lf 47834326425623) (lf 1080976068271767624) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203907735759) (lf 7305586270103599759372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14966579355) (lf 1116994971498381370) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047604256) (lf 8265006130714777223212) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 696397) (lf 9372026965513663807564) (lf 696397) (lf 696397)) (node (lf 136905574121688) (lf 8781623037976501747732) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 92918464454789) (lf 3359035) (lf 7674728333653995716650) (lf 92918464454789)) (node (lf 11879653543) (lf 756690504137375772) (lf 11879653543) (lf 11879653543)) (node (lf 99135754527523827993837576) (lf 8855446060660679245876) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273252903) (lf 1103475377126588436) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 3391851) (lf 9731940489) (lf 9731940489)) (node (lf 62125695688749) (lf 8265105201110486532124) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 7896125303430559924288) (lf 62127843418185) (lf 62127843418185)) (node (lf 1630363545429098538) (lf 8781415865796572561416) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 729121) (lf 954855489308098600) (lf 729121) (lf 729121)) (node (lf 8120705065) (lf 7822338313941447966760) (lf 8120705065) (lf 8120705065)) (node (lf 999917878962176198) (lf 1035951066443415624) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 62129856913489) (lf 7453367388276404027404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123705863938193) (lf 116557561364552) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 9150593961442522431532) (lf 14161600707) (lf 14161600707)) (node (lf 17114603743) (lf 8634103163766457532500) (lf 17114603743) (lf 17114603743)) (node (lf 140203706269886) (lf 7969885235038023893014) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 7969903251635556663322) (lf 1138821)) (node (lf 12148088995) (lf 1117004866834595916) (lf 12148088995) (lf 12148088995)) (node (lf 1026937276964839618) (lf 8265006135112823734324) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 53332287299617) (lf 8855464093750886432854) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 8781587024572645507120) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8412526031313100505116) (lf 102815948431523) (lf 102815948431523)) (node (lf 5167996997) (lf 7896071256936496496698) (lf 5167996997) (lf 5167996997)) (node (lf 1071983720075411622) (lf 5903624711100845686792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 9150666010240467468316) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653840) (lf 8855401031261475225664) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 15906726061) (lf 7674755336560062316552) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143888187405) (lf 98965106786356) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956063) (lf 8634085125178692206632) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385289) (lf 8265096220299510841420) (lf 5973385289) (lf 5973385289)) (node (lf 1085498367919390896) (lf 7969687075554907602964) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 872488965) (lf 3260711) (lf 8781587015776552484896) (lf 872488965)) (node (lf 1026919682362589316) (lf 1080981567373705302) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 127008023044291) (lf 1144013269854912564) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181492323) (lf 8855491120846208843872) (lf 7181492323) (lf 7181492323))) (node (node (lf 647215) (lf 3359063) (lf 8560262135479863541828) (lf 647215)) (node (lf 15906218155) (lf 8855301932278463594524) (lf 15906218155) (lf 15906218155)) (node (lf 1062963875027648652) (lf 9150503897146556252218) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66527500738601) (lf 8559964864919107715080) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954848892909928580) (lf 3506559) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148170915) (lf 9150395800859894513704) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 9150620994035402981440) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361578709332567834670) (lf 6272559594774731063308) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 2080595991) (lf 1080962875676033076) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 7527082324569524437036) (lf 12819325087) (lf 12819325087)) (node (lf 14967005387) (lf 8486529206778466173004) (lf 14967005387) (lf 14967005387)) (node (lf 2040053) (lf 7453367392674450538516) (lf 2040053) (lf 2040053)))) (node (node (node (lf 319495) (lf 3244337) (lf 7969903258232626429990) (lf 319495)) (node (lf 1384489) (lf 1117019160485757030) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 9150539922645040398388) (lf 57729259986953) (lf 57729259986953)) (node (lf 195720049893444) (lf 8855491124144743727206) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 7600842271574581133446) (lf 3457381) (lf 8781695132953935151192) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 8486421093999130017820) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 9372062984415078187066) (lf 13893198023) (lf 13893198023)) (node (lf 132506789388457) (lf 7453232278088559411208) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 270359) (lf 1053928084040663068) (lf 270359) (lf 270359)) (node (lf 12752142502) (lf 9150449844055423057960) (lf 12752142502) (lf 12752142502)) (node (lf 103367511405016791359471638) (lf 1026937269984591944) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 131407411994799) (lf 7305604284502109274124) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1318945) (lf 1008911876090232839) (lf 1318945) (lf 1318945)) (node (lf 12953567392) (lf 954857684640268332) (lf 12953567392) (lf 12953567392)) (node (lf 1826911) (lf 8486466160781729382484) (lf 1826911) (lf 1826911)) (node (lf 2007277) (lf 7674566193072293806102) (lf 2007277) (lf 2007277)))) (node (node (node (lf 92368171745412) (lf 3522875) (lf 8781541985277836836906) (lf 92368171745412)) (node (lf 128104984289447) (lf 8264898035527627112476) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175202411205714526218) (lf 8634103146174271488052) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108203214755541699262988326) (lf 1103496267847827476) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715081) (lf 3162479) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 9150548916650155622428) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 8633995066380284166208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407546245323) (lf 7305766411889671651336) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 85231410240267290920763402) (lf 1026913083346157608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 8486421100596199784488) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 1144037459110920264) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1657386792662138960) (lf 8191246158425383026700) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1008894837821505680) (lf 123154631229512) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 9150620983040286703660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 8634112170965712289876) (lf 123710025162911) (lf 123710025162911)) (node (lf 3252619) (lf 8191264178321450680342) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 6494001599448057430048) (lf 1138823)) (node (lf 12148121769) (lf 1008922873824018516) (lf 12148121769) (lf 12148121769)) (node (lf 8412670172895966150788) (lf 8855301945472603127860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025113761) (lf 9371981935014948159574) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552868493) (lf 3195211) (lf 7305793463174249873470) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 9150395794262824747036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167947789) (lf 918836583665827898) (lf 5167947789) (lf 5167947789)) (node (lf 57731273498697) (lf 7674512142180183867400) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 8264916056523206393896) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 8486511185782886891584) (lf 14430150867) (lf 14430150867)) (node (lf 15906676941) (lf 8781559980984648679432) (lf 15906676941) (lf 15906676941))) (node (node (lf 86322065875085) (lf 954862086377865268) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923834398) (lf 8486529186987256873000) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8120967257) (lf 8855392030659290234956) (lf 8120967257) (lf 8120967257)) (node (lf 974899) (lf 7969714097152671875092) (lf 974899) (lf 974899)))) (node (node (node (lf 9463472261) (lf 3522857) (lf 7453250308979743342630) (lf 9463472261)) (node (lf 10846892702916925472774) (lf 1035951068658057312) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035945575395639430) (lf 8412634130898297126964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369789603) (lf 9372026976508780085344) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 3490135) (lf 8191291226307494019142) (lf 1302673)) (node (lf 15906218125) (lf 954848888547246108) (lf 15906218125) (lf 15906218125)) (node (lf 6376005711) (lf 8265105217603160948794) (lf 6376005711) (lf 6376005711)) (node (lf 62129453998121) (lf 6493974564656153624584) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954862087519248516) (lf 756690508633669660) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466515) (lf 8264979106917989695528) (lf 1466515) (lf 1466515)) (node (lf 1098997070630109380) (lf 9371999937318829768768) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 110621361574202983892762670) (lf 7305577262904345001996) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6375596055) (lf 1144013270459334708) (lf 6375596055) (lf 6375596055)) (node (lf 17114325167) (lf 9150395803058917769260) (lf 17114325167) (lf 17114325167)) (node (lf 14899888330) (lf 9371972922318135263308) (lf 14899888330) (lf 14899888330)) (node (lf 8523817079) (lf 7969885233938512265236) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1368199) (lf 3375413) (lf 8781587019075087368230) (lf 1368199)) (node (lf 2751782921) (lf 1117021359777448042) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 8486466143189543338036) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307766132933) (lf 9150666053121420951658) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473613) (lf 3408231) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 9371864809538799108124) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1008911876090298432) (lf 16040714439) (lf 16040714439)) (node (lf 9150666052579048063144) (lf 6494019600652427411464) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 729111) (lf 1144000076588236828) (lf 729111) (lf 729111)) (node (lf 104465551376534) (lf 963862685005971496) (lf 104465551376534) (lf 104465551376534)) (node (lf 119311441748119) (lf 1117009263874179144) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773452463) (lf 7305631306099873546252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4362346513) (lf 1026926277217255488) (lf 4362346513) (lf 4362346513)) (node (lf 4765294659) (lf 8412634126500250615852) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701855) (lf 9371909876321398472788) (lf 69825498701855) (lf 69825498701855)) (node (lf 1720444884563640414) (lf 7453232285785140805654) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 106507) (lf 3309887) (lf 8560199070791429079082) (lf 106507)) (node (lf 15637749897) (lf 7084324429206577840156) (lf 15637749897) (lf 15637749897)) (node (lf 13893214411) (lf 8634112153373526245428) (lf 13893214411) (lf 13893214411)) (node (lf 128108608643239) (lf 1103492970520854566) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027071633) (lf 3309935) (lf 14027071633) (lf 14027071633)) (node (lf 91882494649641645491159056) (lf 8855446047466539712540) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085573325) (lf 7896161332227578953792) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411962059) (lf 7453367386077380771848) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 102815008792731) (lf 1080956277062172683) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 9371864816135868874792) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882133) (lf 1117018059967332424) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192107241) (lf 8191264172823892541452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1335331) (lf 128652189450312) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 837768491569725492) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587351) (lf 8855491114249139077204) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 8781695096670051434518) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p41948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46047d1525d8c42145292dc1c90c3a07da221c061088549660be91f5a3ea0a4292bc60b24ab149c2e251f5a3ea209a929c0ff0a2121fe462887ea4130b4c02b81b9241221ec8c3524f84b2493a928c3c720cd0e8616981b906f2461c1d0887b906a245c43d524f84be3bc2452c881114949360868032a213010c884524b838a035a924c203046947468e88290a48f0b943b5424780ae091a87dc6a52289205e02190fa8173205c05c52458202134406b52438202490626980d680eb0a0403a523f807e445203dc045050201ea91ec77309f148ee07a81aaa47322343ff47fb80a602143fd921aa43f014c90f5237831e07d28f7c05f23dd244e339891311bd48d61f19216a347468c05c5233859a461a918c88f113f24a444f522f81160b6406b481180a602e440889270ffe01b4002918886330c6406b522d81fa07da915c7dd0bd148a62b1835aa44f017c16d80d6a44b117427b52238e52363a910c037012d487e12d82ff225a461a90dc4bb00a60f8c90d521d80a6486e228842aa42b0394264866f2429205640a80b8a433229c27c5193a32602e240ac815238e01b240dc81b0171485e375847ca42b09a422b87f780a61fda909c5cd0bc9484640880b8a41f02e44088927241b214c905c3cd05fd46268c48240922724ac48987a6a4130de41cd520787960bfa902c61509f9468e8d18244a4071f741cf487d91fa21f2900c2b923331e4419347f5854e0c8a009c013017246643fa51ff918a21228fec2df0ed547ee02e81d30ac6053a414c1b9010220a2445c9171115225e440889690530e6c0bb887f118a20a2409c813017147e616f8792a3ef0b741e14871925621c28fac8fd108d47ce42488c5101d47c607982b9064547be3428440a3db021c07982b9237947ae2ca8c308ff31fe445751e9a3d2314c0918a9aa3d304840928ae6a3cf0e4c1eb491d923e247240cc8190171479645f88cf126d22c649588b0a2570cc41be4841908244ac17d51e384960d5a8f0c1f107b1477e3e385d90fc547763e387e2a3b746041ed51d9807e03bc889518181e24602496c92f125a45ba8ebc04300ed475626a80d6a3a7010403b51d18172466442151cf924e210289bc043226d47360ea80d6a39708043388246a393245c41a51c7922e200240ec055017220740a3486f925e21ba8e2c0ff238718840fd51ad908646b417e480b9252202a8e0d18305f946fe87488d0a32b1e9c8ca88d0a37b012405351b58106015c10091b5051a20cc8ddc9291085468e8d18834a34307c41ed483980ae46d23fdc8970ff302e43fd881a8fe720c441c87f30ff21ffc44a91a09123205405c47f78172204440a87f30fee1ffc44891a1a34201b28dcc917112146de41c88c5112946d6100824080e7016c03951b387c6154421851b180824452883c043220d46be04982fb101646b64948854a357010407b807aa35302348d3c4cf01ad469607483cd2309207640e91a3922e205242dc7f910b54686003842aa303021c0d09180a33f23f44135197a32e20c28cec3cd05f5466e493883080e3016c03848239252208a446c927111946664948812a327464c40c481f903e23f441b5197924e1ffa8cac92f122108ee045823a80e700fc0395193847e46463fc8838a31f07c4313518d85ce0d6a8c5c93111df24ac4775189907202e43fc881884770b8c15042338466006c11d5187840208fa8c2c2fb230702e442989271021460602380a6a287450c3f0407780b601da8bfc05f05ce080c12a4909926a1de43fec7fd121145f63df87e121d743ac3e6517b803a00c4118517989ca12ba8bbc3e521fe10f426e86228fa71d243f5420f8f7616943e9420d841a083c3da51758f761f628b9c09d096d45c63e086a90f9945be3df87e290c324ac43051698f7a45a28b6c7c9084e154a8b5c55902b611c28b4c3330699459e0ea83c301aa182a3e7c7b70f9d45961038032a2c7012411a51618e5e109c861515f8a121e5a8aec7b70d9e1f423e7c6cf0f9d456e0f8862a916f24bc45b5159a2a61ed2431c91f10c5455e190830d01ad45563bf87d8a2a700b4017864aa2a302740f781a6a29f084c172829ea29b1ea43ec514b85c60a728a4c2e1053d451e38a8487095d45163ef91438eee145e496892f1205143628680c30a2d45063dc853ea27f00640178418a27b0e2c1c7913b81160814171829ea27315b42b3811ca26f016c13f8076a26b0d2c0878134a26744cc790844f1e1d44ce8938f2508a63c32898c135005a08da897c2fd225b20c4895c92710a544a606180d303ed449e232844d1e25449644988fd103d448e21e91218cfa1ed288fc0c9019e00ca103c20704121ed288ec06109ae10ea88dc7930f360b7c88cc4e101ad445e3d78570a22b03dc889c05b00e507f6085813683f307f405f81f88fab1edc3ea51118f6e1f4a887c61f221b134c28a510b8fa61b9a884c05b01f209ec03a510780b609fc03a510581fa0ca2881c88d124e229a880c2df0ed143fe26890fd80c20f9421e50fb80b603ec03950f989a210ea87bc22f043a00ca87ac7ab0fb143ce105829ca1e3246c469c92b11a543be3d590ed8e461f62875c91921d324bc49650e78a46149401950e585ee1df2871c58309da436a870d0e10b0a162466f50e199ba166c68750df85ee0aaa86ec4ef09e636ca86dc42708d9) (q (ReplayFast.packedGroup 6 0x7d40fd818f012620348e3806d02e2056c82b8fdf0c42042c0a790550aca11448284097806e014c06f82a9058a020c17d91af10ae2154429818f238e202c8dd806d012e0a3c0b8815b02ea415c7ef88cf021607f40a784e70b46415407f81f69253099476b482f87d60fa43da482580920afc25680aa82f705ec7d1923f09d7059476b41e5837612fc448417b9cfe21e20b0c5f50fd100e601c816103ca422480590671ed60b3c1bc81b904020a44423919f09d6409c0c9817a89d7422410084eb1f5a0b3c1bc8291108a472411f82572356493a275c195237907960b08039240e2094834902306ba07940b58ee683cb3da481190090326037c0dc808100860794275819304b20b1c00781b9048a20cc411817889d719a40b7907b226e41fc336866f210241cc26f892883cb09641e582c700ae08fc41b91912336444c417881910a603ec0f284eb2261481e01c82590072209480481611ed2037c83481b901020b1c02b92611dce00dc9289225106646448cd880b100a2064429806d09720bfc908817109d2025483d90790922481c915c0ff0a1d48968348f691dce494401b80df1d020b1c11f81ff242246bc15381651f5201341ab834b046208e414192218cc21f62908c18f032a48447d4521f8086444a412c039058e058410088251eb24876154921d0519209610082c7104a487642291c904b208fa90ad1c924652096148828d06f20aa47b64161807247640b09089104a402a0b0d1d902c23b9c90a921782d6408a90ace8110f205947d452078c3a188483e84bf20f124a62b2844090f3011c49441618072476490381611df205ac814416184020b1c0b0825b1d8a3aec1e5837924ce177614891bb10f105861008083058e015c9198833106e46448dd882f10fa0a441bc8ebb200603940b083cb02aa06cc7ca839f1fa220640859211031e07940b685dd202e47ec80c5211a26a0d5a903c201058e481c77c825b246620cc8dd828d054e46047d9c1651f65481e9278201058e48cc41991bb05220a341bc82a71d764604902c1651f2913ae2759078a37b041c8d94039a00e412481f904506f20b3c01c8f6505520a3c423887d078e499a01cd049207e41148ec8ed7007205460b590208073401c0a88fdf038a06e41bc91bd007206847d14039a00e0de40dc81511fbe071401c91bd81e20b3c0fa91bd078a461e423887d073500e6803810701e205447ef81c503720b3c1bc818f105200e48c3814e90830b1442051af80fe46ba8c4c0572311468e02b91a2a247018489151f58082444a8e5c2c724291fee26187faa36b0b1c90f47f380b21fca8d9c2cf23e90e8602b83a0a2ef039c9125133897e4812898c2c9240d449e0429216925f021491a492b899a48aa493c0592395247e26291b2922f01848bb49158d3244ca488c04d226101d60308074921701849224901897a487247fc07f244123f616691b491ef119c893406d80a601b211fc057047d025e03f8096851b020c1464179810205e20bec08102f910b602c842c88570164215409380fe024a23cc08508f110a602c842888630164218442f80b210ba0bdc08102f5090e02b82428483015c120424580ae09120a3c055028d11de042847688f7021423d409580fe0252148c083052111f6042847c851f020c14748e1923e238245dc91f1175226648f8898907b247c41e48d5923e2352426c92b109920b6495882c91cf245c473486b922e21aa467c9272421227649388f69113249c44e48879112221a43bc88910ed21464448850907f222441f48cd919e233245fc8cf117d22d646788b49137233c44d48f3921623ca471c90b11c5235e48588d6918324bc46048ed925e23b246ec92f11b92206440890091d7220447548c79102231a457c881115d231646288fe91d3231447448c391fa230a436c8fd10d920be47e882e8f4f24543d348c192221e9a2eac8c10ba9499e1bc81b9059e0e6a932c2e30e860ea4152523380ae48ca077c0ef007e01c28f7c4d123dd453e045914ea293022c8a4514b8116452a89ac04d226943e603090f8a21f03fc88740ad810e02b2055c0870155123e046848e84ab017c12a42a581160a9214ec08b05390a7e045829e8543022c15050f3811643ca151c08b054515063dd8540887b018421e407980b601e2054c0870151029e04380a6829f01740a746678f72199a2a3c7bb0a8d150e3dd85428a7f1eec29f45458f7615121a6c7bd06991f463db87d0831b02240c6443f80c210fa220c061088110ee030843aa23b0fb488e526381f6441a88ac045222924a60d08928a46f0bac8ea484190820a328c3c1170b8920d638f87d8904b419c040837905a6080441248318c8e00ca413c7150fb120961488845122e20d402b924f230d200631d870c82ef015c0e090190ada158c808901708aa01b43ff89271062461a0b3c4ab0fb100e601c80e500a6071404183c503ea07ec0c78177104a209c48b88fd1002211c14782f300da059c82b85650c4241442289054925303c404380a921da029a424c849032606447a048499ec206547ce4843851a210c4248929118a215440782fb01260f1491b51f5810606e41bc91f502ed49860219114a4bf0084017843ca4b3020492c51bd8106021c14782a72379054608481b906f2020c164817d0106209c47e8847051e05540a882a72042) (ReplayFast.packedGroup 6 0x3e48fa5197a32e0902950c25f21014a7e4178418a46b134421e52078082481a908c51f0a7d480615e921091f323e406e80eb1ef523e67b080e12059211612b826124023c72058c0b30162036442288f9051a0a9c194876d0f1248d2940c5f924661fa4419874f23764a04194529d834247b2840c201210146f677c91bd1d394a6e1008ef921030de48408290a5331d3c3f4529789be10f294ac4dd08854a4e3c687d8a52301740e880d6a3e3095c8f8528f8bea1fb2939c7150e19406e26684bf20361e2480a4737859a41143ed87e71e3e19b439b927310714a367338e84a5171db439c5289a5020c8a943c63b0ccd4a163a1870aa5070b34100808300ae464a940c2a7051949fe8848ebaa4fb0b7c3c38326a4f7095c0385279851a21148e4927784ae48ca925c05d2495461e8c38290a49f1e3c3ec51cb8646424e15d87d8a123003c0be508f878a499a742c3d105ba03cc02482b91d09422e1e881c703e9419e7d19181057a1f62822c3c3204f0cec1c743a7874e035a805c2dd03aa490a7bfc1d51efd3f8e3b487671f5b19043864f6b8e8a035a778c549029d3a16055832910ab1c6c3ec4093a21200e601c8093208a402c8338e8500ae0b3404090931de2493c0b5817102b60594813908f1fc63eb40e3887902163dac8fd814f01b648cc8488565232206ec42a908aa127472c84980d9243d424e8229067040202041669261204e06bc0b1816f02ae3eb48478fe3021647ec0e8814f212244dc2b29093211619bc2649188a4e7220441d523783a2017491b51cb84ae475a811c6690879025e0a7802f0875024e01c809700ae0b1c0498e812012020412c92731dce03940b5817102b60594811907b1fc23ea40e3887902163da41a8814f23f600dc2af856520fa1ed483981bb0992472c467907f0ffe01b4225906d009a196c29e9275905e1072939c259201202041639261204603a40d7816302de055c7d4907b1fc2042c0e8814f23f6159483e90730992468c337913720fd49be1208011085549b6270926ca43b0f9421d51d986a21ed288cc2c70cda1dc439c4f7f85d64462420c4dd10813dce8db842e857f19043494093812e0804163921d012e0afc7ac82591ee6024c0b591d91d753dce73e80f110f23e540b280731d7521062b68440857f020c04b82c700ae00e415f80e9035e49bc12c816f02ae058c7be8f511e820744085814f23f615947bf923310823dca937c2bf012e00e48ec816b24dd49c626e843aa4df06bc0748083058e015c12c816f02ae058c78c8eaf1d3a0744085814f23f6159478d923310823c2a936c7e7101d05ee01b80db02f549ae198837aa4a31db43704097a00e025c81f523f8ada10ea90cc78b0fb1473e1f28561087545de018841aa113233c40d87ff112e4222049c093200544be1038234a11301b40038428a0431edc3ec4929858e19b43b8912f048123fe2a881469087233c90c480f85d61da2404c127042e00ca15fc09704b2024a0b3c3e50885024e04b82c50072059c0728e75057e059c04b884301fe039410082c50126408440482a9006e0a34844884523fe471c407806d09de23fa404c057010605c40ad8f7d1ea2042c8fd92331efe07968e481e48127080416290310552024c8e7828c81271ffc40480e5055200dc47f8093211201b40ca84ef1f89210e15f8167012e00e48bb81c701ca080402b82c50106210c0b8815b1efa3d44085814f23f648cc2b28f7f232224a47b951ab8ad6448a8bbc039038e0afc0b38097040240c4421c0e5058a020c1548037108540c60b28f40857f059c0728097058a00e415f8e75810605947ce805702e2056c8178fd503a2042c0a791fb0aca40c4919902b114f06ec420d19110a90afe0b380e5012e08040418039038e03c48d58165057d12ae1038238857f03c40e380e500ae0b140418e7502e23f1c02484ab03f61834310861d1f8a3f243ec81bb097e0afc41288cf01563edc453849122ed12ae73a804901e203941008083078a21043ec82a7104a02ac7db84ab00763f1422e806d232e48ca912d1c700d947ce8cd823e82cf025c10082c502ce47ca810c201058a40847bd416782ce47647625081a42a21120b3c0f102ce03b491f8e671e2e012491287d882cf03c401c8087012e48fc73388791d3a012484082a70156054c757816700ba12440e38057058a020c78b9233107646448cd88af10a649ac78f877309820bfc92884faa4d70bac06b84b909c22064934c1bb1e35494630683c503f549161ef842aa46b1cec78f5225857e484625580aaa40f036488951f3a3e640847b051f384020b149308e9120430aa481051af85d646b626f80d6a35746040d082a710820f140fa5089858a46b4146508184020b14810c28d108a472411f492983762156264881889cf00b408a834d0471025e04b892904ce44dc82d4097812e4084273816b1dad20361f2841a89d70f9420e44e7812e408407491d91eca064c1e682a9058a020c8d7800510810a3e38b82c082f7024c8f9828c812f00e40bd80971252095c0bac0f700f1025e04b8fa324c213aa04bcf6523623b5c01b804d01be0aa40e38e7f012e0f140ba80bb017a03fc82a815b1fbe042c0a7828f031e024c40691c700da05c422890570aca4142147c10b009a44d40fc81fd0a3e168c10387b50a7e0fac0194175806e))) (q (ReplayFast.packedGroup 6 0x7ea058cf19206207140588fb30e6e211c8e140b1810e071402e82dd07a248dc80587e9208901ce7bd929d1f9100fe04980d9007e02c475d900301ba01cc7ac40b1807e024c05980af01b2054401c80b101c203bc762905701ba078416e81571d222114757808700ba042c0e8900b029e3c6c2a492330bc620da077d207012503868849054816300fc049803901624a8c76280eb1e2d02c647c80d900e6415201fc03f016246c475d40b1807e024c06c8151040200e42ee82dd07a2071c82287db01c246c473380b10fb247243c792770655038604980d90072054401f85dd038e0f440fa81a123623a440708f16807f00e493f809301b2054401c803f1cea05dc0e28e7d07a207d40d480ef200e3a7273ac6211cfa0f440e381fa807f024c0a88039007e39fc0708e751df2399c7428e909df3071406c83d103ea06a4077c1c507a207ec16e9045059a080404380ef2522095c9404e75807239f40a8403f812600fc07581571fe500fe04980d9007e39d48fa8ec49ceb00fc73a809301b2054416682010072177416e83d1038e07ec822861d06b61fa43d687d90f063f9201fce75007e3f540a98f9c807f024c06c8151007239fc0708e7d05ba0f4477c81c7007e411277cd1091d5d00fe0fd861d06b61fa43d987b1067a0cfc0a98e9d1e82016c88a8087007e035c01984df07ed39f688490569ceb024c0a8803902ee39d47ea815f205d39d606c85dd07a2071c0fa81a11cea057c86580e11ef939d67f980e11ea117768d8905682ef05dc7e381531fe905de0b4815f1f15024e04981770bba05ac80148a78a92179a2eec177012605442ee8151012605dc0b58fa3205120c632488308bbb0b3412f816b1ce9079634387b482f705940b58f9c82ef024c0a8803901fa07940b28f9502f640540bb85dd03f618840b890168bbb03f406880d3038e07140e4900d1fa240640ae88a7202e406c92e4177859a015c04183d1253a40347ac825f02e2056c01b90171fa248cc08581c5232247ec0a7901902ee159440c84c9202105ee0b28f951cfa03f416682010bba3be480682dd038e07d40fd818f034241147ac817102f61f6480b82a70c3a3c7c1944ef98bba03f4166805701063be40fd825f02e248cc80b91910c3a406425f81c110313be607e80d10392406425f88a7038a3f42453c2cd0402015c04181bd103246448ff8fdf24651776166805701060f4494e900d1eb2097c0b8815b006e405c7e89233021607148c891fb029e40640bb84bf1031079601c80fd0126054416682011df207942ee88a705ba071c0fd90450c3e1fa43c48fe586520cac1539278914f00e40a880931df217740f288a7038a3e8c84548a781fa07ec31087379f4605c485445dd859a080402b808307a2177412f817102b642a47f2810b038a053c8fd8565215648cc45390a283cb00e40a880931df203f40f282dd07a2071c0fd904502b61cdc085814f0bea1fa431185a31fee423e026813aa0b3192c3da4ff78f7a1f6415d878306511cde12f81711fea187439b8ff703764a0a78fc7830fd1079607e8f1f03ca06b40e281c920b2422e0ad8fe483cb0b3402b808303f63e8c853825f02e242a430e81e49f47097c7d15059859a080402b837923a2416439b4f1f859a080402b80830bba429c12f817102b642a47f2810b23f6079685581e524653be607e8ef905ba0f440e381f503f6411478f81a89f9305947e24f1f9e320b740439291097217e478f81bb02ca3f2278fc2dd23e24a0a78cc15b02ca3e2a77cc2cd25423eca423c201059a177239bcff3097e3fda049c151059a080402b808300721cdc0498ebb1d8a06bc82a88470202415c0b7815705ba3c64757810b03a247ec0a78f1b0aca3c2c2648813103246ec8c8828d2466249c15382571e3e1e241934847835e0b3402b80831e2e211c77c816f02ae3c64757810b03a247ec0a78f1b0a9212fc30a90818172178e46185e2908f06bc100805723a212fc25e8f1b1e16211c757810b03a6419e2b6814e908f080416683790522211c43e81092366076493350559d8a058c74e4fa3859a420239bc151059a080401c80fd0e6e3e8c8d88ebb1cce41543ec878f0576415c16e8328a0b3042492c4fa381fa08048848ebb1d3a3e8c0c791bd07a2071c0fd8621200f05a478c4fa381fa422c82b4737807203f40a882cd0402015c80391b11d76399c78b8fa320aa415c16e87d905760c8c194825704fa1db43c18f1d1e3e1304941873724d1415e16682011df24a6c1bc81b906da461a82ac3d11df217761bc85dd211d41362fa8622a00f00e40a8820100ae39fc0498ebb1d3a05a478c9007031e46f494681a8a00f3e8c07e925b03ea3c6c1e881bb097e474477c4fdf84ae4a227d1c1ad038e072477c92a51e3539fe8848f1682a3024c76b8e7f02a13d961f883ef0f6939fe0498ed71cfe00e47d180db1eca05948334fa38072024c76b8e7f02ca3e8c0b8815b20ae3f7c08581c5029e1594828900708a2112c22b9055209a416c824c6210f22143425487d8a00f024c76b817120ae056c7ef803902ca3e8c08591fb20b207140a7856520a2132480381bb0abe152407e80531cfe4aa482482dd07a20d440fd87b50b4e41143ec87e90dea36341b88ce4a553020c16791d110360044953c89708514a9625f91d181060b3c1bc91d0a547) (q (ReplayFast.packedGroup 6 0x4945715359952e048c6274941a6b22504092894aa6b3048c090899ca6af01740a7802701ad4d5602f82550052035a9a9c8d30c9d4d463a487e8a69f1f043e6534d8a3e1ed29a5c401269318c43275347875e1fb29a2c5270b7e428c2bb534387fe1ad43275341838e4a8a99fc6ed23161f7a99ec7bf0f994cee0d381a5008e02aa99cc487096941ce333805120e54cde318907da0fa1bb299ac8d111da1bb2999c7290c6e1bb2998c723014a0b02997c04b01593eb6046808b1f594cb632686e0a6570f54994c2ed0ef14c9e37087d0a64b2354483532394b21a9c4c15197a32e01b2990c5c914554c7e27787769ea7023404485c29e9b4c7c7a984931e994c7e24a84991fd54c763c28514a63716b488853198b4e444298bc51f0bea15c298ad0e90fc14c3e046808b00e6021c01580170e2a4c3a942c71125094c4e386870f0e221da2988c7270fc14c1e38d9306a61f107425a486591ae2192986c08701160c5c97d5305810e0224982530b8b4640a2984c8c510314c1e04680870a0a12ca7cdc6310ca13e4e14481949ebb023404485ef0b8506560458f931eba064c0ca8f9a9ebb3e4c043808b1e6e06447ae530583e2069a981c08d01124bfa980d301024604844cf5301928604944a652ff8a42171297ec67b0f694bee38e82c0a0030a241bf86ef10eb23cc43a4f93810e022c0448f552002065c7c952f9811a022429385ff0b8d4a16046808b25094bde88483daa5eb145425952f3811a022492a52f1810e4bbe04481a6a5db032405d85149ec706547b152eb85c2082c12a52e981fa09bc10182db046a0c9c38c87d8a5cf0b6c101826f04a94b965c28b6f07fe2d72971c79d0f42154a970c21104261ed296fc7b504260e3a96ec083058a206296dc20304e6095296cc4c707c619c421852d78ce210ba96ac085098a233a969c2d3038222422f3c6130bcd4b460e6838503194b3e3e287e0a59b03f4965c1c701ad4b2625387d8a58f03f40e480d6a58b137c22052c385b20a7c19387110e0d4b063c884d10a214afe16c82b1208f081414e4ef3805e4a7487381369db73b6c779825f208d3b6e133825904ca3b6a95ec6b50d5e361295dc6a30d521a746be492d925a24622bac05d0ae94ae629390069d5f168c28f8eaea56f18c432a52b5a546035c044838ea56712542498f3ca5631de4957c7fd12414ab67a2815d1e5d15d60308574a557137c3f452a981fe03c47a146878ac20fc43f4868708794a96375873aa547022c17180d6a5430144019529d8c861ed294dc3150e464a3604f82c0a513132c335842aa50303540618255003601c293fc77305fd49e62b0927789ba1102851c4d7214549a61c2914aa4b31bbc1c98285071148e615e832d81e602aa192c32d01820c9290bc3a306760e22903c0a5035548169029207166e1acc63d52078d7a1abc5975205991a2cd435b8c78a3e30f6c805862aa38718bc32851bd8cea46ce46e88d0a333234c32851878a4e170209fc10d031904e609f8019027142ae39587e0a15316a482b50a78e221f62851c3ed0879422e39087d8a0ff148429f507d8c9e108646a88f0882f105c00e8420a0f72134482507981ea02aa839c3e7083141b636a87d4a0d3100432750578a42150282ac48701c1412619a838ea07f14842a25033866a0d32816c7bf0c76121c2df902d0e0d40c62078544a05f0c743ca45438a3e150a816c7270bae1f7a815c7191ee540a628f8540a03723b44255019830e405e24385c4a02b1ef43ec50118c761c1a806c1f107ad402624385bea00f061c2e050038f7a3a727fbc31d07b53fd617183c29fcb1ee441a4fe187f2193a7efc12f0a893f5631f863d00650c6629085be860f0c1c18c4fd19f66189a7e4c7510e9e035c7d9850b0c4d3f1e3a880d69f6707bc0f480d69f530bac3b24fa39cfa189a7cec31707b53e2e36a87d09efb0c5c1ec4f7b85321c227b9c7b90fb13db614c83889ec30cd41c44f59862e1e5a78fc205053d3c6e48e88f09e330c3c1ea4ef985da3b160eb83d89d7718c43794eaf8262150274ec7170fb13a1626d87649d03015c44a91b92322224400582409cff021426388ce9cfb021c07880d69ceb10ac91c806c9ccf072407f924091f301542a8891f224a051a423c2c907960e6a422c7bd0f7208da407c03b01ca09a4231806c90031904383478985be1e2439bc4d50ec9178e2fe85dd8a4e16fa0f0c1cb022606320d0c723096905ee06180c1101e19043b341778ede19ac39c415184fa4662077c119066a063203dc0f900f5038629385eb0b7d037608681c303360632058c233046a0cdc1a640738e26200201fc18d023616fa01cc039007e40fc8848ee700e6485a049c32701aa1442039d1091dce4024040825f02e2056c0b2907b1fc23ea40e2810b029e47ec2a485650abe41f483981bb09924a747b480370126036c03940939d02114422b844b20f241fc824906c80e7015c740806d0ffe2234467842f08520b4c33783dd07be41a483f906d06a2013c29e87b50cb21072033c08100ae0b4c0dc9192807f00e40a8809301b202cc01f806700d2038c07380db00e6400c8168f61010e05ec0ad8fa31faa40a408582dd246e4a440e8903309a2053c81585490ce23dcc919407380e602c47ac929d240902c6058929d02e2056c7d18f7d1ea23db431081c507a2) (ReplayFast.packedGroup 6 0x1d607c8074a0231c4c80853bd8cfe4fd28a7c5a5277943ce380914ea0eb0b84879506f80a2106a774d07520de112c774544ba896515c0555461809208e2a2fc48f0a4251761f38544a8b7123c01883f3200e0a8aa2cc41b0a7d515e00d801d28ab0a7c06a848ea8a719c49cb5451830e170aa27c187289b17043d9838ea8970304061829f0062123aa24c4e105ca035a8e7c4dd239d511e0c3940aa88b1b2c3e8544386760d5aa20c7c30f9950fe36987d0a87b1a643e8543b875e1faaa1cc6a1238550de0168019046d50d6467800d0851090e73a8242a8671ec4349543181ca4e5aa17c7b306b550b619a838aa72f39d49cb537384024dcaa15c5270bfe15ba802c5ff230d3d8e20292b6832306447b190049d2b1f243e187c71cb905a60b48e94a83b1ac4a0e54298d621a9435d8e46a44711449f74d89a84e488c6c454278e5e1cac6c154258c721a3a353c6a70d461af45b246a796d61a9c6c34915a7aa2452a11c38f056244f29efc37106d6303a47bd3d51e4a23dc79553d5a7be4f52a10c56d06b5507ea0e8d7f0d7a2d8aa0ec6bf0d762e92a0dc40508022d6aa0ccdc107fe360aa0bc69b0d621abc6c354159afe4aec6bc54138cae50469928778a81f09f41588663281b081411a540b8a421702a04c1cf027d501e3da882f280b191401950eb8f7e43ac3ef540387ca43e2a00c681252d45261059148a7ff0b4c8d153fd8fd20f0a9fdc7150c8e121438353f986461c7419553f781fa472a3b1c08d00ba0d4c10687b507ea00ca3b0c76101aa1d8a8dec62f23861cbc8de53f58f521ebc13b820d05b609527c7c04b014d3a86750815b1f1d4fce2c0858727e316346f453eb808a444a9e0c0f905014e3e338938e9eb701749f5844b08a23faa253c0cf019a1dfc3b34197819e009400a84a72782106a0c8c19703223d6a9f7d3ef08ba118c86053efa15a11a485853ed8a3e15129f5c05d00b63aac2228eb0a7a7113c9e953e9a55e1dda9f3c0cf017a1e2c288871f0dcd208631c86668ff3231c41044fb8ff213ea9e6c72f0ce511b69e6846ca7cb114c22f8efca7c74f8c857846b21614f8e230846321894f86225845708aa42da9efc45508a2115c86753dd8402462241cc2cd10713fc606780bd09523fc428853db9e26111c78353d98e3a1f629e7c53d279e14f420c4f17804200543de87bb02753a4e78b84991d254e4e0c39392a5c74b8c33953d7819e02f43c584a30a2110660128015083a1c7c20c53d5a7aa119c23490c4a7ab42f423590c0a7a7112478053d18f5e15ca9e7c021002a405409d53cd9136248a9e4c62f0c9d4f0e0d88f2ea063147c81853a7890e1c1a9cfc723014a12da7f8c025002a1c6c38c841a9faf033c01289d89f6b032c05e81fb1d45276638d8711091d270e7eb89c31f6a1f447f886db13b24eb41b189b709e626924ecc9d909e627927f8c9c312cf4eb44b34fb593864eb49d34e758022001473a49c39fae1edc030805d00b6008400a87d1275a270c09d939f0fb24f2474d81651f6a11140a98eac9f6b017402d81531d553a6e0308e9b1e0b114422e8fb49d37018402d8e999d36111474c4ea380ba016c9e149c380ba444402f835b065e1ecc1ae83a307264e747eb80cf019616943058ea313ea27c44e18a0723be24c4438837d02e61702751cff100ba016c22884451d6a3c140a9853d1d454f2e3ff888d08514f2601280150cbe10727f8c06100ba016c788815b1fe14f1e8458236a76f033c065806100ba4edc30553bd80c2017428f85729e5307dc7cf454b80c2017402d8f291d6a152c7884fd79fae44429dbc5270ae53a9e0af8ea69faf3f5c9de93b6a7873e1c9e18163278b055c74a53c380ba3e1c02d8e979d4e054c74b4f8782d605940ad8f86a77f091c40f8146a77b033c065860b0b4a1edc01080150fb24ee49df93bd275a04ea9e0c713091d4efe02e805b02ca054c75853bd80ba016c74f815b1f194ede3db93b727771f649dcc0cf017a145438d850ea76f017402d93b6a74302f406793a0a76f3fe40ad8f22a76b0054011871f0e4608e29d9c18703494ec6030805f0e921a529d7c71f20294ea69ce89669faf1f443db93a924323f5a9d6c05f00ba4eae199835a92cf4eac4b3836312c54eae1b6836713253f5e06580bd1fad4ea606780cb017a14547ebcec7273a07ea763c05d00b63f5c75881571d8d3f5e0b5815b1fad4e9e4e893a586c6265a9d1c6390d254e8690c8514a73f27b42e489f4a63b033c05e931ca73b017c02e83af06b90a061408078908f06cc423539b878e096417f5399858e46229cbc7f304814e56152939386760e2a9c8c565029d4e3e16a8240a71b14fc09d538b89ee489691288aaa713011403b488b911622829c3d11f08794e1634292daa707034c06181faa7031d54320868ea6ff0b8410582b322921c44193537d878e099c17f537b836e04240a3537980aa06fc40c53778a524dd61fa87b4a6e70b341235371809e106a9b7c47f0bc54c269848738a6db0db41b18b36a6d71ef4876535b83e64d6a9b4c4db0dfe0fd424753178bea058494785a3262e188c1a8851f0f7615bc29f81e521fd4d9e7d986270a0e035a9b2c5270f3f1e7c3ce85c10b7e05cc23a837d10ea1bb29b1c17308ea170a9b0c09d09654d7e1b28c62a6bb17bc9a3535b8a0e189a9acd3590242)))) (q (q (ReplayFast.packedGroup 6 0x510aa2dcc730e6631aaa2ac5d31b3151362e98c38a66b1c9c99a544b8b9e2b524a7c5cf1551084610892170422513c4a7944b15222aac1b2902115d5512e108894f0ba630e4a27944b20423682a25c365242e54ca4a7d44f0b9e1744547944f0ba2173c4a7902115b9253e90b894ea6eb2354a1e86509f4701240564fa186ca33b2541cadf05262b5a50fc3651561252e247849f87e64dd21ddc6d50f250ab63649424852f1b6c3e842938c6e1ccc3764211814611d414282970526408410883bb060e0ab45734307852e515ca258306855b2a145678ae31d7623c447a88d510a24adc24f82ac8777063c2e995311b3236843188ebb11e2235432886b51a8d084681085cf0ba20eec108949115b10eeea488adc842311d414280a32896515c14b82930b9e17444a58ebb11ea214410894912a3e2a0c17682aa8423512ca2b82970b9e17441dd9149129e516c0c392b9034e122488f821128c60d6a4a7c5d10b9e54924a5c30715a90eee1838a8e870f0cec1d1838a860f061c09d81a8852f00b401794548527515c149803107ea0f9c33386d704610a4e2478205223d028ea8a830708fe40840468293289a06240c380a32a160a5c1c385cd1f450e1ea418c4c852f17242e8829681473dcc0514297a0420234a85948515290a4e183847f090654840468293052e527ca4083bb070e17344a5894e870f0eec183808d2a42120c14b9481143e43bc1c385c0943f0a4c23f808d143e253e06b9471076e54321ddc307011a54842418297290211fca4f90210b9217443ec87ab0b8251c402e8061129e15dca444307a9223e843f694af0fb20eec3d585c1070a0c1c6cbd46f1b2e2b3c2e58ae09b2f17342e98d96a8df173c2e485d115a53e86a48902128de54bc7d040a9809202a2a37d491011a0a5ca3783170fb252943d5848f0b82009400e838528e20f6407f8f590f36491c3688844a8df40847d0cfa12a6651bca9acaeb0ba63682a99cced0ba62aaaa98cd9d0ba62b9aa37d46f06ca2a42a37c5d306ca30e27d0d0210b9e17447d08a8e9f4751bc5484307811a4a64247802501ae0c1c2858fa3058154be18b94a50582123c02480310152030407a8f590f361dac36886c9046d54b632790f1267954ae3e18d1aaa530fd432555278b6a15baa3bc36528ed3e86554836515b93e667cc8fa103263d2aa92c3651551548e1b28cf4a94b133ca5255218a5e062c2e0551f87460f52a8ed5170fc1546e267848eaa331ccc967951787260f52a8ac3b90fd9544e1b28cf29ad315fc2ca8d68aa230cec94e550f87da135c247550d8b821ecc1c55491830e5242a85c5050fb21eb41c4950b00ba017c1ad550b860e542c1758796814711fc04687d9062e4a6c3d587ad058217041c484a5014606241d28f590f36035c3b580230da208daa85c307251a035aa84c4a120fd541e36086a9173d54162678622aa070234873853f0a820f9c09480329e374ccc78d94deaa031abc35a8c32a8bb0234019813528b953fe1b18d2ea95752ac69e524d811a14fc2a083e7249953f61b18d3ca9f300741f394f8a9f710447ef54f98a8a043409a54f781ba1892a7ac1cd078553ce017801d027553c600e8236a9df0d8c6a254ed89e61afc3bb54eb8a5200caa74c8ed1205539e1278694a9cb13943bb54e3916a23626bbc5910b2a35daa70c5910b2a35c2a6fc6a3269d53761b28d34a9b71ebc2b754d98d761f32a6bc6992679535639786a322f9534e1b28d04a9a303fc28a54cf8d5e1de2a66c4db0ecd20863658820a99715e488854c9888e19caa63c8ef298b24143bb54bf8f8a1cbc3ef4dffa97e37faa61c4f318615306080832aa97f1cbc6fb54bd8e561ccc6c24e318e561ccc71854bb8e561ccc6fc54b98e561ccc64049158a561ed247bc91511ed52de1b28de8a96b042c1ad54b38a56052c2bb54b180a21072a57c3bd0fd952b60768842a9570d841b28baca95348643334e8788023a1aa53c501294b136c3cb54a3a45e0f52a50c515273d527e0c390ef0b8152763948dfca937109c3395499a67a1f343e18c66a84f509c6c554978e5e3f0e2138fc2a92b10ec34b549382821552a48d0f50b81523e395917ca91b24d48ef548b91e624d43f05481817a027ca408032a91314142d88622a90f1cbc967547f8386035a1c3c47f090602340c58387070a0a5ca4394710066141c04f947ea90f017402f835ea90b2c041b28aaea90737a41b28d008827104c25b54818a1251fe02884b6a8fb0d9468e547b86ca3802a3ccf1b269d51de1b48b52a8eb1ac49a55473862e0f52105c20b05c20a922bdc58f0b2215ec6b554718526062406b546f95d651b61b28aaaa8d70e4c1ec546985ca1d9a9c5c0e7271540b638a902c9013089440451d183724742273c10b09cd46f634d91bca79b1f149e6539b85924e6a9bec2c926f949fe076927ea5a7015c96945e7897e179a8cec0e9233923e60df88f882ef132c0bb492984ba24a29f1c0fb23e91fee07387faa36b03948da522389ca488a9e9c45727a54f869f093e2a8cf06ec0be536d86e24db29a6c7bb26994b5e26592d6a57b1a7495e52c182024b02966c2dd259905460808150a26703ac899513181d244c2a32c4c7224d24be261892e92570704495492785a2249a48fc059123d503e028940ea8c707140a753f58d36470a900c0f52401) (q (ReplayFast.packedGroup 6 0x2ae669285cd1571371e3df87c11b8d41f6051907d249b1c648ba507d814614842e081892a42511c926954720fa511ca2dc363157141f6051924d0a42511ca9085c10312551ca7f84750b9a516c83e83631a49551e23a8c7b2a8e553c83ec71b0c6241f2aa3ca9f28b7554caa3524d86d6028c29085c103125484a23955728b62a5c54686b52a2a2a84aaf924d0b365572aafd447151a2a5ca8a8aa10d6a15e4aaed55b152d516e0518521288e1704a9081892aae1734aac955d249b028c29095090a7e104431185210a7e0fe431885c12a421eec0468475134a30ac92686b506824d2446888ed0dda1c9c3f4940728b555763188521288e170438d818908ea557483ec5050c4e07d407e80f10f2e1e6c25b87270d320fe483e555d98561ad4aae951518e555762bc955b8c624cf48cc891aaab30dc460c5557aaa654daaaac53f20ae4dc61f39370aaa7554c2478031004a0074a2e55538186133c0fa8626aaa30fe408f8544aa9f31c42e68a9eaa9b551c56e85cb1601551e2e985cd1b652b56aa385cb0b9a2b52554caa919e2174c5574aa98b96173455455479b56174c57c553faa7e36d42e98b02aa7f172c2e68adeaa6f54dc61e85d3152954de2e585cd151d54c661f85d3152d54b629080512a4b01342a2518b8e660a4c8c592ce87771c641dd54b78f6e0cec3da4f598e3a3d62a46c33b072151e6149869d28f151b61ff952ca66b0a4c8c589549f431c6c8104ebb86e23072567c37118452a0e1f394b092ab1ccc3e287de860f0e8c108c24f2885028ea8a8a8301461c6c38e83072a625234051871d0e360c1c5418ebb15da3e8457584750e322b8c4aa86310e362b3c55f83ff0caa234447682930dda2b9439382109f431f2ca3683c526693aee75d948d01462a0c2e9871b0e3a36847d0947119d93e8638d8361052e2dba75dd48d1506028c38d87191fae1c743eb85d32a4251547d08475242e289c1428d9b1d761a7447894af91aa470aa46c0a30e3a1c6c1838a831872174c548547b87fe309aa2bc5d115352a0ea8a8a82a037173c56e4be98fda4a643f4848f26d20fcc2e083830f692a0e051871b0e3a0c1c54185d1150b173c56c4a838b9e2a14051871d0e360c1c2e8871b2a4211d45418be922ba2b725f4c4750fae1c747eb871b17d22a0e38c871b15aa18c456b8a8311e22354a1c865114e21a7414b8adc97d3289ca924a8581461c7438d83070b9e1c6c2e88a8e944f02341c392170b7a515c97095110065262e2ec87de860f0c1ca2749538b9e3122108c71b2a1e1c7434a82112292485a108c71b2a1e1c74347869507ea094c127848f0186133c1918798814754547b9898b12a608440518475144e141431194910af22bb45428ae715c618c480d88d111ae23b449082930dda2b9439387930d321b3c99e8aea944f408451349558c621a64367865112aa2b92513c47512a6262c5f48a2729224cd65758aab06d2552c5394a2788ea254c4c58be928f611d44a9898b17d20d945758e091be637a40c392b9289e18c419d8ddd050a289c3794be998a62a4462c8c4f189a061c95c944f0b82312c14287b31d76289e1c588f307265232511c6370e66526a4c5cf7312a6084423f80a3296e408428286230af2189c04684752a6e2fa44c58a23266a289ca578d06a66b141404684750c62406c46888d711da248437687270f261e5c34c933d145254fc6854a238a0a189c51194af1a05262e2828627131652bc5e54be98a0a023423a8e03145a2fa46fa8d0d2a7e18c43cb9335203554deaa6953728f6551c1b28df30c62406c46888ed05261bb46fd87270f261b441b08b8aaa6f55345dc8c53189e315c31895370d324cf448d88d32035553662c83651c1152de81080a312a652dc2e694711a01552e1d19549863a0f52a5bd5410b9a52daaa3c36517cd55062e68c4caa7b17346f551f9a3f21e6aa97c6d70f3547f68fe879aa9af0cec1ad49539ee6254a53fc5270add254e2e8821108fe120c05189532a7a1414313949129ae29fca9795410a0a023423a86312036234446d88ed10a21bb439387930f2e0bb4157808f096e107400a953f15722aec36782931565535e1b194d6aa8b03440fa554386c62a5aa9ec9530ba254f2aa0d021162954f6a4890212a731724580552fa0422a1aa6bd021153d29fea4890211615255646888ed0525254e2e8821108fe0234a97895314fe1414313949112aa0d94a578ab494ff52442e48afc92a71744108847f01460234a9c953d0a0a188ca48857912a6141423a863114fe406c46888d711da248475d86ed050a1c9c90b879329ae2aea53fd47114fd254e28286271562254ca57553daa72174405194910b9251c4557553986ca54be2e8952f29222a6aa97c5d1042254f428286230af25244a9c84752a5d54fe0f59156aa7b5244a9dc5c9152954bea979481151954e6a488a96aa6f075c1e287930f361c9c16f876b05da03f4376832311ea093c44383cf0726510a80dc631256e19441fc8699096e1e4c3cd808f0e4e0bb4376901b055d54be31888d111ae23b44908ebb0dda0a14393944f0f26535c55054af8fb24d6c3d694aeaa3f0c743cb54af83d6455c06b8797074a52baa86c5050c4d542e8ab83daa95f0b941c4549f8a0a188aa42c5050f25520e18f830b01ad520635a934aa8e3485c1d1946fa292) (ReplayFast.packedGroup 6 0x10fa95ac5030a164ad2b1dd63b1919596e31886ecacb3487c14156578d3e396ab2ac6b50d6e1abc5b4565386e2341a958c72b25624cf2b24c4052c91593619d964caca3173c629549b8e52526aa62c8d32989580e2009602ac9f0d8c62b547ba8f630e2b26c187227957ee2d88624855f57ec157564b8bae463a1ded19527e905fe1de817f071559262008d509f933f243f4564783ae189ab22c50709fe035ab21c36b18d1458e1029162ac83172468152df86764b7ab1fc483006520a62e48c52820f041c414563d86e2264ab1dc6b1186958e63d785232a1158de3da94058c865012b1ad563006558ce0c3838aac6310242a2562f80a2106c0188234a3cb47942aa559186e62ce296fd591030e1eec29092deac5b085c1128032ac5744f40cd834cac530d9462c56278e3612daae9c52925395646add95d3030e0cecac8547da8fa31a2b12c365189d588e2e48df2ac431abcafed5fd21bd587e3a493510f2a402c3c9561d8c0e1fa2b0dc7cd21e23e6a98ad315120558661b18c6eac2f16943ea56158c62146c46088d110be4adc2998348ac270d8c62655c38b5a1f5271fc0a1035538c671895c31c7d58462e48df4ac1f1724701560d8b923162b05c6b900d657c432b51bfa37e3e6ab04c2730fa1581e0269248ac0b0d8c62756038d62504aaecc2f7079e576486f548ba916580631886eeabff0d8c69855fdabf63e6a96fd2df2aa957ee42888daabf34c943be55f78c0611fc2e15591ab2255528d6c061235957d634f91c2a5ff061c97f55f386c630b2af8c8d9113611caaf7c82f083557b6670836d16c557ae7b28442abd31c943ec55e78b3a161c6a955e58b2e16046b155e38186182aae9c1872ba557862ce8d5e910b1ff444255df88ea4ccaaeec0d30a1d576e29490f6abb30e4c1428f60a2f311d48bc55d78a521ed2aeac47507f212baae9c335227957462ec94beab9f233448655cd809606a2ae5c5d70aed572617b8778ab23006c0169590ab8f0b7c1ea4deb91ba240a6dacdeb0b9e36d2ae2c5cf1b61570e3948e34ab830bdc17a8b4cab7f1c7c81055bd8b92172c61c55b9989a173c61e4db3ab7236caaddc187070d56e62e485cb1b4136ce6f485cf1b6556de26c848eab6b149ca8452afaa624abca6f40f1834a06a407880aaab671ee431c87b4ab63351c2e58d54a57317fc95c44138e3e028420955af8b26165c6ba4d619bd6166c6b055ad85ea0aaaad5d5ab1a01564609d9590ab57166c66d55a7a7be30d41b18ce8a7e7136430552f5810e023405d80c925e94fc6044801f071915ee9f8857b0b3e4fcc6ee53f1a7e256acad353f1a7e2374aad5c57f0b2a358aad4c0ff22e5569e6ba857d1c2156960a7835cab47016c02f8282ab4313c42798c24ab3f04a42a2559d89b2136c3f4559b8c6e1ca437755998d761a9464155978b96310aacac4ef27d1564e2cf858d18b53be677c877cab2355ec1c581c70349563eac786bb0d7a2c92ac7cb350d8230caac6c6bb185d562e64386bb1861562661586bb18dd561e2d9853e871b0e2c1c6808b06815616044808b0719560e05d80c503f64bc21a1c58d0b42358a1a0c341068600caac0c089010e06a2abfc187288d55f627990e4aaf706940d480f103f555e625a80f50a2955de1fb8032a1e70e2487987b4aaeb0ee41ac55738b96372aab8c40f2adf0f9c24752598c6e1ccc92c92ceaadb07b41ec556b849e18e43668690892f126c24b8f70aad30e8ca2155678c7e18e49c355658a3e169429f55318e5e1a8c3bb55098d261a4426f843aa9f3081c118546f867651ba410c71f104152a636987d4a88f0cec1dc838aa6e30cec1dc8388a0fb41f42e485cd15cd42a619d83b928dd41f66f285d115f92bbe21393cc95b32b645774ad187460f5a513c51f2ac9028e05187bb0a4241f451385a92152188c29f950915a24dc2513c0a3288e289c7eb94a91536174c62154a9a9520dac58a54a99fae174c1b58dcaa0fb028c513907d288e2bbca238ad98b9a172c56c4be98b3630c2577cdaf0ba62bf2568c719099e123c1fa83e72951289e0518a2715a216a431184cf2a12123c29083e70a7d2b4605187bb15a221545f44ad1944e457405185210b82289c83e950f2aca511ca7c848f099e136c1dd8475288e2b54a23953f15de172c2e68abd15a254c456b4aefaace174c5778afb2a622b0aab3cda51b5a54c46a455658b4a15ba3d1c7a3069151bea378388aac719143da556181e6029aaafc371183555760cf8544aaab0e3c1c582e3053d51e687887cca8db0cec9a6507d81463f5e3dd885488a7119422f84532159289ea3680a320fa1eec3ec871b288e51e4aa687bb0fb21c64a238b0b0e3a551c58d871b1fae548423a8acd2aa6168c57b9531144e2c42a3cd46d014641f43dd87d92a8e1c6caaa9478aaaf218c46a83492aa21952aaac7bb0fb21c6c38c8fd70e3a5484a2384752a9a174c6de8d512aa6168c6d49531144e3712a98c7c70c621ccc14984270d3e23c44708672a8f3174c6e8546da0fa028c3dd87d92a8e1c6c38c944706d654c431895530af251e42e98a8d15421ad4a36547981461484a9094470f761f6438d836b2a6e1c64aa38fd70e3a3124a3c8a271881554e2909554a8f311d414988f1123a554c1f3848f099e51e431155538a7e51e62bc947922e2352aaa3c3a90fd9))) (q (ReplayFast.packedGroup 6 0x4444533454b8042005409d80cf0196182c8a793cf0a96270c29085c10a9a01742c2932912b63f9c0cd90391ff516162a585850a42170402e8ffb0042005409a819b2073055481c53cf938626841b58a38a653008400a9328a29f15342ec914f13414ca60c78134a29f0dac8888a3c9fdf017c1989569138d3f9e2c3854c9f130dacb1e4a47832e1512521c44b216929064f885d9140d28fe1e88282947b299c2ec8a38946321c41bd49f58bae24b24d2c7fd265125ce02f805d0f4f1ec41ad454d8a9a290c1b593ad134915364e185d72f0e25cc030805f00ba3e2414b87d106b6290434c86d30db21ecc1978a3f147a27d42bb862f14621f24213854d0f4e238c33993cd0e4e1fa45234f89af0e25cc06780bd00c2017402d87d10db627d428a914f1fda3ab422e816508ce3f9c7c493cf1fdd453ebc389730db6033c05e851513ea1b4c51f86d9004a00547ad8427083a453c5185787a75a5e1abc4c71d062e1e52bc3c36713495e1617683d4af0724c446993f49ef71c5c7bd539585ca4b849ca5781a2d208da8dec7c5237949fe165927eae1b1c44b86577f814a068299cc71526715df608594629de700c4779577b8592206442d937ca5b319c496c91b7a36e0912bbcc315060a035abbbc04f227e04dabbac7e905d61fb2bb9c5a70fa95dc62f787ecaedf1f0c2c687ccaedb186c888576b8bde1fa2bb4c75f0fd55d9e08083daaecb4d443a487d30d92402c3ca5763ac3e1f4abb0c7270eed5d7e07f91d49f8f0bdc1e7474f8e9e3f1abaec4db2eb700fc2e152c785be4b1a1d8c3b30762035abacc5ef0c4d47f68fe8792a9c335a42f594e11ab6166c6f2492d925a4cf2babc36b06e62ca2baac0c101861d9aba9c0d101a61d9aba8c7092e9f41d434b574d810e023425a574b811202342e256cfa7c23c0cb678f2aae93428c91a84aeae8f052c2b996d50ae15d16127974382960d6aba0c6a92abf0dacaaf573fad4e24529f8c089011a031492b8f52a08b022404580c5018e41149f8573d8c725cdab9dc9e92e730d8c4de5737849e5422b9ac63d081a199ab99c1f11fed5cc62cf85a113ed5cbe137835cae5b1ec41ac49f38b1a16844f956658f7e5992b95c1f103555ca60ea83c2ae4f16fc2e285e3039e035ab92d5b10b92173c6a4572383da0f6ab90c1ab034e0434847571f809e04eab8ed2f32d9200cab8dc0bd019e143ab42c03303060e32b31c52907ed4db674a96849647598c9b68b22ad6b08bcb5a567b8356069c093967aa53b0ccc94e57198e8e1c22155c28905555c5e2f59186ae2b01ac2375713884e3892b88c4e521b55c3e2e78c10ae1b1d04384567b811200ca6dad67b1b695bb604696ecae1707541c557098b922e32b83c39506f95c162e48b48ae075a9cb7a5701979617245e756ffa4aa170cb7ec4d30c155bee2eb9186adf302ec0638322ad0f0614b4356f785b20a82b7ac5270f695bc606a96f0ade70b6414e55dd817e57720e5c1cb029d5bc60618322addf08141514ea19d4205940a98eb2addb0f9c019559186d65642b75c0d505395ba617182a4851b1bac14656e782625b962a287b306995b8e2a2930b0f66149487382032dc30d6c1ab81d1029d576e3dc96d10f722454aed56659d2a5992083c2cf020d5b7e2829078adbb28a42e48a42adb70b9c12a4b2386d60dcc59156d9a7e61712083c379020d5b5e175876aadab137421e56b7ad6e2feab69c483095d5b4619987b4ad9f112478756cda46a4a5c3cc56c98a5e0614b6496cbab6e1712b64c5bf0b82123c0c2911ead8f06042e056b5a1ee5ab4b5a56c5ad4e1ed2b60d6c11a155b0e47686eead83172469243438b3e0d0ab5fcd0b072a32f2b5ec35b2d77045c3da56b9818202fc1e156b79cc20a2466b56b5824e0d32b59c55b040d5ac6386874705395abe0938032ad5b0cdc19c8032ad4f0cf4b53568b80be0334b4556ab8abe1ed2b54c0c101861daab53c33f00655a96269850ead471dac3cc56a185d20952b4fc5990b3e3552af0c5210b8a067c82b55afab5e57846f4567b8b92172c6d15675acea59eab4cc52b067e1ed26bbd0e7006604a42a04d61ad3235dc6b05695ad2a342ab4ec0a509655a6e2b794ef8f660d5a567d69b159e53bab4dcd4506d6308a567c365159d56aead585950b22337ab4ccd951c12163c720569789de436a59cc3631671579e2c995e6acc7598c9b6836716ad5a565c5836118ad5a4e0c085c49db705342bb4ed19db609ac13382611da1043e08781110f695a4619f835693931a9c5b48d850d5636424e3c9c90bb2271ab47c10d034d5a361ca9486ac5313b4b14568b80ba032c1e1835cad13026c0d356878a5e1702b42c7c11c3d58a61fe858f21650e9eb148d0c874b0e941d3567bacf6342ab3ac5992ce95a0e80394512d0314b4247567f8e564512b3ecceb0b12346ab38d6710b2e16046b5567b8b023462b3cc5a1186159de49888d3269137662cc85a11ab52f8e2cc858d17c535a66b48d5b0b123762b3accdb0b1233fab39c4a30fb159c66ee858b1abd2fb65f3858117d93fae7f58eab08a23f9ab37d33d0f9a0d94a954e238f7e1f0c711566d830e1712b35c72522e959a61b18d36a9fb53f46445667895218aab32c7c51c39598e9b68c20a95752ac64454efa9de3242b30c6230f021fa2b2fc6230c5617e47d9565d87ca) (q (ReplayFast.packedGroup 6 0x5f5608681110b815f4e34d872f0f8a4512be8c505095d38763a088008b0338742c08dfaaf9f19bcbca57cda2960a7c81990110471514e2659452af97036c03657c98ec21d9427087ecaf8f0b9415257c589a21102be0c3b10fd95e9e1ff864ea177188c07f8624a0bb16a43ea5051a1764144335905ca17719bc33690ba857f1d9c15f87689f2f09d4bd341939e8a3e5c0c98f9e973f5f04be297c717461a8c5cf57c78d3a1abc5d457c58d561adc35e8e44af835f045b58ba50d622ebabe0d7c11b225f0e35c8e50af831afc35357bf8dd627fabdec2eb0ecd3ace0ab816b02de3acabddd2e105395ee60e68385007d5ede2d49110af6b0aa416282faaf67198cbc357b1a5c2452abd7c67f0f695eb63ec84a9249e04042884ec587263b12ab7c4cf2add5eae23a85beaf530634bd2c0192f494f160e7818c82c7058c0eb8f8727895e9e1aa83d29eab020c0408f54a3070b2c8c1927eaf4b00bc20d57a3858a0bfabd0c0fb00f15e7e38b9020af3b55ec0e281a48397044c0e5579b89ae0fb4221579984664924bcbc333009a0d32bcace8108565e4e00680112311076e0f181db15595e461f395b6a47b1c6491e473f899a1cfaa82c5ef0b81528e2f695050b7d3d861d294a31ec15e3e176877caf1712ec27c578780a208e2a8ec643086e1a4aa8cc13122d12fb63e087330fbd0fd63d785c10b8a0fd4adb4be397c62fb294ec7bd2539537e38a9020a98f1caca628f9aa6571cbc8e18ffb11a60e4c482932aa07313bc1ff89a58eee4c94327449794ee125c4d24afd81ee07da570d24121552a561278ae0892f2abc54a849695c31a4c34884df0ece0b7c569c3ab07a92a5681c8a95287e531a24bcaaf15f6125c57f871915f22b84bca449795f61f6c3b6872f29be0e4c7fd948715f224c4390871304521c7c33288ef15fa1d8456980ad092e4ccaa6fcaaf20722a54a63978707a940e63ed822715f240e4580943f15f6537c57f87d11ff609f4a8b54dfa87e0c747fb95490e221b6c0e3912903ee5b5c07f8798a073089c57c90390d6a2b0a81cd0390f7e089c57c933d2c36246c57e88d30e2a195c56983ff158540e62d08ac295c31a748e188d121d22b8457f8ffb24825322570c31d0e22546457e49a5955e29dcbc88a950f7a2694a6f8ae115fe1e5490c879695c329dc1138af915c22bec8de8ffb047a0e4c199835695c329dc1138af929be085c1128ac320722c043df87bd12a21534ae38ae121ce54743958afd0c825b42a8ed03916021abca8e55c78d5e10042ca865721e25362a6fc9a5044e2be4176827d063a09bc57f87d116025e3ca648afb0d5e533c48288d30ca218b434854c98e5e4fd499294cea29f093c1ae49a58e4e089c57c821f044a2b0c8a794c915f650fc58087bf29be2bfcbc587e10726571c4d280bf01a61454053979305da0f4cbcb81c504e60d72bc9d79328255e5e05f824f2cb12696a1f8b01229e1c9c2d0979729b20f4c4d28920af2f25442a6975f0b425364b0d891b15fa234c3aa86571cfa5e4e1fc83ff096e2b4aa6fd43f16021efc7fb95490da21d340e383932f2553268a794df15fe0c74aa490390726532458054df8f8a453c31791c311a2237433988d3120a235c49087770ef2113417694df20722c02bcac2971601532631787bf0fc245f4498893311a62384a648652af270c744a8854d0f361e5426a872701ae1f84284893115862b4c469914f07fe195abc8d021298d5e3e393872f0e562bec57e824f2f1b1904348551d8f7e5474bc5c931126624d4469891d0ffa195c3e684590eed5e1e13e87d0af0b439c29f54c786d62c02a34d4a50e8a1c1a8e6c509239950c61d683d2a79f0e4c11e8356a777238c49a5329a56249061c9978488db11b43e6523d863a1b5c3ca51a7891a16fa8c2c7271eb1453e34f86b515f650fc580503992a21534a1f8afb07aa0f6c1c981c71ff62bfc36d879b0f2a0bacbaf4ffbaf06521a7f7c6d90fa13f9e07684bf23093ed631888d70ca1291ea6386ec94830144b764a3d8bfe17721c6c05d071a044c0194a3b858e50c251bc1c3011203fc8d34a2d8386063250ec0ed24792056029881493cb1a1487e49c781f6016c0ea9240936f022c17080d6930b130c1f1842892e30a8414e82130e0d23fe0df88fe92b71c0ca34487389e6280a2c2c05f00b60054011831d05061b5c11c4197832e153406780cb017a4ea42c2939d03f63e244dd8297136e14544ad89968b0b032c05e939d03f6153406780bd06d60d8c4f3829713ca14544ad89d08a9703940364197832e152c3e585b2832f15342c28a39138629042c28a390fa2065c3db854d1342152c06780cb0c16008400a813502760d9c29c89712776170436d819b12b628da431c4011f71065e2c28a391342033c065860b10c6049450e8521063215140cb902090c7161451c89a11476033c065860b1386017c02e8fb506ba0d6c7f7956907261ecc4e385c102e60df44398863069116162c2854b0b66033c065860b0a9a270c2ec805f00ba0d6c3d985bf204217245238a2c8b0b152c06780cb0c1615340108015026a04ec78b85390b0a176451e85c1137e066c5208367130a1f4436d93bb14ca256e2798ec68b0b152c4e185b28a97153402e805b0a9616144ad85871d41256e8888a388b0b017402d859f1d41152e2a589bf06d6) (ReplayFast.packedGroup 6 0xea43b3493f810e02240d1893f12c23e4c77249518e3e3b824a6c19300c6253435a86af140125360318193149a1aec4fc4949810e02240d18959131a06520c9c323129106460c881929293021c0449303003e068c4a485d10ba617345059307144125264a685cf0b92252498389509dcb25ecc0f897690930234043808910923e52770c40f2e993b7e1b580629d73005c0148eb9046d2a561b8836b13290c8e0468027002e02249818323026e17143d9834d018a02ec19181f5011202340fb85c50f661ebc3d585c30c3e496c0139717029e3d7403180c900561a6477087d9261a1c5c3908ee510ee2a541ad844304e23b7a772c7b307a20d62770c0bb064603140fb8089011a170c0139717029e17143d9930324b6005c09b835b00c60314013814f002e00a4118827113e63a8276fc8f7257627f2191c0c7018a0c8c0f8802b002e3d7482283c3011202342e287b3004e3b3e9798a2b829e0d62191c089011a17143d980c5004e4bcc0a780bb03f627a45344063818a0234013808900c60c8ca1e8ecf0b2629a497985c5029e1ecc4f4c3af06b1007e981801f010e00ac013801700523b822c9ca45260628ac2c980c5003e02ec043802b004e005c01489e903f6078c76f8ee1826e59ec09d4edf810e02240d18f9f02462572767d303011a02242d7855d0ac2171a147c08701160a3a75cc31304713aa6064802b087529a606493f094c7173c7544a59819200ac3a481610875263e2e98a1890971c5c7d6432380c60324015843b01125c5a031c063064650f4113982f305a29623fcc7b10d1d042615582892d86212a031c3230d32018c4c78323287a018c53489e90192031c00b80290ff208e4c0f923d0ed60ebcaa4406386460424a1e8a6913d2018c34c830f261a088c1418a6314a2093c34d8a589d1b093c1414a69a87a5ce2363c0370d8e5f2c4758806931f005c014824f274608e249ec08701164bea47ac69908ae4fba191d43d064521de00b80291dc208da191c10904d6260a084c0bb002e04240389049305e0c8c08488771f16260c34c8029018e09547684877b05e042499147958e3e4bd2084c6990fa241241918223305e607c34c8a5f14b2263c31b893d13d2042481389cf051229a438c87950e4e1bbc47a885110ee089c4de926b078e0aaa084d0490646088c4c7893d13d2607c52f982f14b2409c4e7828904e20324063808b01123ae47728edf0cd60f1c77781090ed524f682483230446263cc178a59303e297c49e80c9018e0234043807d011602241c389cf05123c547678eb91d1a3b9c7728edf01be19ac2618eef0ed61d94084876d03725dea78ac27120920c8c111898f303e297c0448387139e0a24c1780c9018e29a491e876b075e0f52534d82f14b24124c0f8a5f0192031c045876514c61ca483b866f20850c8e34c904906461f44c1787f90626263c52c981f14be0324046808b011209bc13d8ecf0512273ca4685e92dae29a482887331dba19bc78a47f98d321f4452c8a630d4a2812191c6990fa241244c1982f264660e44f480bb018e0c8c11687f8b07360bc52c9049303e297c01480c704aa02ec00b808b01120e1c98689cf131e0a240388ecea6471a643e89322b05f412434c86390d26093cc1787d11306298c35f8a04b05f40ac8244ecf9dca19bc7675323a646298a775c7b32e953b86043808b0e420b02754d30314551fe61b089bc8bd3022c04483b9291904263ed808d01163b9c7708eef09860d543f38ea91dd604240db85510bd21fe447f5049a09260bca1e8a58a6270324063808d01164c4a76ececf0dd63b72824c08d01121a642e287af0d26093c3e8904914a160de29e841cb06b46e42155833849e1a4cc18c7b106ad41264c186b91409272e0458089209126364c68a5b0512272a813c0890116409ac17d43d305b294434f8a04b05700ac00b9303083d3b0e0ab8ec28ccf1c7c33358298e3a4082c13c02f0a5a4f162e293c50b7d2aae68085cd155554e6a3c9348a9031ad4a404aebaa722baac12c5cd0b922b8ac11c40909060682c10c47f0bda16fac0fc08b011a01ca845c7b9211540e63589038b03b17fc3f4581b8d2e447438358198bda189ac0bc5c918ad2a3e54785cf152160562e68de8b02743c432958118bae4022c07c7b90f6e1b9c12786dcb01b1a5c36e580b98c613cc6145809a1e24fd2c03c04b0965601634b86e2b00707c43125195a32a193a24bc49716055c663d487d72e3160063039298afff167c6f157fd95d6049454f57fb8f560174030857286170c2c1258282a58f4b1c3c957f98e9a5d7abfbc74d0f29460e076918286ff0cc4144837ea37f46fc855500b8e221d0c3c9900b0f2957f614495fcafeb158488e57f38782053abf8c7bb06ae0d6c0e896bd269a053abf7c3af1e315fb61dc8210afd714842a094098b8a50242df57e9a5c20a7a8bbc01b22ed02b602380acafcf103c29f573fae7e00cabb2c7490d921c64bb28792afcb0ebc9a3943b07ae0f54963c4e1258d5f8e3a987e8abf357e432b57e1890e5142befc6090fd95c2e0e7970aa9371a94a4d57dd80a6015402c8eaca3cb039413487752f45402e3f4900b0fd5222e3e391e50fc5101e1f084791116101abedc2b306495206a40859528f15f6698585a32faf013c29f570d89c25ef283cc6412e191296252804720f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf437587dd1e823d1c2b084fa801f06f402a8009112220748e4800f048d0026004800b277d207e21b92248b1f020c100939904ae096c03c8e8a89f710dc142858f1e9615243348083058603042b685eb0b763cbc7988055036e207c79c84fb2d4a56dc7a186e90ee603b498444fb8cd216ec798881f1e723d1404182c31cd6124427d96731e85207e16182db1e6a080440f44fb836e01543b980ed1ac2167427d481f848e207c9bd4d618ee652b22c7cf4b01aa030426084cb099a3d0c79f8f470ac23d142c790790bd614522c7c561205217ac2ff910d0f9e358439a94e11b1a38e42c78e0082bb3cbc7a280c102ba61468898e8ab09f06c4c2756bb822a5aeac27cf2f036661361aa8f3ab0973cbc0ab815b30933ccc9308e8ab08f0d549f7584582e23d12c21c56d1e8d610638185c4b07f1ba4152583d80b603e406b583b88a211547a1861b1e8960e604182cf112160be1f690f8b05b09941358f39277a3d22950c82f25415e8e0b891fb1e895e361aa8f34af17074c0a75739889e44dc7a445db8bb613f2b61c20304e20952b4fc0e700d959ee1648f3aab5f1b0cab7d1091e7149ae076877509f9445622884451d16445479e484384ca0f1cbd145db88a2132c480921b085e210c7a085db24d63d1a9f8c3e114423cf29eec08123454c8e04193dca4d3097412d8f491d16482c9318f42a4171b0c7a49189226e3a2a8c4c0ed05aa096c8a5c45128a524a6250956e91d703a40da82a08b7b128479e45b78b6e3cdc41c883b11021ce437585bb1e8116de26e81d500b639ac17192a3070a03dc2dc8f3303623cbc0f0809b2f7506b6057866d04ba20e441d88810b6e1bac0d68f408b6f1dc4336825d003e0b1c88c84cb0982133479f8f431e8e01842de82011e6e0b8c7338f330b6e09122dec7710cda09741638241107623ac36291c910ae0dc417f45b7a392215c90542a18ee219b412e82c70702020c040800b1e6e3cc44948241070a0b8c153883b05422204374873887030b1c02b9189103247040ff8201118a0a9c79b873924d2452c37483812aa906b612e81ad016a16dc2728a1d25523ccc0d781b50b79287626b80610ee219b412e82c725463cdc41c883b233622043ff87390dd2543c2508f3d101e487c74545b78ee219b405a81ad058e3d0c3618f3f00c2135c1f692d11e7616dc9518f37107220ec4578881143a1ce424886e9091d4b460e081b90b7b4c8c7a345b79e861b0c79f83ed00c21dc433680b5035a007c1638e6b0b7a3cc40db81bb1e5e3d1c2b685b72f36053c00c96c5048a190441d83f5115e124450e45bd8cda1c9c05a85bb0b7a3d1c0df81b51e5e3ccc08993f125a23cdc41c883b115e220427e85df0e794fc680381ed0fd25ae28cbc0010016465a9bec66903921374030868d0d023cd47a482c704ba007c9be8e6701ae3d0c07b8e8b08d252349f88f40a91b021425d8810a7e313740e480610d023d2400f937d01ae03dc745911d0ada4fbe0ad8f2ea6fb1a047a4868d1e6a097433482eb05ca1d3479d8f371072472442b910f1e861dd49be53238b763cc2952ce6b0fb149ae2dd8f31037206dc473cf3b06aa3cba421c00d05961dcc07684bd00b2206c42188af24d51b0e133866b089e1dcc07684bd0d8610ac8dc88e68d871dcc076844f097a1b0c473c8ab25491b0e1ef8f3d0022001c3b982cb01da4c8c17e82a70cd6113c8e391c911ce01b412086c31d163cd4326804504e24922991c66b089e0b2c3b980ed097a215c429885d237222744579289085e05dc39e8a1d09fa0f741f185d90dd212447a095b71e8d4aee79c82cb0ee6095c076845125763d249d9885b26460bfa9d9c895100a4a24003806ca64719ac47492fb86e21b1295dc2cb01da095c228945304e63cd2952ca1d24d7172c27e525b85fe0f34799522585ae130421d843d0a9215b42b286691e8e3d143ee81c10e7a179c46188faa0a3007c3b787711e863ce416e890aa09319c41ef84cb0861026e04d81aaa08b0ee43f5874328dd410e8218f0308a242ca821c44508963c82813d5af20171684b4f4fd9a2d2013409b4fd39fa60dac1b18cfa9fa730441b88c469f8b16642cf8de0971b2e341ca8b3c9d9315743da4ea79d4e3b240ad8fd89d4f05c47534f9fad4e0d627ccc16b02b63f4a7cad2b31f7112667ca8fc509323d0a7cac49d09263d027c9c0e7244a3a5a7c3c6e30f253c5600e843c9dcf17e494c4ee180a2107a76fc1c303921702454c4931d2e1bac454889f08f13a5e249978a94b31eb41ad4a21808a01c24dcc313062e1edc3de8b2293470b44952499f831250b23a0c7412f1926461c781cd071126365728125153126260928123154125862e485cd14e5046608c818c929b2f5c2e88a8082c73e1c0b18e96929311442228f069287116c85e493f8e221f54942874320161fa43c985d70c36270a424c5d10ba6366a35ec36512c90c8e31c874914b21a3a0caca09072a27120c9c1312b01018e4cf857f1345007e031808701120c8c76f8193129a607c424893f137226d400f86bd034625944a1819504460a244c4493f8646007c4a6822d10920ddcc0f864d03260c8c03189490d7a089c49f48498646212400f916890932534c0f81931dbe0c8c03180c9018e021c0448991136a4c0c00f93b32602250c424819506e21bac4ca8f992b0a) (q (ReplayFast.packedGroup 6 0x44c79881b9005e15b42b28f471e8a1f742f392351e8544e60898f31010202dc0dc82cf1e6a015c5a08819118a464401791391e8e484c338843f1e7d484e3ee8393059e3cd408a8113016e00b439f86e907924dcc79b5139859e3cd40898f31010206e45a0802f252a3cfc33893ff224b49a412f98771e712d0608a8113099a132c2638f471e7e3d0489c979a91ff3d2c0898f3103720e4c1678f3500ae020408b8115016e04140168e6b0f6a19041e48f3706f223e4382c705017123e608a8113005e133426084cb1e8e3d0c79f913921f11c168cf817c87930e2c15242cf82263cc40408117022a02dc73583550f6a3cec0dc82cf1e7e0164382824f105619047a588f90416132c79b837911fe206443f9267078a0f1c1e48f3927ee3cca47fc20b1e6e00640108027038a036407380d700e23d0c2678e8b1e8260b43758b408e0b044c08b8021004e071438280d901ce035c423cf43099e134c2e34705805a09541678f3f00b2044c79883551e7606e408a81171cd61ed404080b70e0a3d2c4238f43097a206443f88ff078e4b9c79c48ff837202dc016926707363cdc1bb87012f8d211e0898f3106aa3cec1678f3f005a09543828f4b0042009c0e2975f09aa3ccc06b80fb02d63a2a382c25700b206e404080b70042009c01681c50996206405c887f10b6467c46187051e8623fc06b92a902023ccc79c919d0792211c153926706ee0a7479b48ff9e86132c0dc810509a63d1c3ee921302f11c162658257277e3a2c95d845104ee1fdc3358f48859f044c08a81171cd61ed40a5802f0d165e6c22184dd0b8d0ace34587b484eb11f41bb983e816f09d47a580b71cd60cfc159852f10550ace05b82c3005a09549738f3905923cec1aa8f2f02b6619a13ac2b3016e0b0c016872705ae0b441658f3b1e6e3ce416783551e5e1c1412a827530bd1c16400824f0e221c5cbed83a305390b3e15982d11e6e1c14735833f0a5e1ed2159c0b7059e3d2c1688f3705963ce48a482b32549051e8928146859f041416784d509be138426d8f431e7e3d1c7a09423272a3cbc2a888ff224b44944c25395816e39ac089811706aa3cec9ca9882a8471144b9c8e8a91f30cfc089835507150d0647c8f2e859f02dc1618027005a07141a082a51e6e0b141678f391e7660f4c234341804e0b0c01081c501ae02dc0178019005a39ac1a0852f10561d9412a876b063e0ee4b3d8f3890571a243da40b7805e006401080271e6a0b4c16382cd1e763ce479b80b706820e14a118f35059a3cdc1698f3b016e0e1416a8f4b0a5e610205bcf35058e3ce40e28027058602dcc1e8e8b05a63cec01092cd1e660b3479b82d51e9600b473582a5067e622408b986a816f3cd41668f3705aa3d2c161802d1cd602dc152833f0e025af205bc2d51e96136c7a084df1e7e0f8c2708f4700420b3479b82c71e720b4c79d80b7020a00bc00c802706ee0d041c28f3128ce20ac452847d0dd2508ac44c7010f69621e309846701c235c22efc66d05aa098c120883b115e22042ef578d80aa015cbc68f2eb10b130426584c71e863cfc7a0808d1215620e1678f3680cf015c100808301ce097c03392331e62472496998391e8e06f479781132f4561c616c98708a97096c2a5407589be071416f983d002e007c03a8f488503040414051d585be4752bc0c45101ce0b44bc081c1036a3cec79982dd3102620c12b945304de3cd2c41ce6b27ed5e0604182d109965e0402c80e71032464497389271e695e0602c80e71036225c22881c50cd21fdcbc0842f04ae3cbc2a4814f067e045cad99169286d62061e8985a911f0b6c13b832709b247447a0921b111e227c158987f925e3cda146c2d10519474633491d130fb4b9c79a51d1a26e3a2c33484bd01ce01640e286711e96138416f876524da1ba479d987b245e035c79b808904024744798587b80ba4fbac24c1c505860b2cc1e8f38aadf0974ab7415982b23cca075c5651e5d039e07380eb309161e612f9396b0ef442474541c5838a3a2c05f921eb0eb132479f84cd098a61ce7a58f4107da5002c38c2b102a161be152837702f961b60aa8f32b0d705547975869a7de3a2ac33c2711d1503a606980bf0a29039607480e5309128761658a1cb0cb3cf487f8f3eb0c716cc7a2586182ae3ccac2fc15b1d1561761338f38838b05ac79981c527dd616e0b58f32b0b3132c26684c71e7e615e7a397f51e815e062a8842ea733133413c82751e923ce4165877101d20f349bc885b05fd487602886632f0144661588326943b1dc417f481fa43a3cf20d6c061003e035c95182c305ce0b7479b8f351e72020c100881f048203949cc883b035a220423491191e861bac50e8f408bbf0b5413184b909ba134426b873d1e8e3d0c7a0846901ce52342ef84fcb0ab01c4745585389be110ab39c01f30a63cecb399847b08e3a2ac29c2c905ae3ce47a5810109aa489a121c45704c619bc121567381f209d403c55b781fa492aa70c1790ba611daa56c4bb07c211e29dfc27504f23ce43618f48a6f7006c12a427b84f63ce2984d0a31e814b762319225887a0f9479e51af85d6500426f802b01ad207e00f866f0cda3cfc8d78f4a902f205c7a1481d8b7a144227dc37902f903b67a58773098203b433482c301aa152440f8f2f00aa06f40078f3505c23cdc96e88c50e72) (ReplayFast.packedGroup 6 0xb9479b8379015e041404b8832810301ec0408f3905b20b6c79b8f35016620cc05b866926e502de059883300f6020479c82db1e6a0b6479b80b7124e3cfa05bc07b01aa497a059c1131e6201ec0408f3905ba3cec16c8f3706f202bc0828097904605f2040c07b01aa045c08a802f1cd6025c79a80811e7e0acc0a58442810304140898f3100f6025c79a82e71e760b8479b8379015e039404080b701663a2c02984cb0e0902ce0898f3100f6025c79a82e71e760b8479b8379022a0e44060801924f63cec9308f3307960bb413883d31675025e03d80c10032025c12b825b30a9025e07280af00f603540898f31010202dc01780b31e8e133404b8e8b03723cfc81180e526463cdc17193ff1e7506e69058816812f02bc0898f31010202dc04b8f3f0ce2468a04bc0af02263cc404080b700f6035408b8115005e071473581792246025c7a4856508d63d120bcc811102a19a40bbc03b244902ce01780b30982132c7a184fb1e7d02ce02b80e5015e01ec0898f310102045c08a80b7005e20648c880b31e7602bc0898f31010201ec06a802f247e3cfc33893fe8167039406a80c105c60a8479b8f490402441c9c78e8b01663cfa057c07b01aa03040898f31022e045405b802f0042009c05780b5037606bc0dc8f471e663cec7bf9261259a0b9c7a58e8b1e723cd412d80b31e7e514c8c4844b30763d0c79e96a509421712059c1c51cd606b42b68f492242110a03dc1131e6200bc03d81dd1e7e02cc0dd923f1e8d02ce0138021038a01ec06b82471e664aa40bc8f4b2b6e3ce43b984c102ee03640598f3b059e3cd40898f31010209d41c0424782f23d2c47c824689f715b487c427583ba3cfc03d802f2045091e0898f31035e01ec0ee8f3f005e408c1678f3502263cc404080b7004e00840e2807b01ae03640bb91a283bb05e47a58177004e00840e2807b01ae03641678f3502263cc405b86710996077479981af27b9077606c926125524454a298e8a82f305dc0138021038a01ec06b82cf1e6a044c08b8115005e39ac0bc85e51e8209d40ee87b50e023cdc0a592331066227c12342759cd6045408b81790bca3d0433481e504ea3cfa0bcc17900f602cc79d8117022a00bc73596d70ece19a40f28f3f04ea3d044ec87d884eb05dc0138021038a01ec06b80d9059e3cd40898f31016e130c9ee81af1e6649849549115272e3a2a0bcc0b31e76044c08b8178848f1ba4320847d30a60f8c79f4177804e01ec1678f35022e04540178e6b07923d240bb91231e7d05de01381c500f60b3c79a81771e9649a479c983d048d05de0898115022e01ec0138e6b059e3cd41e48f4925fa02cc79d817702f31f9c2e041778ed21e1c12c8f3880f70b3c79a805702263cc404080b7020a12e40bb817900f63cfc892827480f705e412b82cf1e6a05dc03d8f370972030c02b81131e62020405b84dd09ae137c7a38f411e9606ec40d88a528ca4fc4123c25f1d1505e6089811702f23cfc26e84d70b8d05e60bc8f43059e3cd40bb807b1e6e12e402b81131e62020405b8105048e09d67a584e109b63d1c7a081bb07c602e440d919f114a5382123c2010972044c79880b700324e3c338883b2646225c0dd82751e8e0f8c26c8f4082f305dc03d8f370972030c0598f3b059e3cd40898f31016e009c268923709a63cfc7a58f470ce206ec99141778226045c073884680f712e41678f3502263cc405b807b037606bc7a38f3309c2137426992611e963cfc7a18e8b0ce24454c3c407b8972030c0598f3b059e3cd402b81131e62020405b801901722064448881b233e464446291b9114a05e47a5824709ae133c79f8f430ce209d400883df271e3cf412b92691e7213ec37481770e723d243b6807b0656620474544fb820a00b4c37427581862404c28424782263cc404080b709720b3c79a80570172467c40d88a502f23d2c44891b90186041400c802d1e82091c152837728ce3d1c26e84d31e7e3d0c338921b30a1091e7a084b9010202dc02b881b114a1ba480884b9005e006423e847b07c2124420d8f3c82f312e4082802d09be138426d8f3f1e8e3d04a3383e304e902ce0bc919f0166044c7988393022e045401684fb048e3cda27dc1b9020a13ea1e4c1c504ba098c79c983d1d15091ec2083c883bb07747a384c91e7e461cc2941dd9cd6077479f84bd1e86091c2618f40848f228c28493690f6907762b6985282f302cc0bc81131e6206e41678f3500ae020408b8115016e00bc73580b9048e3d1c0ee84bd09763cfc7a0856d03ca5e6a0eec02f022a045c05981131e6206e404080b7059e3cd402b81790172009c01081c50972035c1238f4710b220dc1c9802d1cd63d0c954924301f63ccc79c8e8b0796096c17f876d03ba3cfc2618f41114619a441c8f370e060f22451c7650bcb1bfc3da41dd9cd60772123ce6b09923cfc0eec1e5252d05e60108027038a036407380d709aa3d0a059c1131e6206e41c982cf1e6a045405b81050042009c01681c51e96091c06c80e701ae3d0c26884d3099e3cfc7a38f410ce21f7405988fb11461cfc49786e907923cda059c0e71e86134c7a380b3233e230c0bc85e5031e18340ee91291e65091e7a581131e6206e41678f3500ae020405b88ff1682206405c88912322230c8dc91390a92484c79f86710862004412352138a92))) (q (ReplayFast.packedGroup 6 0x3cec41c912d2261002603a8f3f226e3d2403c8f350cde015c7a58009003e4984799805b038a077c79c877504ba3d0c26a80d705d63cec1e583d316a1077e03a8f3f00ae3d2c00491371e92007c9308f3300b6071413a82df1ac23d0c06b8f4101ce12f422784e107c63d1c2158615237222ac13d84f680f3015c7a582e92d8501d60ef91371e92015c7a580751e7201e407d8f430eea0304b618f35058e097414888ad10b63a02148c1df226e3d2402b8f4b00ea3ce403c80fb1e861dd407284df052210f20ffd8431e5d077e89b8f4900ae3d2c03a8f3900f203ec7a1877501ca007c02d807b0cd21a3479a82c704ba077c42b885d239222bc12081ff008600cc148c3e507da3cf47a0845b1d2d077e02b8f4b00ea3ce489b8f490d1a3cd412e82c700f203ec7a187751d01015e00491371e92015c334866d0cd63cd479f96c3018201c49408f1480af205c02b8f3f226e56bc7a4405783be015a13dca212565077e0618079801201e202bd1371e92015cc2e8057226e3d2400f81c501f2489cab78f3480af44dc7a4801f038a015c79a81df1e7203e491341df80ae3cd49308f3303be3d1c13d8f3b03660f2c1d08f4309820a421d0c0092f410a4689b8f490ee20bb439380091e861e644bf897d230509ee89b8f490ee20bb43938009003e498479982e7138e3d0c3cc984f2f1a130413d41dfa26e3d243b882ed003e6124393800924c23ccc02d81c5099a06d40ef8f3b05ce035c07d978d1e861e6413dc97f079a460a0efc4cd0fba44c439e889d10a5015e89b8f49003e61249308f3303be3d1c0da827b1e760a4479c80e50ee2015c898429183be3d1c13d8f3b0fba498479981b5099a44dc7a4801f3092016c0e280f9245e3cdc41c9323106e20ec07388c311023d0c39e873f0eda1bac28a8f410c1a229cc17427b899a44dc7a4801f24c23ccc0e288eb1e720b74c1e41dfa26e3d2400f984924c23ccc0e281df016a06cc0d78f3b1e6241442db41dfa26e3d2400f984903be3ce407287711d02015e02b91371e92007c02d807b10ae214c8e48e7f04823d040ff83ed008600ca0efd1371e92007cc24805b038a03e4917983d1e6e0b7479d88391066227c07c80091f2e077c1d0827a83bf20e441991bb04024984799839505221cd40ef93229f2f0024904827b9e6216ec7a084c727e2449a004c27b102e00241388f34801344dc7a4877504ae4984799807b038a0b1c0048f2f0c2e045479f8e8110ba22bc9c88f4508ca44cc8338f469d030394930925a822b0b1c25e844f0cde49ac45591b9239249ba004c2c701ca095c89b8f4924c23ccc0d880091e7e12f422797ce8013498479981b1058e015c89b8f490eea039412b8009022a3d1490784bb097e615a004c0851e82498479981b1058e447485185490cd200226b0c4db05be60f2493c07b038a053a30bd2611e6601ec30a8617124d2d0625e844524892cee9308f33097a13847a391372e7218549358f48820b3cfc79a82c700b2039c25c80c324163d2c26d84e11e823d1c042942316765e5440c88cf0cde46443ff8f49020a441c7454b3b836a06fc7998f2f24c217947458985112a225c8c888070209278e0da8f32925f3ce4272869909be1e6410184d71e82021426e8f4709be3d2c3ba84b901ca01ec12a825711ce24bc74592611e664e641e68f2f23063e5c4f1492f88d224ba473c1bf0382239a497c053010a0b2c25c8d61102a4acc01a83e5223d24ae1358f490d064b9a493cf4523f63d1a47fc2c7238e472405b48fb87ca039493584fd1e921dcca008f4a82fb3cf401d846704b605f47c9930891f311542309864918b43fc79e481185d21a0c9aa428185023d242728811255203ecc2d8e8a902320447a29263114705c4745485987ca5002408c78509aa14542888f3901ca071430d86211e8e3cccc3a81b511463cd402b825910b219a4462881105d60b9479d8f37242a60e2408c7651022035a462c05b00ba61a2451c1c505d21a0c139935490b303940e2858f02d63cdc745808b05ca016c06b42819e921e1426a810105023a2c28a81711e8a1884c2d48478e460c9a408d81f261e16a436e47058f2209dc1aa94c10e073cec1e292028bcb01ec0e28ef08b8f3a2c0718f3301ca3ce40738f4301b201ec0e280d505be0b6c16c8f4b1e6a3cdc3368263107220ec44b85c71e7e115c16792d707c60f7c2a48f411e7a053c25092ad0c42143a2e3ce8b01ca3ce416d8f3504c60b7c7a5866d05b23cdc41c883711860b7479d93ef09f701ec0e2814f0a9215b44958f468887071406c80e71e86007c0728f3923aa3d2c48580d71e7e133c16783e31e810e5e1e38a1c870322241c0987e8723053c797438187c6131c446842b0ce23cd4334837985c24b6a167c45725110a860e2805f136e3cdc402885b0ffe2274029801f01ae489c17482e71e723d2c79d80e504d21dc42638e7f143a0e5c4d14275820247520acc07b0052005c015808d003e3d047a484c31e7e1a049c3407b80f63cbc0ac8e8b24c26182123c67124d207767409793086106e6297811c82fb1db43b9926d1e95056603d93ee822b49840ac4105816601b205bc25b0a9602ce002823e815f098c8cb91a2812f61b47454081856610f203dc07b01023d2c16f8f3905d23cd412c82e51e6e48cc03d80811e96044c79882eb1e76) (q (ReplayFast.packedGroup 6 0x15e0718f3f00e601d47a480091d1607147a180e708a212f408a8f41243646e4455820d1e6e022c91792271e6a015c0ef876d09f2503c959405780ba3cbc0048e8b00ae1fec1698f3b07a23a8a02bc1b1037a015a106c285022a3d0479f80091d163d0c22880e300ea3d240e2820d1e6a09dc9de8811244e1c3cbdf8f4a841b01cc0048e8b243622548c8825f1071045608a8f4283bf0b641588328822b038c0e2808d244e3cd479f80091d1604547a582df30f6035a0d0c2d9223104560048e8b05aa097c0048e8b01ce452a071c07501d603547a480091d16038c08a927d064e1e3480a825f1e6a08cc15692e6822b0aec95240e380ea03ac7a48e6b01c6424c93e40e389723cfc0048e8b00e6038c7a180e708a21fcc73a807501d639ac7a5938f1e6a04547a084d91e8e5e0479b937f0fb1045625c8f3f00e6002474580e31e8611440738e750fe63d2c9c78f3500ea3d24735847509c64a4c44740e380ea01cc07584b901aa033c0648f49038a0a043c89243099e3d2c1938f471e820a9c0718f3530e23cdc37588fc81c70f8c0048e8b01c610c4449887d27de239c382835505ae3cea071c55101c503ae13e8f4881c7179479740af88a25a7a039c0751e9209f4039407989ca117424c8f9307c25a7c39487ff111211e202bc0571e7501ce03c8f350cd201d47a48073015e3d2c3388f3f2146038c7a18791258243fc0d0832481c701cc73580e305b2472a071c0e700ea3d2403980af1e9601e479a86711e7e19a48518f41098e021416a80091d163cdc10086eb01723cf41f290fd087e5b5406a96f11e8e4fe4153870b051a621c8ff8f4526f203aa05cc6eb09ca131c01d845d09320f8420388a90c9a4942057c78705be0caa039c0791e6a19a403a8f4900e61db43c38791061a0c5c7a58f4305aa19c479f80e7038a62141e280091d16014c05790a309ba3d047a3808531023cec3ee81c10172206c43e8881073a1cec4d183770dd25bdc79b407380f23cd433480751e92038c93e83271e96035416e82d90ce23cdc79f90fd1e7a1b8421e90a30fd601cc1ee8f41022a3d0c960871f0969045626380091d16039c22e8d891151038e03a80791e6a0c140718f430cd23d240048e8b0dc2045479f867123a23d2c15898810fda44043b084db00e5045603a866900f23cd40718f43038a428c05784dd022a137c7a541159e8e3d0425d808501ce0f140048e8b00a60b54c408f3b0fba070440c887f073d02be03080af01ad038e33481c505023d2c3388f3f09a2242c057c02b087901e633492e680eb01d4334987d00ea007c0e2866d0cde3d2c79f82df235901d603a80091d16018479f845713f601d4030805f00ba1a64a19835a80eb0024745826b00ea3d2c00f869900123a2c0e2811501c63cd434a82d500f248bc06b8f370b8e0b7404188391e7620dc8e488c303be13ec79792ad037a616405741df80123a2c231846b1e7a3d148e7985925a63d1a071c11500ea3d2c00f8699038a489c25c81df1e7e1fe41068f43099e134cb398f411e8e002474583e3059e224c43e808508ae0b6c735824f11ce1fdc07193ef1e660d5438193f6841b00247458457003e01ec735820325423cf45a0803b112e201cb4f41df897201ec26e843508723d1c0ef803504a2447a0efc0091d160b6c00f81c512163d0c234876f01ce5a7c402880711d222bc36284fd0f9618343099862822b0454c3e4177841a095208ac0751e96007c0048e8b038a0b5403c922f01ae3cdc2e3883923361ffc08a8f3f099603e208ac0091d164b740048e8b02ee01b203cc2d5003e002474581c501aa12e403c80f91e7e242c26e84d71e863d1c7a0876f08d252342ef81bb038208047988f3b1e6e0e1495f40f988ae4e5a03cc0091d1646dc2214075803e071416f80d7038a007c13a8f4300123a2c26d8f4109be3cfc90d8897100e22548c884e11e8e12e423480e700ea3cd403c892b00d901e60048e8b00f639ac001803b1e7a080c9508353068101d600482431d15015e1e88f3280130024334807900ae077c79c4057902e01e4004866900ea3cfc02b8f4b226e3d2400f805b038a12f4227877504ba0ba406b84db16763d0445583e3306901e689b8f4901f23ce413380791e6a44dc7a480f91e7203ec7a1877500ea3cfc22784bd24c23ccc08a8f2f0c2e49ac456885b2262613208ac0791e6a44dc7a480f91e7203ec7a180751e7e113c25e80090cd2016c03d811524d622ac8dc842b16820f8c79e8f41008a080cb7641158012015c7a580791e6a1a2407d8f4301f23ce406c80c30cd201d479f91371e92498479981c51cd6183430a8f47022a0b2479d87e7069e5bd430541158362113c25e8059022a2234467800d085504563ba920c80f301d479f91371e9203ec7a1844f097a03e479c80d9018603040048669003e498479983c9058e09ec08a400980ea3cfc89b8f49003e498479980791e6a19bc00480c10186036407c80fb07923ce47a18115058e12f4227827b8c2e4f0cbca400980ea3cfc89b8f4900f23cd433780571e96007c9308f3300b60714004825d1e7209d416f8d611e86035c7a084bd089e13841f18f470856440c899425d9e6a01d402b8f4b226e3d2400f805b038a097413d80d709aa04147a1427ba26e3d2412e80751e7e19bc02b8f4b24c23ccc17282eb1e6e) (ReplayFast.packedGroup 6 0x1cc95680731e5e12e40368f3f00c2002474581c530b23d2c04b8f47097e13147a18f412352428c0aa874d24ba3cca04bd8591e9601cc79780b500da3cfc02b80e50012158404b937d258901ce0368f3f00c20024745805700063cd412d807b038a39ac0a7856b0aca15b47a28f47097e13342628f431e963d04140815907da46a423582e51e6e48cc8cd87ff0a96203c01a8f3d2d4e501c87f406d80f6071403680b500e501b605c806d1e860024745805701ca000c79a82c704b602cc07c82811e964e5c2258f3d048a20ec44080e325b23d04267892901ce1ba494540e380f607142a48145072102e603d81c500e7612c7788072816719c40594073b096017405c84c309923d040398f46817301b47a1805700063cd416380091d16096c07281dd048e02ce33782811e9501ce0368f4309a6002474581c5235201cc225983b0b7a143a039c06d1e86015c0018f35058e0024745825b01ca514c7a5828105ca19bc79b88391076466c44b87ff085a001c2a5406d8846015c0018f35058e0024745825b01ca07148c4810508a212f47a593970cd219bc7a4806d1e6e022c17280d700ba3cbc039893b00a6224440a91c9016501ce0de80b91e7501b60018f3500123a2c02b825b058e12f40728451272e19bc7a4866923123d2c211810500da3cec175807301723cbc9488089011a3cc47a081bb07c63d1c3f396d711fe1ba4450847c817339ac0df8f4722aa49b2039c0031e6a080404184bd00123a2c02b82c704b60394029919280db000c79a8201010612f40048e8b00ae0b1c12d80e500a6464c25e80091d16114402b80031e6a0b1c12d807b038a06f4797823f1076466c3ff854b000e053c2a492a680070024745805700060ba47a582e71e7601b47a180b91e7e1b0c7a482ed257601cc79e803b04ca00240758e8a817301b47a1800305c23cdc1748f4b01aa015c07280091d16038c4f286851e7a428c7a082730171038e00182e91e96015c0368f430ee60bb40048e8b1e921e64134846916d2093485180e281d702bc40283c710b649fa036c05700060ba47a5806d1e921dc40048e8b04d20b9c79d82e11e6e017c03d820301c6051c5208f3d08c603ac5b4907921462d943358f3e828f0024745826905ce3cec1748f4b01ca09348518f3f072e115c42d93b281d7002474580e512523cf4407880510b6210a071c20300ae0024745826900060b8479b82e91e960b0c06a80c700be01ec7a086eb0542203c79e805100660f941f58f3f0e1e115c3358b67049a360a036c0091d1639ac0368f3f0d0a47bc91a83f12bae0d4c9f7406d84e601b4039c203243901b600182e91e96015c07280091d163cf401d844b00e63d041c087ff04ca01b2039c0091d163cf4225803b00060ba47a584cb05c23cdc04182e71e760b0c02b826501ca002474592d11029019e07390791251000e02f805700123a2c0e280031e8646a47a080731e7e0994033407380063d0c02f81c509a2035c015801f1e921a1491a406780063d0c02f81c508ea019c7a384d3136e035c79b801f05023d2c3758073003e3d2426980091d161454c1d827312d901ce00f82811e921e2c385827312f5019e0018f4300ae0024745806708ae3d241408f4b11ce0b2c261808501ca00247458053112220648dc887f00e6247c79783551e760f1c9014075859618848e283c505fe1db4394850d092211e2033c4c3010a000c7a1805f00ae03940048e8b00ce3d241408f4b0596239c3fb80738cd24b6a033c05701ca002474581c5003e035c26a8f4b0cd61dc49d9885b11d24bec50e400380be015c07282ed00123a2c02981c500ce3d2400f82690eea11a406b84b900e624bc79f86c31e96138426d8f471e82239c04280031e5e0d54bbd8f3a800715440a389850006225c40380ae80e700247458f4908d2015c3ba826909ca0bb40398f3f0d1a1e641278b6880e719a425c80091d1611a402b877504d203940e286c31e96138426d87551e8e3d0490d88952372216c455926b2266183479981fb078a47941808f37054e4522033c05705da002474593851e7e4b6c33486831e964aec165877300ce099407280091d1602bc01a80070076240479e88950cc6080c42d8235054e0bf2033c773097a0024745845101ca1ffc403888d115e176a02bcf3900ea3d2402b80671e6a1a14973406780123a2c12f80e31e863ce402b806100e6002474581c502a23cdc41c8833237606840758f41011a035c16f82dd1e963cec260806681d7054479b8f3900e620e441991bb034203ac0718f4300ae018403a8f4900123a2c0e284750976019c79d82dd01ae25e433e86810e1e3d2c375897a8343080407580e31e863ce402b80091d16035425c84d709be019c7a08f4b1e760a34c4087f482a303ac0718f431e72015c03080751e92002474581c5245e0684a0784d70eda3cf47a0803b08ba3e4a075cf3900ea03aa071cf39038a01d47a4805709a205440718f3482a309dc16d868526a9038e03a8f4900ae13441408f4b038a01849178f372582124403992a5094612a47a08f3d098e1bac1f08479114247249b9405780e601d47a48e6b1e7e038c02b82810f223d2c28881150362054424884cb00123a2c16c8f37254a128c2548f411e7a1bac2258479246210aa0d8c3e307be20747a04115a1da1442073c4a10a21)))) (q (q (ReplayFast.packedGroup 6 0x552437140f98f6e1f44888835706b20f549de96ab039503b613b83d481d71a6c31789a481cf31fc3518c86800b017c00240e59d663a9a071c5210f7e415c2a2857907f254e205cc51f2fcd02de39486a50eed02d619d90072cda5c2c9f940b38d6a195a04bc1d50c15020600c812701e101ee38b82990e1901e60198649053601d6243927280e7029c06080f5228e0a7a036caeb0ba26052033c03321ce58c202bc7150e464b7a01dc7232d39004639486370211003e750815f02e205a2006c2eb2595002ea0a92bd282e3642004c7610ed2136c38640078e2a2002000c0013095001610192a0800708f41ae400180060024745800101fa616a000c92700023cfc2b28f4500123a2c0038467000a3d0a003c92700023cfc2b68f470aca3d140048e8b1e72002c79a800301b223fc45580051e8612fc30984f709fa23ec93592b30ee661cc7a44005924e000479f85651e8a0024745800301fe05b479940019e72002c79a82c700123a2c12d89270a9200043ff888d2336001400380b3048200442164007924e152400087ff111a001479c800b1e6a0b1c0048e8b04b6466c7a184bd0852004411f400580021ffc79c800b1e6a0b1c493854900123a2c22884551e863d140598563000a3d1a000cf3900163cd4493854900023d1c2b1809680030b1c0048e8b04b6000c2648001036a3ccc9549115015e02dc00392a71075000600180d900123a2c02981dd01663d0c228800080173ce44938549000603640048e8b00a601ec1aa8f3b059209940058f3f001a1ffcbd1816b1e8e3ccc26488e725524454000d089000202ba006c00b1e7e00247458f3900f60d5479d82c9124e152400180d900a622340068f4908ae05c47a291fb1e8e13244739434801b0d5479d82c906a6249c2a48e6b001a19a433f80050f6a15a47a3400d8006030496d400b86a6249c00180c31cd615ac7b28080800b1324446800301b200247458053085e10c4228800d2552278c467400380f607140368f3f0016000c26e8f47037e3cbc0a7800b00da3cfc00184dd1e8e06fc797843900e9000e01d800f1e8601cc0368f3f00c2015c0018f35058e0024745825b038a019c3ff919b246608fc1228f37000a19a4045979b02ce035c7a08f3d05ca01e47a540678076003c7a1806d1e7e0024745805700063cd412d8067103d00ee0368f3f00123a2c01d8565308900ee0048e8b00ae000c79a825b001e3d0c0e2806d1e7e018401d8f3b25463cdc05a86691072466c3ff80671e7a002c79781b7037e3cc47a380890ac2035c028815c816b00ec79d800b001e3d0c0368f3f00123a2c02b80031e6a01d479781bf1e8e15847a290fd02f901d60078f4300e601b479f80031e6a015c07280091d1615942b68f451e8e119c30990a311fe3d0445584f711f64aca01dc00b00da3cfc0de81c103fd002e0078f4300e6015c0018f35058e0024745825b01ca01d479e803b08ba019c40a87ff001647ca03ac0751e6e022c0078f4300e601b479f806100ae000c79a82c700123a2c0728053038a0f9405a8891010a3d0426b92a301ae3cec17280b901da447205cc06d1e7e02147a084d721f902d603a8f370116003c7a1806d1e7e018402b81c5016a10f495180d708763cec17280ec816b47240368f3f09ae3d0404280b5087e19a405c40b580123a2c029805701ca01cc0018f35058e01b479f84d71e820214409882304b613747a392d510a6003c7a184df1e961dcc17f83c500ea3cdc0e280b51e76038c3ed8ff506ee0e1411f90911e61038e2a4805700063cd416380e500123a2c029807300da3cfc26b8f41010a206c44088c704b6003c7a184df1e961dcc8e082a709ba3d1c06a80751e6e39ac2f3873b1e8a1ba42ae97e8816b015c0018f35058e03940048e8b00a601b479f84d71e8213747a392d510a6003c7a184df1e961dcc9cd407580e6015c0018f3500123a2c12d80e52505019e01d845d2d3d003e039806d1e7e018402b80031e6a0b1c0048e8b04b6039402981c509a2003c140801f01ae0b9479b808300ce224499191c70cd2203c4624067801e01b479f806109a20714140801f01ae0bac033400f80da3cfc268806100123a2c02b80031e6a096c0e2807500ce4a8c79b800f242a2282007c06d1e7e13440718669087a0f740078f411e960714030807500ce4a8c79b86eb016a3d240398e6b08f2124490c851081c7003c7a08f4b00da3cfc26881c500c201d403392a31e6e1bac0018f3500e6015c16380091d16096c41c88331076227c44087390eda1444248847a80eb003c7a080850172015c0018f35058e03940078f41010a0024745805300e6206c4528f4b1cfe214c0368f3f09a2096c0bc81c50cd210f4be288f907ba3d142b28f2f02aa01d479940b980e6015c0018f35058e0024745825b01ca468a05ac00f1e8202147a5806d1e7e1344039805700063cd416380091d16096c07281c50cda06b48d180679e7613440e281bd038206cc7978f471e6621042b6910f0c3e1f4c305400f80da3cfc851866900ce3cec0368f3f223a01cc02b80e500063cd41638549001e3cbc2b280979e8a0024451406780da3cfc1f684d100e601840048e8b00ae000c79a825b01ca07149518f3721f2428c33480671072163c79e919b00761ffc2a584611e8a1594bfa8f2f037e3d1a039c0091d16) (q (ReplayFast.packedGroup 6 0x598438c8c770e36310c61883bb26a231fc317934311ae24842bc91708cdf1ac4618466d842231fa335cc8b0f7e1ad42d087cc8bfb2a6c7eb85e78ba2314a2f2c9290631177e29181a12c61130e2e78c4287770eec2828c430bfa59421ddcc3109860eec64485950cd5130e2f384c30f261a641dd8c890bbe246c46985e50dae1b4463b8c3118fe18bc32784010cd717f462945e596660eec2c7c3731911130e1dd8c890bce175c4d889b50e4e138426185790bde322c87586990be21e6c2c7911a89871c9c1dd8c890bce175c4d889b50c56130c34c85e518c217d42fe8c8b18a647ac87545e58c5626d44d885e709861a6439383bb1912175c2f290eb0c2717bc64545e587761794644458fa2ae0c7c2c745fd8bce45d21ddd31922ba31842fe85a918a6146c618861b0af2179c2eb8c7f0f92109c8b688b9117a234c471861307761e4c63b86990c5e41a2309cc7f1862186c2f387270c2e31dc2f786128c2f18bc34f86728bfb30c42fe906d18ed184e36a83bb09c247f22fec7cf18fe31842f389b1136a109c93b85fd1886141431584c30db62ccc2c5806b02ea3c3a2fec7cf18fe109c34f862f07fe5e9c46c889b0faa1b6c599858b2e29179e38c871b0e3a31dc62185ef0bce17ac63085fd191230c41ff86130c561f3c3c58c7f24ee1a7c21390b10c2b45dcbc346138b5259422fecc610bfa322a059c3ff016517f63e3871918ee1c6c6218c3107fe162405945e78c3a17b438d8c430b9e174c6298a9b20fe148482b819b0b8a0f9c4ec45e58b1230c22efd33d191617d4a208c60828f051c85e45db8a4254b489745c7a176144431145bd882e601c20e45b78ca22194250458fa95651dc599836f183915d62ba8e5b0e66397a2bac72b0e5e39622aece5d1cc61ca473045518e3e120c20584b48a9718dc399867489fb5c9c24580d709f71804b63424785ea091a27cc3572fe60d6a27bc6410c8a0a92023c487281214bc09b804f008e4ce2271c5991bbd133e31794bf27764f32266c72b298a4d22265c70d0e0e0b943b444c98e5e03aa262c5a10b1a16646a944c3a58e1e6a260d5e72bca35542c58dd2897f14f41c044bb809e60da254c52126061eec98585a30bd65c5c07097d9021a15d42b881e10ade0ceca0390a2894f216483f44a186620d2207cc33b074603e41c34495830e555223ed11123f61fb20bbc35906b60b9c0bb447b83f2058a22bc5230a4a43da221d7751d0910c63978406885f0ebc0d9442d8666576a215c5ff0a4e40221f1c8d310c21e8c32843cd98c23074604839523bd0afe2b181ca82f713840ea81a701120f8c15f950b02f61f5c1f181a70fce0bac27085bb030e3f8c95f83da82f70afc1e681d50fce069c1f181ab021a022427085b907be1f640bd87b50666542c1ed970d06365de43898232880f24243f243ed825e14f4abb42bf8fce069c1f181ab021a0e4c3938015057e1a641f6842b0b7615342dc93b70af210b433d8f172da2455409d853d263a12c4763840722fa21cc530442da4da1e1c1ed442b83563c5c1f187e703560afc1f68699017a0e4c27087270fb2455425387150a2218ac2bc8ec7080e45f45308a1709de280a203ca65140e13bc50d43ed817a1f9c3db902107be129ca1f871724fa0f6a15fc06100be1f9c17584e11e2e0f6c1e582be87c70bac0ea87e7034e061c1e143df8fce138493690a72dad05eea02817b00821e043c18102879b4bbc7bf43cb8f061f621e4c1a10c96454c00d81348743148424394090a8901ce31d80752672081402482b500e50e7e1d897df0e9d0e762fc875d0fd10e5e3e488b711ba4b8a1c8cf01092a3bfa1a0cf4d1fd10c06180834116e90e0602794f308390de67b2843a86ef006c016813686a70304aa24341a5ca0c041fe8b62865304b40939404861b013c93a4301a8364b9217fc98d02460484628404b809649d217ec72b2c010b86262847685b302bc25e93ca85af013402481a8859f0a24acd42c9822253aa157c6ef10ea0dea156d2472dae0e22150c333253a58d2148c71d22e90a367b2843e850314bc29690f684d3602c62d400b801650a413486b50d523912134d42904d2394213dc5f12d8d09d638a93a684d31934a149656816702cc35a947884cf00c414e82a305ca4fea132c6cf2ec5097601680190469091e359872f282250e2121c2af0ca109062788776847f1d0c3f5420d87460e1c100c11306b107fe28f85232e6d077e38e83170f3507763a38f6a838b10442a241bd86660d64115814b006506de32184370d1d06d6415835a83671ef4199916907aa0f5c1ab804d25d106c61d7928e835b0bdc7e388850ef10686017801d026905f60be8123024a2a720becae9024231520bcc5992ffd05b60b68f8d02ca3ac20b6c15302b63a7a0b4c1691fb6056c765416982d6055c75a4167a252182a0aec7b306b1056627792ae8213109c33c41058a4204240448159030a03e4082835700be05749a685b32b0e415c027840d205600cc12486e482bb3f5432c8fde82b304241ac835703c20de490b415583960d620a8c0d104a904261ac83570cfe072c29396f52b66603ca398108828f410c22e8f0e82130d649a680f901120414127825104a61a0c34286e707ae0f5407e95b70f1a1f643d58109242e51bc24592c28213052c51681f10bfa549a082c0f90dba) (ReplayFast.packedGroup 6 0x172c2e485cd1886314c54d90310a3e02e402681290ac25accb1f83ec836f00d463694bf0e5e24d487587fd0af2164462980b90482310a073c2c31912321c645803518da06dc63f80e70e5e2fa487541b7858632240db958b05d106de31c81b685d3321c01a8c6d0846158461884f30b3611b42e483f920fe314a161cc87006a31b464582c318fe52fc39789350ffa0ba436c8b3329da30c2174c7d5006a31b42d2882885871b2c16185610fa90b0e31c86cb036f4e8c34782e909850516643866f18c2321c01a8c6d028a06646298c3109e61674035858f2aca06dc1fc95f0836f55941fc8656833300d42e48c6c828b321c0a28c7f18c200d46368c8b186213cc8a28727190e00d46368c3109e62ccc4d889b50b9617242e68c4318a62a6c2ce81990da63224496933d0726248449187fd119a1df430c82ed03ae078c1ec41998a3e53ec3dd81b729ce15841038d76828b00d46368c8b29865f4a01ac035153615fc64491110b52179a01ac0350bde15fc64480352eda0eec6438613166615fc6448c310d7e0b0c31585790b52169c6298c6100d60664239814506da30720cccc8b0afe32242d38c610f8e00d42eb867d117e24dc3f183930332403460e4199872615fc64485a918a6322c1ca8c090676066233ec3bb190e15fc6448c3109de310c64585a718c21f1c2d48c530a3615e43db80350bae154c2aa84450cfa1f8c1c9900d183a0e5460487d90e46593233ec57f1912169c63085a918a6146c2bc89311162054c29a43d987b23072309c2c30afe322401a85d70776321c3098c612ee6169c2fa86d90da618ac6458c7718fe1394be94613806a184c2bf8c89287e1f6c2a48c310afe322401a85d70776321c3b08c7f24ee1cbc3528427099e432436c8c768bcb5e0ca5f42c3806a1874161857f806a15fc30e867d2cf21c0c2f2977d20ae1b122f2c5eb006915fe2bf96790e0515fe1b88c1d006a17940a081d30bd631840a7857f0216415c62945e586e230742f28c8b0f7e00d41dd8c870af21c0c0a08563057e47ec630857f0216045c39c8c530a8a1e841fc8c312b1617b42e294d92ae2246c9a98c768e7315e438181410bca322c3df80350bae0eec6438555117e248c0a1470386e62ccc2f280350776321c38180e70d5e453c63b970d2ad51c0e1b98b330bca322c01a85d707761c0c6434735a3e240322bfc57f0a36179464580350bae479c4454703925a43ac1c9872f06ba093c63f466b8496093c3b245e58bde00d2261c4e10ecd06662e896331535023e3919174806b19ac64584c319121efc04785790e0631dc01a8c43016630c201ac08f0332168c2f28c1d26b61cd459980350776321c3358c8b0af2130c64492af18fe502c29098210396453c4d889b5039a0eac06b419998a6515c2f28c1d006a0eec643866b1916066404785790986322499e89210ffa1df417691a08e6b130c2c74703898632243358c8b0776321c01a808f0af24abc63f8199267a24843fe87770e4e0dccab58b3283330eec26181988bcb130c1b88c888987023c2bc80350cd6322c2d48c53098630c41dd8c8720421c7c63b84010992582c2f246c38fc2145c3bd44738b9e310c483889908e611c41fc8401084e31dc4108c7e8c6b1c8c81046338d7e1a942f2cb33287e31fa2abc1a10835023e2ab8c1d30062a6c2e88623011e314a2abc371058744446444199ab1632220a2d78f07b5050ea6c8c30811f179483f403589ca1b0c62986230c4e16a4644867d09ca1b0c62986230b52322475d86c318a61eec1dd8c87186213bc6218521063200d408f92c90a8900d61dd8c870d86314c2728623186213bc621935b0c4e07ac4d889b5153616a4644866b191615e435d85a318c21f1c290982101ae0b0c18c911d2816072c0b9933d123222dc48d882d11a613d427481d7135e26cc0cc8703011e151425b91b12faa1c7c09a8c77006a194427287a10c6618d40098557088a3faa009c1450286004a381c7bb25911b0e3618c4328ae19ac64584e50c4e075c1dd8c8703e230741b88c890f6e30c48768bbd20421c7c63b84010d62593460483951f8e1a2444146c38776321c2778c308cd719ac4d889b50d8632242d487ed2eea314c38185cf18861c161e096448e0719ac3618c890b4e31843f487270b52314c61887050e06130a382c66b0d8632242d48c532eea26c44da8fd128ad1c0e3db83bb190e0e7463f87c9084e1a9441a8c770c5e100430b91b30c9d1b0e9a38eba8cf34fa4a6c466b8fda26d44d890bb0c4a188c3f485fd89aa00321ddc3bb0bfa19e43358c890fd21f543c286228cf31b0c62985a90cf11b0e36184c28d8b515c62945fd8d8a30742fe8c890d86310c1dd85cf0ba6314c54d85a930051b163628c7f0e06322461883bb0e0a15e42c585970c4631846298503144e43f4ab2470598fe1c0c6448c310e0a1ab414b8b328e0b31fc3618c4318621c1438c86d52ee6318421396512ee616a4b9a843f21891c163618c430776173c62983190b52554a381cc8b0d86310c61886a90b424cf448d902b11a631dc31793428d8b1b0c621837119121b3c82e96508d873e8433ccc890cd73aec2fec66b1536174c2fe8c428cd719ac1dd81f12a1a310c2e7917518a519ae61887190e3631dc62183ff0d6a19e4335868d92361a2646986568cfb07c475d46798776))) (q (ReplayFast.packedGroup 6 0x3f9a412c825035522be7188e36847741d411d8356906b20d456d85cd1b6122b60459448870707341c181189157114451d40db81b6514a454c69d0f8254e2051c0a30631211e4239116914f174c2e78abe914b149c2b848a3aa6a174480d48a197e22fe45fd8ffb17ed2276323848d0e1d1bee3d786fb0b89225e290852f026d1dc68688771212922562f685c29127040428a45758a920d0c2c38d748abb15d42ae488f8a0a1e6c25980f310fd222e29185252c59220e1a18d6b0b3a3842440c7b10d2121fe2598f8f095d21f634f862f2f4d21d61df976890e70de434b4865ab3230d2430c75310012176b5380330c924d3242dc98915da048462c411d8f621ebc0a5811c90730dc441c48598d6e1b046704853969e1ad45a24847adaa4f42421c75710010b9e0ae82e7285d20ee06396a71075210610a8221006520ee8c68f9e82475ff4091812118ad1f762d187dd261520e61b18c0a906f0d8c63848358b96174c57f4833aa0258ea416d53d15d9201e29397170bd6169c4034829823245640c64823955617442e48aae9043544c61f47fb8ff62a7c1b88a8a8ff70daca2d47f98ff61fe240fc81f16aa0d9c60f481f86da0d8c59a481d872a24b240dc5050f35203e2f5880e9033149c2ff88072009205e1b88d28902b19fc1ad4813af4a4f12408caa703c62b0a407c527230e201e0f08570900b4da42df47ff8fee4d123fdc36d06c62cba3fccc1906ce2d3a3fbc56303c2461a3fac7d30fe70dacaac47ddae2e17aca7b47d39a5e0d8c63d47cf8c0e4aaa2fec0ff0bf9152e3e2854a820b209c08244cf8d36133a106c33f04191e9638c952e8d931f1c4c543238d920c8a3d1c44f12911e46241982681bf037cbda478b8e2251a2309c02d0c25180e3d786028b2316443e94787892652b20dbc7a9036d1e1615a91628f071f9cb8647818e365f4239fc0372f951cf626d895a8e771f6cb3245618f96158239cc713250d1cc63888e1c8e0701fc7aa46c58a3e5f6233ec02b1de519be29397268cdb0cfcb5e46338e225ac2309c0192d91180e29695b48bcf0cd4b154591a762587a273c01909cd163e3de96d08b072a54b9d45618f7e4db22aac4c52ce1153e31e956688db0cf4ab144558d6a541a1ecc71b294d0f361f283ef0a890bc688e940309650ba60269164858704d409c804f20fd0a360268033211e08e42069784848318842a285ac828f051c8218455089a111c7804147828e090423084591e19090685684671df9051e0a390ae836f1ec41464199825e04a4a02416985e21cc43bc40978e4e55aa01ac0351912025c75d41458a42561a0a0c4e50ef9039e211823d2d3500d601a8c6d2b2e039c0a28c8681cf039c0cc8c53006a31b40478bbd012e30740f18c310f6e0414adf8c77299613cc35890e51206243c48690e9110e23341078fc70c320f341c985d70fda322a082d0ed25bd039e01a81b718d902d6ace8764812f00d463680b518c209040a28c8701ce322c0828c89006a31b405a8c610bb20ba4621958b21d61cbc63f87c7012e26c44da85c90b9a314c54d87bb0a420c64b4394fb09061582082c03518da565c05a8c6101ce322c3e3803518da176404b89b1136a1f4488882c30282222c1c985cd0b5a2a6c290831928160414a7d84832d4d05068888141016a31840738c8b0f8e00d463685d9012e05146438c310b5a13cc18c847f02d2055c0ad8153206a3c8c8d88fca858702d463080e719161f1c01a8c6d0bb2025c0a28c870a3216fc2e0847f0906072c21d8c3109e605a47fc854f217d05a628a80fb01fe05a2073c9b1136a5f9205ac2c308e615540738c8907b22a6c236803518da26c44da80b50bba149cb4384830b92314c3dd94fb0ac35a9cb1b45558aaa1584599457f86365c8a2b0cc7f01ce322423683d91536051464389b1136a11cc64594d507260f5c1ea936f03ce07b418480d68aab039c2c744738bfe4d1a073c20f01cd11b61748c4287b300d42e68c6c85870b0c61843cf8c064a621ddd7a707fe57c2161c0350b3a31b20a1c72f2285039e0cc8c52816b175c64587bf006a31b40738241006a039c2a48c6d1916025c60e814307761f8c2e68a9b1272221c49988bb123a24c443880b51812459c1ec846d079e172c62182c306ba05040e985550c161e9426c970702e61712161c2ed04164cc45de82f316660a5c12782c288db00d4636809703c63072161c2c319110f6628c949302b90eee60e8c8b072a02d460442c398fe45c461840b5806a31b42e685c91536314c29080b482870b0c643803518da322c61884f3028506de2e68a9a828730742a4803518da078c1b686191666232487491df2ba20f341c9866c812f039c01a8c6d04820514073803518da050c6449597190e1524645803518da30c4279809718fe1d8493b9161221a134c05f860a812f322c6438633006a31b42798549287e025c46588c90ffa43a43be924123bd025e01a8c6d0c32075c0db8097075640841ed80c3108d050e0a28c87006a039c6368c8b0286248448c89230ffa43a446691df0726562c61884f31df21862174c0350b9631b2161c03518da09062c18c30836f00d463681e307ae30720b3c1c902cd039e0738145806a31b42e585c918863f5c62940e798c2322c01a8c6d136226d4643814518ee1ee41618c8901ce1a640db8c7f0c72) (q (ReplayFast.packedGroup 6 0x8c09888252dcd008e0118241128a01840f8898d080e016c2504023928a0184120898d0f761f6401180cb063a033c05e80150a224804251972b0832186c29c85be883326343dd8023019e5eb483f40618046033c12080cb063a224c4c6805f00ba106409e805b80ba016c0728ea30a7a018220cc023048225144c6840708320f44751813109430dac4cb441980be01741ae4407928a090402e805b080e10642c281312dba16c40f880e48833101c51c80230482032c18e8a611406251417680cf017a017402d8021002a065c0f8900d13424e742c287d901ca0e4c533813b0a7a1f1c03084e50a221b0c38a872b14b901864af806100b63b1c250844508ba3b0a203c0230482032c18e8a6114060bb4067806100be0174010801508320d749ce942f12e61b642c2839307a2299c2b985d70276267429e85a3080e257c449845b1d8d106650189450482153451496dd03e2405420c895f07fa100450b93af149d1536501894500460904065831d019e3abc09888930a9925169d68015004204d42c2492b86d600d22c2c0230482017c02e813d1d450b560ad81571d99036e16a80da827b0f441ae40cb8046090402f805d01960d741e889ac819b17444a240cb819a1612011c023048204f406591a112d616d2065c023027a24ac06580bd0c4207da495c3db048104f64b180cd027a16164958980827b04f44b180230482033c05e91a1032e1454b8d97fb21da161209ec9630042005409e813520ad04f64b18015004204f402e805b001d258e011824100ba016c4b183db0c42262c4d7800e9317008c4b1824107b618843de87d91fe241fa4b5d3b922e9258e4b180232b461ef49d049638046258c9dc901492c70334011898112c61ef49f387d892c709043de806100b625ac1ed87d90c423fc42d096ce8fcb1c5480a47e3a8f2195a011c0cd00be016c4c680230fc6260414191690f76017c02e87e48fc7016c3dd805f00ba1f8c8b482830fcb1f94a1785448fcb009400a866308364ed43ec47e3a2d224aa250c06100ba016c7ad8feb13163fb2011c0230482008400a91a1275a04d2011c98d019a017c02d84a10fc61f9428f916912560a0c012801500461514bd98663011e106a495c36b12c51f96250898d0b66065c495834c8fc712844c68a030a9b153402e805b02da13cc2768a611fae285a250c9a3023e12849d681968943090402f805d06ba0e8c4e6939d14ce0e4c4b980610db24eb42eb89bb0942217c87487e30fca1f143938992934715344c680cd0482018402f805d00b626cc28f89a30b3626c42bb85d706d6258c141835d273a1a641c9892d137d26c612080cb017a26c24d1c54d00be016c4b582830b3e1a644d149b3931a090406580bd032e26c609881f707b526be1208021002a468409b498d931a4eb401080150275268e120805f00ba0d749ce86d9072627d4503498d931a017402d85b5001d263602e805b1d46003c30e86d90b612116030805b1d363ef47dc844b1d3d033612b805f00b6005401180cd1da221143ec8661135e1b9a066c257019a02f400a80231346263480a49a384ae268a4d7c0150046268c4ac8234935b090406680bd002a008c80a83db131b0aec4c683269347005401189a3046126a638d9014934b1f1c8df49a3802a008c42293c69343017c02e8a58933b018402f87270e5e264e34b8a56931b40ac11a498b88ba3ab24c4d4e30c9d261687893c892ff04c42a2497d8e5257224bdc5eb268925e60f1861892cf04c42a346d980c2017c02e942f0aed09069d686d9048258f44dd424186c60902431d3d70fb11b6612093ad00ba017ca1787d112e652dcb45835b065e4e94888869912f24c642d493a90db21b4c43183631359218e1b189a11352267428d87c90c5e10048ca424184821f449d6886284834eb412088639f12279a120c9670db2277c9d6899313a2017c02e802500420054a17911112f2169c2d4813b13aa10740928ea31d360904431497980c201740cb95cb1385257e02e805b12b73e6475581571d81256638e901492af018402f805d1386175c9d6942f0aee065a4a4c7290eed250e32087530d2d24ee13a87af201124e6317869b0c9d24de0f696888d5b013cae646a1926e1a8472386b91b0d1a8635686a11afd24de5b58ba50d3e2eaa3d1c7a31e4a290c860492fa082097c776492b8f661502493c2733019247e383870d05ca5eea3d1d2230f463c4a48ec4272191243608d80f08e5b1cb427487769217030c0554909a3b215da404c3c12fbd0e7e1cf83b10fd51dd60178021101245a23b7c76f0eea426a480c08928fd23fe1d683d691fb1eec2bd8e8891f7214415548f991f25954a0f8d7d0d822e8a47cc8f91b225f0c5d748f9a83a507c3598b6a889311244a14175a21205d41ed42d1a16e431422290ce84e309c48eb42cb85964234168906485970b14165907691d7255c4ac872b12bd021606289cb0785020e2b993d10f66239a03fc08300fe02147b448e9a1ce1512473d5d72e7d233e3da88cb8a5e14b401943f387e64a721a0cf4d06823d4424e8ff291932ebc59082f716ad072631581c90c45231e3f686250bfa188a03dc07b09b63dea24bc5cb0ba6125a45dc8bb19cd23161b8836b183d230e2858796917b35041b18c8c917736441b28c32917316ccaa948b198f20d8c69641bf837e) (ReplayFast.packedGroup 6 0x27162e885cf157926ee00a87ed07823f22454c0151eba17bc29388a8932700547ae85ef0f5622a613d8fc8909f1ef4853419d8e865daa01fc4ff033a22a401f8d570c6a2f5c6ae94df1ab618c41449375109e23c4ad6959b137524262e68abe87671c542439579228d00fe00a88a9007e0ecc2e489f72fc90ece7ae83b28b4f17442e48ac2877b172466f403f833a22a401f83bd0fa2169c340c5c91ac5169e3db85270bfe10ac9b7981d2eea1fb43b286810cf624221dec19d007e152498d42af8c5e1f241de403f855e1e7c0ce88a90946339c3e885ef0b4e5dd4bb587b7007e1c161b18c32855f06743e888a9055e1a64382936b061a17444a6c36315191c160eb830d8ba22a9a0ebc0150bde1fb41c9976b0e4e5dd47ae81d712990abe27f819d11521c143e886990bde128c2d3976b2eea1edc01f87b70bde5dac39387ed072643b4157977506190abe1578c0f0c5e264a299c53307c50c3600a83931eba0d8c0eb8bb4807f17bcb4380150bde1fb47ae83c122d20cccb22830d09f25d64341803e855f2f246078ce306625f8c672863105120aba382c0150bde1fb41c9976b0e4e5dd47ae87b71afa33848768bdb0fa21a640ebc1ad03ae1c14bac48a9ae4a4d740ce9725138a351c66d88a7115226da4e2c5d10b9e2af466c88a906c63092454c5ef2d0e128c2d397751eba408419988a90e4a1f4427c97e325b522a63e88015043e1edc8b4812d04361b8446582a0833b27140ce8d5f115226c62e48d74835300540529207273e5dfc51b81a89153357c45485d1159922a600a85ef140a22a20cec19d1aba277c9a389b093bf17bc4ef49b1833a26c24efc5c91ae526c61b88ce68f3f1744565419d833a1e7c4d889ef134126c62e4899d93ee26823cfc19d0f3e172444ac37119bd0be617b82f917b2087c5b0479f86e2336a0ced35d112a1abc4e284ff033a336c3cf899d13611e7e2f787c10f865dac3f68d591aa61c9c1c987530a4e1e7c6ad49b18f9a24843fe976b0e4e57245eb936b136106760ce899d8af2128a0cec4ff138a22542e8819d002a3d742f787c10f865dac3f6872707260bac1e09645133a0e743a98fd115924d94560499d802a2b1c6b3936f1fa106762e886af0f9a24843fe8f5d0bde06744ce89d986e22a9a0cec0151eba5dac2f787ed05d60f04b2297590d5e1f3448d88d3007e0fe4a9c93c9158e360c3ac8fd0807f451c3b2847f2bee12c40ce803e938b5c949ae89a319b65c946af89c51361268e4d1972493ab173c6a749a393aa27142e789a319b127562e78d50938b5dac25185b10a4e03849b4858e912b355c44a89978b9235b244ac015112a355c4fc85ef0ba22b14454d76b09461fb42d882eb07824dbc9b348959aae173c6a544ff912a13fc4cb8fa1193d225665089c51152173c64f89df076700542f797750fda4d6c1d997c12c8a567444a918f007d22a66528cab09fe32844ea89df002a324c3db89c50bde5dacbba87ed0e4e0e4c2e88aa321da2f0c1e096452eb23f440eb839d035a1a6c65344ff994a13fc6568ca1132e327c4ef8015079e1c6c2f7850511525daca8687ed07f21d441e08e7d096d26ce3de833306f122a62f7976b09464d443a18579194e22a465444ff9366275465089df138a17bc27f85d1154513fe00a935b231e403427f83b0937f13c485949b3995a324c4df8c93195632b44d98ca113aa27644efc5c91945276600a89c50bde5dac3f6936b0e4e0bac1c983c1178606b4b2281d72eb1275665085cf193d274638d9015184e0a5c1b08b5c939b30ac1b08b60938f57cc67049b99abe1c6c80a836b184d1e2e87689b9266208143c5893d854a5f1c17187ea8f17005487689b9127a4cc43d4871b0e8608fc3c582950f2e47343f449c38c825d424dfc36517fd26ee5ae943f1ab126de1b18c26936b23ec7cd49b3994a1abc65549b186ca309a4d7cce70d5e33a24d6d43905e623ee47d88da93470d9461249a1802a5f924cec0150fd20e743f6872705d653947e849978b9e32824c9c1250b6d263632087530e1d262e204841100f126063dd90a692e71054a92496b8b7a451a4b1c4e124ad257e38a848700ea1c2c320926c92af121c03a97b90b8525166af96491afd250600a88cb234e00ca441c5ef0f5e16fc37f976a8dfb5144a4886fd289d218e29087bb0fd21fb4a0583190dfe0e0c3da4079802a106c80b818b00f121161b28c2a906315d43da482586c600d236cd3030cbf15d41fa45858b52128a2bac0151061153600a85ff2a420c6495c93030a421eec09a833526ee00cc9709370894700542f78f5d118e5daa250c0152c59106600a82172c5a191c46744078aea220a1c8c4090a7d090610297cc819b005409696ae80c3536435d959480bf2e941b58b2e80bb042c0a74025ad76053a011c6410e2e5d3c387402187223a3a00ad3ad080e008c98c84070046008400a802500c216a430e813b1d45009601187d122220334012840700461edc02f805d285e16fc4318626804b00542038023004216a409d87b7048200940f886211282211420e865f0fb1033620380230b5203344f8440792ae008a0cbc69b2655033e3309020819b0054010813b0a92065c12089ed1d4607c406640cb8896413a05ec63729350186888802280b73adc0b58fdc804709044a280bd131a1eec03081f10fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10444a687b50dfe17043b281e10369124e02b81f900ae00fc52c84930f7618741a987ef149e5f8caf4415382b6054c7524a618d0619ecbf847ef8fde071c9fe4a4f807e015c52c86dd092618741a991050c0e1eec3b28a610a7246c452787ed038e0d3c0fa87b52b4e02ec026812b0ae9298630e87ed007e015c52c86dd09260d4c88287bb038e07d4ad380bb01ee0ccc52782032db60894af789cc94b316a40fc449380ae124c0fc4a578ea61fc2527c2831da229bc2e98b5a892718743f68057007e0d4c30e93170f76071c24993fd03ea14e4bbe80c3149e1d9489a81b4949f1c5c4e3d0152b4d181e06180d303e9124e8b495a68683181c06b40218682056c0108e930926127474845fb8bf61fb202bc03f2606268402b49999e56056c7fe41d78eb2075a02bd57f00ad0996ac080d7100e48ec1324873932e0992382c48725fd0abe6bf858d1ac9015e02b8873007e1eec4e38a4f0e0a324c4e98ce7181e337c198899917920d9c1078b4519ba50fc67193f5055e234428c88ed059e172c6728a5719b126663828a4f19be00fc3dd90ed0b963362382c0570e0a0d8c4cc4a57a9f629824ccc057149e30ac52c8bb5133200fc4398a570f76172c612836d0fa22c9434c943f185e1484a7d8a61006a0a24394959b29d25722530d017090e1c5452ec1850aea247a52cca4f00ae00fc3dd90ed06c6242205ac7e92eea02d418c4a5786c62ffa527c8730b0a00fa4e3c057138d290e66c85cb19bd2906aa98318921330ac2e58c2491d3072cbce40b180a202c2439c0572b4d07fe3d781fe8b4f092401943cf8f5e1ecc43941d79472201c91d80d682ff0dc46c84057aa3200fe0bf81d7007e0f3c6aa95b100ae2422053c0a709610ea635b869d16c905fe1e7803f03ae23a42d380578752041402b87bd0f5a0e240bf95470fd622b40f6956d020202748b98381035514be1b58c2c83af075c29748e9879e5c92453c8a71a8d005600a88e8915b00544564901802a2402041c0150105233e00a88ce9197005446548c7802a231a473c01511cd217600a885c85d30054174488b802a222a420c015108120ee00a883a88af005422b4199802a066227ec01509f917f600a85fc8e6b005439a428d802a0a3251dc01529050fb600a83ec8503005414041bd802a06f2164c015059128e600a8fd0946f0054a024a29802a58da194c01506510a8600a82a083bb00540ee4a27802a46ba510c0152351287600a92a094370054520400d802a0032033c01500cd285e00a96c4940f00547ea4a03802a5d924fdc0152f0927c600a97f893db0054bbc49e7802a5d7a4f2c0151ec11d3e00a874e93c70054b8e49df802a5a12337c0150cdd274600a96ec939b0054b7149bf802a5c0a4dcc0152d6910b600a842c874b00541d249b1802a35da4d6c0151f91268e00a96ac932f0054b224993802a4ad24a6c0152d4d24fe00a950a91f70054a8148a9802a5172422c015268119f600a867c9033005473e4807802a3eca3cfc0151ccd1e3e00a8f7e8f1700548ab46fd802a43da06bc01501ad00ce00a80328d5f0054873430d8e3a16420ebc1d7061a1bf20ebc5d10d5e00fc0eb86fd129a1edc9ec90a72c991bf6ad386af83ae00fc3de8855138a1ef49ec884f2c99075e0eb852f99b60f3c6aa8909007e268c3db86ae87670cd4aba41d783ae0ecc186c03f061a1edc0d2881883af14bc2d3852f0f3e0ecc29787b70dfa43b4a1e81d68dfb2714297c3b30f6e00fc29786af820a5c92356c6472bad14be1d9803f0a5e17bc37e452f8f6e06942f794512b3a5a0a1d9c52f0b4e00fc1d986818bea5452297c3b3257200fa27fc1610bea413426a85c687670f3c2d383cf0d020f3cb9289970af600fc02b85c91aea35cc0c387c30d5e57dc1d9964d1ae20294a9c81a707f256a4a5043b38766405c356852d083912ee6c88d51128a26fc6ba43cf807e0e7e2f7951485e717bc8044265802a597a0d2d0ed104e593201fc265034a0bcc55f803f100e0e7a01fc2f304ca2afc0d2803f09760f3c1cf44bb957e06741cf42f384ca00fc4c98265007e069417985a7079f00541e787b70bde1fb4bba9351094a54141d8852d0a5e1c6c282950d28c6071c14b8e7d096e50bc9bd841c894b07340c6852f10510ec62f795052d02170a179c265007e06742d34265807e069413282f319b60ec44e8972484cb00fc0d2826505e71e3c239931a84cb13fc01f81a50762265c2e4982919be2f642528d7104ca0a5c5b04265802a27dc4d682f31ade352438d826485e70bcc47d8f62894b24fc42786db13990ec62f78f5d137506960d2803f13720ec21cfc5cd1aa90696252935d0b4e0054252803f07621c6c87a974b079e06942ff8a3d073e4d4424190a30a1207b404e9173285612ec0d541a5876200fc252871b0fb206943c5935d09fe15ec2d585c91ae22f6414496ef1d05129601f83b1094a169c2f79351293e1ffc2d844a5876200fc38d9015094a26c42e4884519bd12962f788a929110ec601f84a51a8e229c1d88cdb13470dc46af49938bfe4d443ff44a5894a27123a1d11d0d2d129601f89a307631e3cb9241a5802a1d0c3889285214e1ea41e7823f0fd21c1c1d885bb064207b40d28937034e12943cb478f802a17bc7ae918f13261f643c7850b0a060ec48f048198b9e33623ffc7ff1031) (q (ReplayFast.packedGroup 6 0x40fcbd4940a8d6f180c42986b7155632ac2858503193e08ccbcb9799046a32a455e46b7955627c4301879310a6140438d850919420eb464386b71a8f0cccbcc8356990f0eb4a3947938c0627c438d869910a6321c55581df0f361e4c190874b19420eb47eb8ca719d304e41bb9797046927c64f895dd19572aac30188530d32077c4f883ad03661ada653c1e707ad3296290940893e3180c4298aab194e27c4655860310a62aac6538ca513e3007c34c978913e23e72653c6990c06214c55581df194e32ae35b8ca9803e1a643de83332f2e0974bcc8a3706b61a443498bd903c9329e555860310a61a640ef8ca58d6e0ccc651d799183d328600f86990f165fdc06b4c9f803e1a64bc4874d01ae0eb40f58f7c8c03149c3008eda991717242e78b72991302fcaf14c87955645a435bc05f0d6a1adc63fc36b1649017e3e5837300bd31de3dd85210f6931b662485cb18e513de3dd86af142d0b8e17184f698c30efc06b4c53876a0edc06b4c438fae1e6a33ec01d0cf930c6199835f039650b260fc35b183b0ccc0a7810b0699223e38d888e955f04cc55741998f5e06642a04c0b8f5e190c42c945898130cec0aa838a809712bc02584b290a72aac1b8885297ef1ebc345857697b71c6ca424bd7819a45a25e1c6c517b52166beb854090a721644294aab8c061a645eb8aaa959749841ed4aab8c062f0c565824f0d320ccc555874926a2508434a4be98d8a168c5edc41b24212f663d7856b0d252f0e3018bc317b22b2c555c24f0d322aaa271c58d09c52f6634c8bd7863a3a345e4d2611fed2f0e12786990e924d445dec6910d2a190c9384acb8f96569c35a87f2958714845614abd805a0cf41ab8acb06b52aae1998abd06ae0d6cb5c81d123ee5962419c5d12a75180e3e5800b0f9623e41b5824f15561f2c00f86990c0620ca5aad34709c250ea5a7d35f1a2d2d067ec83770296020a463c5f5118d2cee2f58a7e95571f2c0058aab0f96007c34c88f9049e0dac3018c78955f04ac0194aab955e2aaa599c31b07a52abe3e588f90d76007c34c824f06d630b4301caaf0c064a72597c371169d2bfe2f685bf3042463c244848b2a3506e60c281b895f30dac63c4aeb8ebe1d7406b4acb875a053a564c36b18e92b1e1b58c5c95871eeca9684aa958304a400a4abf8b9617246cc454d8772153250fca1f152d2af6112821f0f7a0cec00f8699049e0d6c27384a1146e3d943494aaf866645a4a5a84a095571f2c0054aa3803e268254dc66d2dc12a56c1285d115f12a0e55385d319b12a06282803b15064e7a533c2c90f6929962e48c2a94c314a45144a5983e60c6c1ed4a4f866a089489e903313ef043409b49c58d5e0e42453c9c5114d271e1fc84cc933b35342e98ac8927f30ac2e68a8c90371c6c40d48a58b4648423abc5eb11491cd6144948a8b4f0a2417e44d783e24c1439a980287671d543ab80d6857f1d549c084d71001015ea8a83b922220ecc15f942c807f00fc02b85a70bb71eec2ed417f927e303c1b38b4480af015c14b817e927f0d8c1b68b2487970c848af417f82fe015ca1d83af007e1eec1e583d4912b03fc49f47ff8b9a2b323f7c0510d5d169e01f829100ad12962d99056833b1aac6bc417f8b4e05fc3f785a702fe173444a417f807e05fc2d3818f007e015c3dd819d0a4254142f79351094a1fb23a8c7510fd5169ead3803f2a321ffa06dc1210b6d015e06d80570b4d251e18d830901ad169e2d3935d0b9a26722d3c947134106d6be487ea81b7036c88881b5138e015c55380db007e169c52749d38a3e28a24e3c0db222200fc06d805706e22b342d387ee918f231c3f448119afe167c6b645a78a42415ca8285ef29ed090ebea82c281b7015c01f80db04862a9c2d385a9149d169e67489d30f764f7c1b9833520662d14026812b0772087c2a6c41928dd090e06d8057007e090c2d285a90a9a17341b182f9185515361b18a8d05f30cec1dc81552859090e06d81b5807e05fead3833520660ee4a23804d06b215340e540db80ae00fc0bf85a914b200fc0bf85a90b4a015c0da8a610486271c01f8057048617343e889f703b20d8c1b68c2b16c20ccc17c943f043e35bc5ec862f01b614da121c7d11596251c561881106c60db42e58a8d14de2af4199943f043e2b1c540862f05ee036e2908791087e036c099812b0b4e13e206dc6990a8a09fc13e827307f2090c75f901f204a036ca094a6182fe00fc2d48057158a17346b64a59949e2a9a4e3c5cd1ae526be31688ce82ff05fc4e389af149f173466f49af86e21fbe2e68d748dff0dc46bf417f836a00fc98b87ef138e569c0bf8ce719d233744d7976f0dfe24820bfc333007e4c5c0bf8a4f0d3223e4005824f03fe0d6c0e59504949f0ccc3dd83710ba635442f785212eb25dac80483190f6a13943938d8d08ea18b452349d9804a0d724e3c0570fff276456647ef9afe0dc467046ff8ffa5d64bb584e52ec114de29b85d30b9a352229bcac30b962af2249c5450a4a148c115821b00650d4e2ff87fe86230c0c18880d6836b015c0fc861d0fda015c01f83530a6e441430e87ef0c0e124c52c81c7036a07d438a80f70eca569c3dd833322d2298429c8133040e3a3411a453780ae00fc2498a590e46271a0dac3530c3a1fbc30386210f76071c0fa8819017612cc25b83e70a6e) (ReplayFast.packedGroup 6 0x523a570c72b120a24c457087788ee31dc467f4e0b83b257623b8c5d115591dbe3b787709bfb07c4b47972a921b1ed4087890c9bf3087c96f4dbf9c1617345784629833618a20c0cdbf0ba62c3205fc0bf03012dbe6458b830b962dba6facc6b0b9231426f1cc410b9e31426edc3711a6536c670785cb1b4d1d7e2f7839d0fd21d7c51c4b2fa3420c3c58cc72520292bee0c29716865b012415cc2b906592b9e6e785d316312b962c685991bb52a3e54785c90ba22bea547cde30b9a2b92424cdb110922cba542ca8f0ba251323f3c7e7150a2b9a3f3c5d10ba6367235ac6b50fcd379e9478fa902c106260c48de70b861eccb854de7831217126f0c71d1951377e31b900099d3590468e4ae399d22b8a6e9c7af2b3e281a55fc3df0f3127c655f89f11b552b8ea2a8ae29b6321245724b13962617446fe41cd8706073409f834c9b4756f4adc4d9f9b7e173c6fa4d77844a085c576c9a3019a0d3256fcd7715da173c56f4d778ba2174c6d1494faa6617444a74ce98ba2512a1c4c3351e3e0e225d4cce906992c0e1c9931094e32ea42e88a70952b33cc2e98ab092c3609454a8de08d571aac4b08b8295d32c142e98db695b74c2c0d08bc2954717bc1c187ec93a71eec4e948f591ea4f4c77e845b1e1929de4d18a43955e0d32518ca3112611f9e6cf85d315d11ad62e885cf15b51aae2e885c914ed1a8e2e885c916050936060824d2cb11a563a584390d29171e60b85cb182110d61018254851b10d4355828d0d6a1a8a21ac5c70d560a346bb84350d32093cab593a3223a290c3f3831894870a3431c84350f7235dc2e387cb0d56086400f82290d5e35648a085b30bf600948a746a3844e10d455186a28b8f1aac14682270b8d20162f7976b11963a142df475d84965962378c7af0bde2014bb545c7886a171c551974127bd1a8e35186f08d77102c33345c78d560a34113828d0c7210d435d85fb0f7235dc01286ab049e55ac00f875d0d32280c3e58a910b62199c2e387e706b91aee00f8435051a280c3558699049e4e8c31c87b90cda359c1f2866713421aec1b295bd2b111aee52186bb171130c61dc937125d630c26ccc10f026d361604f84b28093012402681aa952318e49d183e52a1120ce4199541152135f63d881769af328f49b4981c917714acba346a3868a0d9445d86a30d76338a3a8c3bf0ea135662068d589adf103c33346a98bea189a21ac36b0d521aac35a828d0d32089c3788d6f2e7a103421a46f19afa1a8cac644358d321ce43dc801f0c72093cab581ff2e6e4e8cbaa975308da007421a80d7002a0b7c37849d58a4a359a378d1f51d191aa635489d50de21aec351828d0d560dac6c246f1851a1aa435582270d6a0dac4ea8d7919011aa614686ab06d6366435486a30d7636121bfc28906fe4d8c37849d5851a1a6439c86ab0c7635dc12793a307ca5cda354c6b51b3236c46ef86a90d6a374c4ea4ddf8d6a374c2e78dc29ba73f941464db19bf21aa46ae4d9b919616fa6cccd770d561ad414687b90d3218e4127956b27465d4c26f97bd13b135de14686ab1ade0dac6bb86bb0d461aac1468d85844e30ba6becc810d5230ca6bbc28d0d561ad41b58d6f1aee35e63548227186535de1138c809ae70c3c8d04d7181c2543c59d4abd957a36b42e78de297132e246f385cb1b3d2e262e495c491771f2c45d86a9171135be3dc86990c72093ca8e9699003e359e10c8229006535862eb97aa8d571ad4355828d1ace08743dc8333003e18e46b04d6b87560d726b3c6b506d6563a6b1c1112e3d2ea65b785d314e529c62e78a708c7f1ec43d787b902ee042c0a780d103a218fa5c4d4dd19011b065cc85c917111aae36087cb0d4e2da43558d848d831b0435d86a91751358611788ce9ab715ac1ad4d598c72105427b4d4986d635226aac1eb0be2189a6a9c24b01ad0c2e18580d69a9b1ee431d96989a930dc46094cb5a5d65a843844cab829605da31fc63f04aa60c2653c3ad194d32a605482c096bb17245ae4ac9a2d204ac37e484786e629b22fec6fd0c7a10b20efd78903be17f4a3946ffa5ce0f5235bc63d108d1406284850101ad1ad6815828c8d3b454c08745fb878217ea146c69d051a1adc56487cb102e1aa437f469d8d6a1a7414686b706e2338a5efcdb717be36e4399863724b21bbc1448cb4994316342cc8dd4993f16642c68dd6965f173c56b4ac99a521aa46704abd8b92172c6cd4aaba2a65a62510c3711a7125c61b28c5e90a70dcc59746038062115600e8234851b180c14683a308a90ea60e5835c851b180c35b801f0d320a344b883ab075a0ea418e97331fee07cc06b850318861e641ef975c8f370dac642428d8c061adc00f8699051a25c41d783ab07520c7442991691fee03742fe879b0e221dac27084db0b85214e35b8aab15921aa4297479f86d62cc2146c6030d3250ec4b883ab075a0ea418e83db0f3203fc510828d22d20374b7f428d8c060ea44b883ad07561a6418e879910a6007c81783db0f3e03fc38d97890d6e1f2cb2c81f706aa092455e8c870b66415c094828c990f147c2bb4abd95562b24354972495571a7435a836b185d1366a0584d9194927c62e78de08303079c0c0933a89f7149c27d49718c0611561ea831d07531adc0cec455075211540ce8b62912b25c43854853803e134444a80d68f27))) (q (ReplayFast.packedGroup 6 0x42cc2348f02809f013c20e40b1816203bc5e491d681df03bc05887bd05be0c74113822522d23f6474691531b310b7e16f8f3d01610b7e0778f3503be02c2077c0ef01620b7c3de92191e721e943688225202a1c6c8b48417026e00bc21f8147114d3ce60588f391e7b405438c8f3b86662ea279cc959016103be79a80b10b6216b436d86d503d618744ac8ba90f6603bc2e042df85be02c279acf35125e058a79ac0b11fee3e741a5902b1751077e98681de8f1b013410387b505d218f411a42df8f1a405216ad2c507ed016e16a805a8197032c16f4ed3962a173471c445588aa1ef41bc910a88ab16c43e885b1125e11548b4979706660d6c1ac8377046a1b2cb6d44558b621f4411686e11da619ea058c0b10f960a342d8855508aa3cd4497827f24c23cde81d81571ff93cd68eb84549e3b42dc79596cf08ba5f148674f1187ca23da375c6eb21ad3c2e017801d026d3c2622e90f9219d115622a80b10f9615542d8828d1ddb24bc4cc44558162115411380b108aa1f2c3728639021d3b7606080d103ed3a8628692ed1d413b663de89cb066a233a76bc6652029364e7b38f6f0dd63dc260fc7d9132e1c9222ac7cb0dba0744373413d9716174453d40b188aa02c42d88555125e04f4113822f23ae003c4cc834b026e00bc08893af227e56cc21f96cf0d4e364209ec13d16bf498497b413d816224bc2aa85b108aa266447c800b1d1a0394137813c925f0ccc778445588aa1d0e139867b86660d5c1d68333183d115605886e7275e228a1bcc661202909ae7b2911f06f1043e3de810e816302c43e8426184d63bb413088f484d709ac12f892f20c61bac82d43e184be418a049c0930c420f6a16fcb5f1db10b6e2588d9681630f846c986cb01620f5465180b107aa44442d683db0c3a0b6c819834d039a3c2216dd1110b5a0f6c30e822b2faa04da058c3e11b2602c416f867b222216b436587bd1daa0c9c5d497550f663aaa058d1ed222216b4365845507ae03f4310901505760c9c5d4872505b61ec41a580b10e8612c222ac6cb05ba3b4c76a83271752030c3d8833708aa525276ac2bb20293b4e3de867f021d2d7e76984451da9269601f8b6916da2d7c4d28b629b270f8406786e09b13097c065c0cb08ba114482540cb8196414a527cd891b2523d676e8ed687c30f843e847a391ea1e8a1f0ca4f22210b867858f1107c20b82784c7b30b813bfe7718f090dd63bfa527ca4f044e50fcbcb87bd026e0ce40889158949f4c6c10f8a4f069a1ecc19c827d07b6187451685c09ddb3c7477686eb1e593cce9f093da9e63162c5c940938202024a797c7252ac212c2791c72b22853c7e29e875f88121d7a78bc59d0b1638423b9c50d25da222c29f8541081238ea3b7c76f21ae42643b990ce99470ccc1d68ca29e2b0ccc1d583ad086a307a789c227042e3b0a6d2c4f31b493c3e3d883f68c8b1ec432186449e1b49dc96287e8821f45a40878fd8877713bc1dd4d93a97a364a77ec28917cd3be62e88b0a9de713b46e64893912653441ed4ef1869a01340fe4ecd8d160d6a765c44b20253b1e89494d09d871f441999797036608d41d68273183d374ea138d8e950709cc33f96da937717d44dd4a43940e25349a64929882a04bc81f462992a2103c6e944a994862a0c25485d3155a288c55944a999fa33bc66c8a2319e90ec698588a501c25c5c2f584a9125218a20c6c5fb073e17bcbb5975b09b6123c1d8802f03193a5e55085d118b12bc646988ef26925754b2d48899baa174457845d58a423a5c1f385c488ef175444484769d830cec3c8894c9d7f1f043e18d129d770a4c6b089549d7328f480284831d6b06140194daf849e4d443a486d117790f1e1e387789b0336042e785c91b5d3ace04380bb018e3ac619582c09d5b047c7564eaf8e3a022c0438eb9058132fe65f8ced0b96340265fc5c90b9e33c2658ccb10b9632fa756c3f9207d3aae55187b49d4f17445a44ea3956217446814ea18d761bf274dccef0b9e33fa3afc75f06993a5e29096cb28153a4e38f840b2da53a4631c934c9d1f30ac2778c3c9d035b9c0c9840d137137969cf803b043627426d5c12f0252281a6ced39f13a200ea6c0cd9d0b96379234ec69d026d2f2e5e58d091a0a0b3c64a4bb389e625224d1c36b176518262798daa868318241a041c3838628ea343c7cf0d0d1d7e3d989a28d6f3d743af46a18c721ada1e5c71b079506760ce86a09ac714ec6b14a038a0a589a191c323140527a619989e88c2700bc3094c9f807e360235dc63d0d75015629196308027015400943ed8a720fb2150c7bd054127964e589e489fb149c27e42d988a20b622c0cc9f0b010e36ac2838c88af607c22b40bd8f9202f2597c131044e064c7409733165d3a2e2cc85a119b53a2669085c91a0d32ee2cc858d1975074610f81d089b3329424780d3027e1362551c7b31546541220fc82f009e107a3c9c0d30f253a0e3de822b2bdd074611381d09d03222cb188d7695771ef428f930b0d8a04ac5144a439576174c67e46458c8a290a73fc5b10c5539f64e58335206604ac4e94085818e02120e8c333049e0d5c1ad81d10f7a5e5c60e84e71ceb4bcc2938a289cd70ccc127835b0f7a052cae984a09ccf4ca4a474e3b8256128271bd60f1c7538760c98d7708125b9a4d1c337155e07144d14e0f872a) (q (ReplayFast.packedGroup 6 0x3bcb9244078a1a12ea1e6c0490da903be07783cd08b6117479543cd9e42118c86740ab9b2235442788d74809302ac1518f8b009200f405582a3079a3e8420b43cd83261f4478f86db305258ba151c03d2a3216c2055c049007a40ac055813105461502055d02b009226a420b4049807a101c055804922ba5b9c93b97c5231e16b2024d11d007a16c42d9819302620f340f8878109265cac024890b087502ae203803d01564574b7385ad2e663c5480640ab8f7a429c01e85b10b6640ac5978193026215140f8972b09261ebc29180492dbe3f5c80a92490c4e02ac91c81bf2a122afcab64407880e40ac0ef84450c422d9418e83e1258a1e62310c4d113651116203803d09ae1f54b738555202a1c6cb679724880f45a4222911d007a2564815812d080e1b4421f927707df0fbc2df4445a02a1c6c3de9219007a5b9c26b81472e490a8e29180511fae106a131d0b72d9e3c2479540b19dee111477d403d96be1ef401e90a704c60a8c01e822701621f94c1540b1854602c4131821700a2188453b4171933205c40af8eb68c4300bc3de83331439098e31082a3007a02c43de82250d8e1bdc8b4833304c604ac04686fe84c70a0c11e8739043e10bc381802b010e02ec064843f0d4e14443d182628e0745a409583330f7a1bfe44588308def0a8c3108e8d0d8f0a8c13780b122d204ac9d5977d11fe053a353c715096919ee37b86968c431d0c151449da23a3c0a151c03d0f7a429c15141df83be3e7222bd11d258a4042151c03d01620a8c8018457303e103456444578fca58ba151c0b1007a0a8c22b83332f2e1ef439c849d2f3208d43248a9a893b400c01e445786661b9c37284572b650a8e19991690f7a444429c87b5040e5e7c31d8ec2837f1dfcc0241b78912035a0a2c61d281500f601e80b10f7a45a4bcb8333028a14ec7eb902b08360fac3da4145807a40ac058907f007a051405881b71fee552430e83a3039a502a0dbc0b1028a00f40db91690ee6280cbcb8603281a485c26c403d807a3b5c058803d22d214ec09581b70546085c0df8a1b242e4f121f0c24f0cf50a8e0db8b64807b02c401e907e84c727e45008a09237a27f20dfc29f0546030406880d513c900f649780b1028a5b9429c85a9036e1dcc1a5860d085e18840df864d044e56cc162803d24ee447418c403d8ec21e8c4d282631392432485c8f851e5a12f401e849d07c24e2a131cf2721a63e0c82f8263051a1a9c36342c5a2fe1bfa0dfc5a92dca04ac5b281bf223a12c458c41bf885e1e8c33d8257078a09bc8a4824f07b6485c0058761134a1874a3180dd21a63e14843909d21b25f747ff8703058a0aa40df4b65af3219ea310c1b7028a18841ed83d702020b745b28326925f02c40a285a906f21b523b9d1ed23b51b563a186e685cb3cbc8ed41458daa0b940588217044a3fdcaa481c703ee02ec53b814507ce06dc89d9169242e329236ac2e520560b940588fd7036e180c83781458daa051405846d585ca0a5c3e882e5036e1b542ed80b085cb02c41728b6716d2043c49782270ee6002c36e907f1e56293cb2e93d4925f2d9c0588b6905ca06dc83f80512cba24bc372810f033a097452788f701d2053c4cc4b6d818e10d25b4d11116cf2d9c2d981b71e252d9e5b380b10b661f44330917496cf16cc99382e585ca2d94746874305c92d96137867a85cb02c40db82e500a2101c497c21d081a1c3e9818a76880f492433d410f821e101a172c0b105ca41fa22ac0bb018e0c9a172c0b1036e16cca1f87d10d96176a0dbc0b1052202c438781b7045a087c3de86e120ba06743ec82bb07aa0f6c1c9917f038e3b4422a8b6505ca30744cc42e587b602c4310892f01621b8482e819d07aa0e4c768845505ca44743d14b658b423cc2497c53d22d10b961ed80b105ca41fa387c1b7043624bc3874b6396c62db45b2819716d124be18b871d1f3a51cc0e38edd225207dc40c80ff05821e5c93296a88e1f06dc115821b045a02c410f86e1125e1f5483f819d2cba293c47b850d0e461c3a527c03f080e1d84502d0d7134b293c6e9492f8fa216ca387c40925ea29da0dbc0b1036e08ac10d808d14ee00bc38741b781620a44115821b045a02c40db90150e4660acbd2870f8d5e0a8222ac9a516cd09ae20492f5155d06de76a822b043608b4058821f0f7a405439183d507b6071c0db96e502560d2c22a91110a7e302c37385230d5e09ac88f80c70d1e0ebc3b3445581620f6c172c61d063109064b68373140906de115821b0f7a07dc05d864509261abc1a587b4821f0d0c78b40b196be02c43de90a7016211541138225042e087c0db810f0fca229a0dbc417083a0f9c38a93fb005e191c38682e51e71043e0588455125e043c112821f036e3b1c79e8146836f447421f8441258a06dc01780d50e1e04dc12083d49e7b115410f8f130b613b1e22a8227021e24bcbe28ec707b6188479e85550dba5b3a79ecec7125e0f6c3109110821f02c4320810e9e730a7409b90329d8f24bc76383da9e6b14446aa492f88aa09f4137892f0fa20d742d883d101c93c0e962870e9ddb12341fb4455a3ae1152384d0dd1b9a3814b148e3c88ab02c43de90a708a900260048708979314343d1445581621154389901488ab11543e885550b6223e4776446985ca0a7216fc7090e1602342ba40efa16e) (ReplayFast.packedGroup 6 0x21e40f6819b0fb2492c2b187250972124402989a500d20dd4433886d111a466c401842909a61cfc7bc40699af6360c6c58ffb1b1d014e3b08257078a0d141ba886910ce21ac44f880b111a466c23c84d100a623d477f904905c1014e03f805300ca01a404a8d9308960b2c7bb8f5703762242268c4d109a723d49198eee89a3019403480951ef2112c7b8447988f200e2249c761204e16d4230800b08a228121a5c7bd260a468422e900d05ba135c193810101e6463cb958dfd0ab60d2c3c64021811a021c01089ea88cb086c1158aec88c7134415c44618f7a1b9c36e8a611aed09ae279861883cb168c452882f178500de01e803703ca0f541d1826a83cb00f4199803703ca0f440f58461036622949b5822d1d05079601b803d0f7a0f5c1d681e508c30cccbcb91690f7a3f646cc8ef1004e0d6c13792e70c722fdc79d85f313d907962d188a503ca599c3ec426b839a5c5a0f2c5a3092500de01e87bd006e083c3e891692f2e0ccc1bb8d991de25cb4541835a806f00dc01e91692f2e079410f822d04d64c340ef8fd708c21b8a135c1e5043600dc391821f007a0cccbcb91690f7a09ac97a82c908c23bc40bb446184c213b2159cfad08c509ae0f2822d043e086c01b8723007a0cccbcb91690f7a147c9a6812b04d65d3422f853f0c8a05dca9491fb0631079601e979722d200dc15989a903c90ace19987bd0a7a1ef428f812b040e1e344a8823483cb0acc01e80370f7a089c0f287e515563f620f2c2b3044e085c01e83332f2e45a401b934d0256117ca94864b081207949b7889288bf1c5497a8574856700dc4d482b2858b0ccc7fb86d1049e1882159c3332f2e00dc01e82c50e3e4bd415942e5803e022c3b7846514b50b161999797007a1ef422f9249046a1b9c1ad8bd908d90ace3de846083fb2e2c2e48b9a83cb12bc25887230e2a0b9207ed181096d00de01e87bd22d25e5c1998037041e1f446cc8ef106b609cc33f82c4806f00f4199979722d207f428687bd006e3d9407e81e505665b542da8d991de2445a159c03d03fa14348b49797006e03f40f2826186661ef46cc8ef11d99079619987bd1eca147c9a6812b040e0ba42a7938701160234c1586e7065a0acc0f2835b0aca0ae44b6826113fd03f6199803d0f7a3d94bcb9169044e087c10b845f270e5b54095852b09ce16d42b84037af2e45a401e85f703fa143401b803d0cbe45a4372832106661ef428f934d025605dc103814d01fa4c0c2fe40fd8dca00fc2698edd03ee095407e8ed116c5134ebcb916902560ccc269835725ce0f4a32fc03d2f2e45a42fb83330f7a574c73e832d09b100de11381fd08be002c36e979722d200f401b85f7826e009c276403783fa14348b48321043e3e8c2178333007a4d3409585f722523b743b48037017603140fb4037843e10bc12b9797007a1524250857507ba26947c290c921a600dc7964621947e0d5a2fbc5f704de0f6a2fbd16902560ccc01e934d2f2e0d5c269c3a3039a1b6222fc33322d200f412783071cd60d6c0468ca51de10c863d1845f11ed07f601e87bd03fa083c8ae829706663f64778852b02ed07f601e87bd03fa0c7418b832122d25e5c199842f09a614f62da8ef117521a846cc44ed8f7a16d45a044d386661ef428f934d0256081c3c6823501921c6432d8e910c76143c8fe42d9946e1a5a049c273012507f61ea83db038e00f40fb80bb03fa16d48b4979706660e8c9a680dd0256197a01bc03705b107f61ea83db038e07dc05d8edd007a1ef48b4979706660e8c06e808303fa052c1aa86d92fe1020e1ad820301060b249c28f6505665b32268cf110839126623585b505711176927845d231d124e31586250202493c269851088d7147c4bf4465a19a1bac842445f8a7a5dda22ec5f70be61e2a15cc2b901de11ac22f84651e011146b6793e127ca3cca058c4510162112c22e90a488a3428477a8451213d119e0b084d51bcd118e320840a88c3087431c840b922a298401943e99e0a3ee42258fbc879b3a6474f437989323e547db432d8c824d3215cc0ef0572118422c8f2485733c1c23390b4854711747654193832613b42798b7a83272e642778b728127429cb5140498b4216745cd403d96be45a415180492b7e00f41bc82a30092024c2d6812d024e40348d082dd260a1f441d6827d132e3794651409383263c7cb734049807a0a8c1e6900d0126012411394451e29024e8d081f1065a5caa024c03d05460f348d0930506f201243de8127025a0ccc3e882b904fa024c51b86e08127468413e91a103e2069c3ec87b50576024c2dc8626879b00f41bc95190b590a8e1518379a222012401e837908c6135c1e6840b0f2a26e21e6c3cd007a135c087916900920de4028846309261074017802b07d20a8400584bb9e5605ac4cc977d2075124e0c981310ebd118e01e83791dae105cc15917702621fbc2a043cd86f2198c1e643e1833617121bcc03d0092259c1f0855506f245a4113812709ae3a84077845b0cce5c9222dc6390c7d0de61bc83e0888b027428a43e1807a135c222803d12ce155480a871500920f3424980ef08c60f8422d4493879a00f422289670aaa405438a804908b6224c26896cf07c2118e0058a4e88b711149b58b64888b00f4024844503e2600c8ad84d32ece1442222c03d12ce1554024850d079a)))) (q (q (ReplayFast.packedGroup 6 0x2504465848d04ce175c1fb84230aa6387c74d881d19812016199803d042e45a40968127006e1ef4416887910da201243cd6f52a5228f2436c3711d7d201614688672bd221ac27c824b06e233a44f0880490d74be475c48699eba2012433c7cd1236234cb0d8651238629544d7482d806e1ef400e9583083100f6199803d049e2036778835a8e871ef4243821708d21ebc80b900903c21d0cb96403d807a0ccc40690331fb2085c088810d071655541c99017036d203601e880d0f821efc58948118bd65c5c0f09344901b00dc14687cd123623bc406881106e21dfc2e88ab2902300dc14687cd0fde2042406c037051a1f34408891b11a620344248487042e1944409c62d08d120461b88ea2901b0a343e687ef9236234c8e1403d83a200f4a23818b1fb100f601e85ff22d25f547ec403d807a1f0c3e08af30ba2375a01ec28d0f9a246c49088d311c61fbc3af803c901725248bc8f1a8fdf1fbc4b0870315c51fbe19987bd0fde5dac44187030e4e2a6c424823d100718bc33a47efa3862a3a3cac5b109451e4e27084ca8f0f1f04b0d454d93960ccc3de854c8d471a8c416473f8e7e1d7a3bfcbcb1a0d1dce3bb876f89ca2bc23afd7710bf617bcbb583bf1d0a5d6a3a1d7b112bd1cfe19987bd1eba220c10b88ce803b17bc7ae96871aee00c400e89408e135ec43f541cda00a17fc1a981cd14ad001e38a8753000e44744e147038bde220c4ab87ec8e031c548ba41d983c6076458046ff8bae0c6237dc48726c213f237bc579204e554cbf546f58a4e6042375d6a911851ba62d088108c0f189c18c860712951b6e2ba8c768db30c642f6861b14761e6236ac53f10b2203214fc0d1053e2642363d36f090e132a353cdfb0ba22c4228bc5172b911a862eb872712751a1613d80d68ce736a42e78ddc8cbf150481496388c931c241fe90b28bef17dc40943e180620f82322c5792422043a319c6490129188609989fa8c33190442190470e1910ce666828917e10b7e21484330c8e0d2a04ac575012a022c16f45f7af221e4ca2f4433a14610a41f88433099505be7b2911f2bd5057e79b815f02de3f7229ec53d2079178e04486fb262515c62f589408ab7272c6bb854f830e14b424685c48a7b055c7ff44ed9c0237ec3998e0889cf37142e58e3289a718bc33991b30ca10b1622385c9115e38c41628e3689a3380477e8cbc888f111ca5d8dfe89731ecc78744598c8e099e133808288a703040618768812b1d842ba87010dea031c04a43e18c8e0f82227cdb5157a462c6c04449828e09fc16844479c0e527470142d185a2114c22390b5089a42c2168c2d1089242cc22790ae888f116422390c0893b0bdca6443fd893a0ff46f944698e2a49cc234870687fb0ff42008dbc893b0ffc2008da081574374055448980aa0dd49e2848928bd126670485d11635124e3d793130d5d11e620484a088c3554c652445d872259aa22ac49f1949112e09b8111021a405a214c43d252e428c06a889487c31c44319870686eb00bc0df4345868a2aba1a5c4412dd612721a2c48d19490b863ac961c85973be46f942c58e5e38ba004c29d001106fe24693c483770f541eb830903d6035a0dbcae30d6a21247fd8ade83672274936894082871f140a140afa626239a04ac64705be447c3b44083890a49ca03fd6d90b8101a624585e280a737142e98b10807b2584b0d907c807313ec0db866e806f2d7c01e8037007240341d583ad23424c148b4812706661ef43ec85fd08ba0aec1a58d7714b2575c06b86470be6307c8c74039807240ac01b916900722564093951906665e5c3de927500a600a401580bb019208d414b82c50b6a4e1c4d4850f028e0252029c039006e45a4093803d06665e5c3de805322220a5c924878d0abe0d6a029c03d007206ccbcb8333006e54643de927522d2049c81385b500a601a4924878d06b62f640ce90611e5642dc12f89a9060101a61d5803d06665e5c8b487bd1fee0c7431083550105014e01e8039006e45a409383332f2e1ef4029823524921e34104835b0ad606fc80a4053806e0ccc01e87bd007245a46bb8ff70a524ddc1f04039807a00dca8c83332f2e1ef401c821f045a086c93a80530056023405d80c92efe045403487d10dc2212c4f140698dce1264b924053af2e0ccc01e80372a321ef401c822d24ea086c10f9169024e268423288e72ba63d9432386e10fa2124a01cc03722d2049c01e95190f7a10bc01c82270bfa031c064981f0ece014c032d2210fa1014e05d80c90a2a607c04684550666409c2da82e50cb6198c372858f0482051c3428d5a807300f401b951906665e5c1e287bd068a49d402980890052022c0158087011a02ec06482350a2a095c258807f0f961f4413980690fb21c94374803900ca02564f585cf13dd0196065837510d2219c436889f2336200c9198ee90f0e3b8c8358065015d01fe043808d24ea02ec0648515096200ac2da9725028e118c034c27323560d6a029d797066600f401b95190f7a49d42179169024e014c6a3878d249250341d587af06b65aac2b59111204e118447c90610d263cac85b849304be0c0438a800880a75e5c199803d006e54643de9275085e45a4093818f0a920f141a282571aee39ac1ee95d71eca4ddc3238df92dde1d8424987cb22221f440d9827d04e60e4c1d583db06b6) (q (ReplayFast.packedGroup 6 0x5b1a002c21f044e074400287bd066600f40b789cb206644f410b8225021a00cc14f82af26ee51bc50e83b501261c6c28084ae81270abc0b79033066600f489e810d1396089410b80330f7a4ddc002809301c251bc1c98a1d208a0a343e586db063219142eb8181125a1f042548dc6812751bc1da8333042e0a7c819913d021a41144e587bd0bce4b7c4c9862b0c4e47ec2f9835b1476024a157c0050f7a2154002816f208a158401e8333042e0a7c4e58225051a00dc2a995190d5e0e241c983b507e206042bc82af0a7e0fe432b88d121d2264c2bc86230bae45bc1b8967c83031f3448d891911de43a430388c30301181e3e6891b11a6195cb0d91c328310f7e24f96e10c0e09cc1ef86d887e3001401e816f208a154ca8c8561051a0d0c1f8438d802e0e32375c133138a2aba0b7c16f13520012230c5fb0e9d05e618f86ea82df00f43e5816f2a3205e423087dd0dee1bfa3f3c62d1fc11bfea8c828d2a7e2b54aad8ad88953172c71a4461895205bc2bc951913e6085c11286af08c21502254c179007a00dc0b79519051a15843e6892111c6246c46984a906e22a52254c5610dfe0dc425446ff933a1bfc1b88cf68dff174c43e8b0e87e32b54b0d8ad882f305bc0bc951906a505e63de8333007a1884124816f2a3212920b7c7bd066600f410b822502de154c36d87870dfe15e414681791f8a470cb7a89e311a236d46c083f129b643a42eb8bec8dff0a3437f8787adea54a407046ff93e236d43df88668db7154c01e828d0db615e46b88d968db71f9c57187871091154e0b78225042e00f414683330f9600dc2aa85610f9a246c48c88ef21d2154c40b8d9f1122173c51288af1bdd154e3e6891b11a6586c8e18dc10b9e37da0b7c16f042e00f419987bd10f105be1128217007a0ccc3e587bd0db6154c8b481270c42107c0b78271007e16c422846db807a0ccc3de82730c41154e01e85528c4313e48a98a9a8aa706346cb44e38bd2099a1c5c3a90715124e4658eec88bb0edc4cf438d80561074ba642678aea099c0194345a9ea5ca42e0403d909e00160e88333000a0d1401e8217071a1174015864b269911768b4821702560ccc3de8a1d0a3e138a1c6c00522d204ac09983330aa50d1601e89f3068a001410b82250d5e00f42bc916908ba2aba1a2c225042e0e3401e8037000a54642499169025617a43108344855f1f2c2d082ae8c4345a4557833302561f2c4a0848d2f16171436e81b30c420d5a0d9c385036518862bc828d04e205c22f4c0c5010a4c4c0a7972c89c715e429f438d800a00f42bc83330f7a138c10b82250bd20e345558a1d20fd17a698b973089c70ccc002803d051a1ef42718217044a17a43da89f30d5d17a68a9864b07d60fc437f96e08b0304ac09987bd006620bc31044e3807a0014a8c8217044a0e342f483458af20d121c6c3330f7a1b6c0178a76868b4c0c1a29056800b074401b803d000a138c19987bd071a085c2c047a19ff64f3c8de45818f965bd4a9480e1204d145eb94835889c700148548225000a00f401b851709c61604064859f1bce0dc44ee45818f9600f419982170af21ef46bb88e71eca536c2fa90268a2f00143de869d22d1138e3e58cbb1ad23284b3a8be310da2b9224ec3bf23c5001601e8579051a0ccc01b87bd0a2e272c8198217044a00141c680af0592191cba38574871b1f2c2718ca12cea2f8c572849d0b0100161dc944728860d640868005071a3d9437f4517844a1e8428b888322d1145e01b828d007a1e8428b8579101e0dc4ad545178f96138c65d967517c62b942c0968d0e5e145a0dfc217119606fc25047a1807a1f2c386c5790946409a37fc57904e209cc799803e82ab15d4019849f0e0e1c343ad829c807b07444469033139600f410b8aaf02aa54641468333006e1e841c48393103a1f3448d8921123223bc3fe90e911261bfc44f8d308dff230c49684830dfd0e2619991e30711230e5748bdf24b2174c583489f9c92394c5f9897d1c9d224e3e68925110e246c42688d32c36470c72b8bf5161e382c69947a1807a22348198225025605543d0488d842e00f4a8c83330f7a129401e85212606089410b951906ea29da39fc3f92791055601e83330f7a1cfc4e5903302aa38ea39fc03d2a320ccc3de873f042e1292436c2892c4112962908c77094a54a4a0444a5a60631dc81f915314390736a8c8521039a1c0c24394090949201640286508e7f089401e951906661f2c0e6873f0aa604ac252480591ae248443687cc8db715d43da97f104921aba2a9d3030db500f60e88333007a085c2a989cb17ae153c24a4155a152511c1dc86ad02a9025610b9169025a049c38a930f012a099c5eb4553806e0a3401e9169100a085c0968553111a224c99e934f1c91224e48d8921123223bc3fe90e91126227c6968c9b17a234a41678d2a913f227c7218ccb1c1e391244fc89f149a392c457c8cb1d75227eb46872f2b922f12449ce491ca6333c5f982cf1c9d22465ef8d9e911b00f4402888ba2d204b4441c1270f430ccc01b87bd083203140428ece8aa700dc14685530f4220763e087bf14411e863e6961b1236234c8e18dda8aa7085c8b4812d024e0ccc3de85530ac24bcc20c4553a2d204b4093828d066600dc3de87cd1236246446988b70ca2195c8e1862d0f420fe498996f517ae) (ReplayFast.packedGroup 6 0x45a219ac3350b650d3600287bd225d0cde002863e866b1ef419991690a72001409983352ac656cc11a4335a2d2001409585fb029e14e419987bd02ed0b7e06883c1036908064cb8201103218aa131c7af066600143de8a9b05ce0952112c61b2eea265a0cec03f11f21b9c131407780ee1b8c0ce82248573068c1c287ea855b1b9401f8451246a0ae401f429f82de2e4c2c38b9a844f1904c0d4225807e15ec2d58f1c80230c947688010843f081c82c40f185ae03c2040c1850101085e3ad875901ad0766417977e83a32e542e68a78839b08ac10d8a7682df167c2c68b8e802300445d740a79736173453d4011975a2eac5908b4311920042002c1d10009011e09989d2803b1a645de4005800a444400287d10f7a001400e8047006e4c64ac18d77066614a4139835b0ac64ddc2df4047808e19240024047800a083c00ec005003a0ccc8b48127071100768b480a7008e007400240a7800a0ccc0958388808f001488885a90c9100762d686d904e61f52002c7bd008e272c19a821f042e089405388e7000a1dd42ba8494800b011c10b87bd066a029c113801d000a00dc0b781cd26de1e1c15687d90e36157455c81f903b2002c36e903c8403265c25940a7866e011c10b821f066a00743de80a703ab209c24a40a7803a011c10b9169043e0cd40e682251396232c89e810d0942120c2df829f02de00142ae8761044e3c2c0e584790dd6075464496fd014d075630e800b0dba14f20e6c22522d20074380844a82df089410f83350772511c100854c812b2c5c2e68e3c808f0cdc02382df03aa089c199821f000a00dc0e680950b9238f47158e410f4238ca04ac047044e085c199816f0f7a1e1a023c04705be087c0ea801d109e025216fc2df02de1ef41998227042e21e21a5c4671bce1aa401f86dd24ea1f3c8d887a282df00740238005006e0d2c10f9169044e04b4093821709c626a40b743399196120c2e285bf2d26067cb7e84b282df15740b78e631a8233545fc8e511cbe1cec1ca873482df05bc5e98d2f1a8a34dc64e8d3d27ea0a2421082fc82df157419c816f069a0ed472e8e590e760e54a4543b5a7ea234446d90e910a25a3486f8bfa869b157419c816f2d6e0e544508ffb051239620b7ccd1178e05bc34d93252b910d2e3de804722d20ccc096821705be089c310827104e6127400e89a903aa1c3400588690b5e12ea19ccccd1c8e2fc472682f70021073665e8dfb039a342a16fc7e50039075600e8e1d008f0cdc0234053ae263652023c053000a011c01b821f22d2075411382250d4e0b2c24c813705be5f546858be71c0a5afc2eb82f70d3610c216fc137112e5f54a0485d708ea1a9c2e89335162907568b4801d0266085c3c8870e808f014c199821f003a00dc38a804722d20ce436c824b0c0a1ebc11283770e2a04dc08583590786075416f8eda86730ccc9a6812b026618ca023c01d00a645a4023801d043e00dc0958133042e138a029c053066f26a400e405380a61ef4876801c839b2f9c6f98e051c020bdc34d89b482df334466693f519a9014e1a98333006e007400287bd042e089c11280530e861e443af864b0b5e164c4674053844e085c199801d0f7a0734252401d803a0cd410f8053042e1254029855b003b1ef410f822702de007414b95e882df007410f80532dde085c8b4811f044e546419980050f7a05ba0dfc2eb068905be0b787871b6505be20b83fd0aaa16c483884d1086605bc46c88b50a6a146c33941b3aeea1d92057cdbd0b9638aa00ec053006e1ef40d9801d037e0ccc8b4812d024e085c05795830ae906fe02981bf025a049c199882c837f014c0d9834d066e0ce411295810bfe250200ec053003a222a0d9c053000a00dc0d983b507be087c199822722d204b409382170bd215d40df82971b6506fe20b850d098216b41a58449080e06fc3ea43df8f7a429c11383b50366001498d8552876b014c01b87bd003a0ccc8b4812d024e17a420c43898fa206fe13996e0803b007402941b3aa32014a0c5c4ef0c11014e3de81bf066a085c113805303161e1c6cb81bf00a61ef419a89cb042e089c0c58aab143a1e1c00295652a99062e0df8335044a1ef44e5805320661064095818b2e2e365a029c1bf066a087c029913d044a40cc4fb8053000a06cc1c482972a990e2610f82272cd506ce02981bf066a087c89e818b0712117481989cb0942089c10b80370f7a59ac2c083b51326062c1ef405380a619242f380538f7a429c0df82251396085c4658a77091a1714819812b066a06cc1c5823d037e085c11290330d3a1be4002822700a61b6e58b85d31b99014e36d86f7237a014a37cc6f9037e089410b8ed90de2365a37cc1bf043e40cc112812b0a991a764e5812b0d5e15d4a5b41bf844e0ccc3de81bf22d21154112869c837f06fc8b486490a424c0c1ba8e3a89a7109c26941bf800a228c19987bd22d204ac09981bf08a91bde6e885d316351b6e6de85d3161506fe98181be8db30ccc40646558d3e288a1fec3fd128919261998ef12c120d6a302c249049600222f3c005114510ce2198e4c8927124c0194553882e00fc2bd85ab0a1a192222ac45509b112a61ac978b0fd90fc63788f5d119d0b464c7895c855f00fc2da843d08a1060601f85b50a1a10f4168416f8caa4adc3178e5881271be4384403d8c0a))) (q (ReplayFast.packedGroup 6 0x98e19d83a3242e45241c5420b84165ba41ab41b58f620ebc24e81b484ab074ca054241848244ac6618caf19a632e48718cc8848330dc6428c671892438c639423fa67a4d3c3cd422f86d2368a116c1e7286107d62cc975683af0f4c1ae81eb145a5c5c0a741599966056466241c98f2e18ac0e4819d83e607720c1c1a109b106063df8ae082ef0dac6224119823201fa0aad2e12f625bcc1e94131890e09d4265845309aa21fa08bc5a10b323572077cb8d169102063e58011000a0dc41b98b58807b0ee46044011807a03bc3de80810022560c876842e802303bc0408011022e45a408dc12706661ef410d80cd143a0fccbbf411781de02044d48011066600143de81172ba6046c8b4812d019a28a412885fd06b61b9c5ec4117802203bc1999169024e04b412982512dc1020601e80ef0102009c06292f92b06053c4f44081802203bc0409169024e04b419987bd145214b4232408181de020408b80ef00220ccc3de8e75025a45a208bc0ef007a10bcac1808100220ccc002813122d204b408b4131866656cc29689b88237004419980190a56095201ec3330f7a00f49b5822b04360fc201ec03d00220e7443a85fb01de001408d81310112051e4cb86b682630b5c8a882350052035a08dc7bd0fb2075c39285ef26a100f6008839d01de1ef43ec8333000a08bc74095b30c721c841918fe5121a0874332866102361e5453380bb00e213fc2888ec90abe1e8c01040118666001400883b926e24bac1ab40118f7a0044876916901de04b4093803d06660014924834d0a4e5b8208bd24909f100f67f28011802225648b480ef066600f400280110ea210d409396e1025a01de293834c807b0ccc00280110ea210d48b48357075e03bc0968131024e045c01e822d02aa02ecb7c807100ee3b444ba80f18b9225ba03bc005017601c41998751086a00ac10e96e130020d6c3de86630cb65aac9c3850f028e090201ec0050ea210d419987bd0bf64f648158603043e00f409682350c4200a44dd403dab0203c42dc89ac802303bc0028011030245a43de8333006e01dc10d81172b060334296887902ee00f402e40778f7a0044077916902620ccc20f812d00ee0606008811701de0ccc00287bd0fb21c94115821b0302049c098834b09f25b6c2544181ab021bc44674011822e03bc19980050f7a08bc740822d085e0c940c09169024e055404680bb018e032403884350eca144c1ad96e10fd215a42b187b50cb60b94805801082ab08741168333000a1ef42fe878d09f205440aa4181843a08b40778e81066608bc3de87d90bf619743da890d023607d40aac05d04c5046eac0819c822f03bc19980050f7a045c4e583b9288e4dc461882990536268411f818325d61a043568a1d0bfa277c066846b0dbe1e14021811b27060aba08dd37107720ae4a7790f2822f213c3de8827022d01de1a6852700ed045e3de8e9d0f7a03bc08b916902620ccc20f812d000a1b7c0eb860300ee0b840c04077800a01da08bc1d7066600143de822f045a0874389863b085e055465a87b5024e045c1af811b078255ea0ebc333000a1ef43ec87170e2609740eb812d046a49241a6802906b65b842af88c683af17ecac085ef2ed61d6c0eb42ad963e172458e4255ab660d32129c8cb054105563898154833b281c4674155b03e0552077c0ef033a17fca8a40ef833a095407782ad04a6256419a42ad86661ef4a1d934713d215a4415425381de1ef4199819d04aa094419a822b05a2082c8b48253026e09842ff94b284a70c3412882530f7a0cccae98005269a4c5c557868b0cfe0ab439182f8866b067412a80ef22d20c34190c0052c0d0c3619987bd0c723a441178d9885a31c5c15940ef861a2564199880d000a067412a830d045a08ac10d87bd0666574c98b916902562abc88f835706b6022c04380bb018e0ebc195807105821c8c28982d1033a4c5c1998005007e1b9c741973101de159417c430d833a0ccc12a800506424d443a4830d0f5e18e41a6825d009a01447ec92290a850c86002819d04aa0cd412e83211fb10cd61998255033a0c84ad9852b1fb10c861998005269a3a4428f9317069a04cc0e2804300a2150c343803f0dce2f22186c58f0ace1a5a17cd1d3007e1434190425586a606720fac22f066600143de85f50dca4a7c39c8de701921f3ca5985fc833b0be48b48333000a1ef40ce804d03ea04dc6cc8ef1004e044422d835b069a05dc33f830c83eb0ccc3de8fd7109e11520ced169066600143de81f504aa013409b8d991de20444320863906b60d3413890ed1e163b842aa818d0b5e067212ad16903ea0ddc1998005066a0954b6d80d100ba0d6219ad169000a0ccc3de83350222042c0bb433586665b82156c08701763ac20fac7bd066645a4156867d066a04cc0958337043613e453b8271017603140a789e903ea039219bc2ad22d204cc0958333000a1ef429c87b5145202ec062801f00e2053c4f481f509f219fc02d42ada2d20cd4116812b066600143de8385055a0cda1c2d16902560ccc00287bd0a720cde27c8177086a034402e4335a2d20cd419b853b20fd0cde19b9169026604ac19987bd260628a219bc337066a45a4099834d055b0014291853b23a60ab219bc333066e1484ad94337a2d204ac19980050f7a0cdc3da85230dfa2db454d4337866e) (q (ReplayFast.packedGroup 6 0x24ac3938717044d1d3e00291750e2e24acbb586310e4e40e2346c0050d1a1bf23a3d687029e50bc2df468d85220c443a2830f045a5fbc3e585b306860014146864d0dba093c82b805d285e561c1fc868d06d652623a2c7cb000a3f4c2e58568854b0854110827d1b3a4cc4be396e9054a1fc4060910c8e6b30942e78c2687bf10041ff8cec862300143e5864d06220c3cbf783df0e461cd42c7824f011e16c41c6874307560eb4375899714b2188c38780d70fb2130c26e87a909411d0e12783d3229e5a44a3147378c8213dcbf887b310b11cd639197ef000a0a343e586dd261a51cc1c983ab075a1404a8f8727052204e42aa85b122fa216c291ce790fb10f7e188800507be0c1c291850e8e1f1c5c42583b3044d1c2600286ea8a47001432684ab88ba119a24ec6af09550f7e10a83112fde0a343e5864d0dba552c38e930d1f3a51cc1c983ab075a0a441ef8a59093a035c15285030b250f7e3e58555000a44a4915951f0e4e45f41b585228623001414687cb2b4e1fec2c185a10e121b441278249118a0f7c391870f06222b3c25c891b12421ff439b892b0e6a17446a447378e561dca39ac7cb2b4e16841468641044e5fc439387b3302243aa188c7232fda0e742fd88750a9a24f4188928d01ad1c3e002870d8f961fec2e685688e130014383d55f0c5e1f2cad385a1051a201225cd66f29310bae06a82eb29290b5620493fb090a0b5215ac6af0f7600cc418840927f6121496284b88107020c2048485056a12d237fc0050dfb0dac6d146f98786057237bc5c918a91bc62e48d088dd70dac41946d998a2198462c46c7ae96608406b46bd90722ff2356c82306ca20ca2b4c3710ad10926016833d04925b82353c6310b6d013e20e804f1c7d00ee9878005273e00ec240810d03d21a9a086c0a5240e04340d346a98e2a12bc3f386a08d4f201c188829526611a8638a84b30e0e49cc04e88ac8d3b121c38a896a8a9f153c22c468b8f261c1a343c21504422b044204187a0321ebc0c346858f761c542908705090e53ec52e901689335a1c24c4621814a1884b904681872226c2332c72b21563c8c3b789308cc31fbc99e465d8e2a035424084d51129193e1c981c489ab1c5424084d5095d192627d936f128d191e88790088c7f10ec87c84dd231d18ae38a86c6895b12b4aae45f78bee4cc2086c10d2e3d18860f681e7061e4cc414a80d709025dfc01d89e727f652c2304c5fd05d1062638d914c830f121c13a97e1030e06244b145fd806253c22fcc52108d517de102893c874b60249a741c9890e5faa0cec715063a14143cb81c90e4e06742bc946b22f906ee52c9821074a06ea12cc259237917d654e85d118a901ee24381890e2a4c3c3ec807b14b21ea409883b304e917a654485d11801179e2eb9334838b45f4350892c80f30154290903f038a01e20eed30703b916e6290898b228d131e263847680f71c8c98787d90f5a1ea403d41dd8e46121c41387ab0f5216fc2e28275039e1d1c0ee85011b0916ae290848707424f141fc802d1026193a1e5d51f1f0d08062828d5505321c6c24390550e8a1d1c2d88200853314146aa93070e360f2c3cb887f08fe1e2a03dc2991eda01ec94d83a4833b07ac0ce4593a61a3d64a398f9d0e8a07cc006458f8da2077a2c6c5a30b19079619987bd03c916362f582428b0f0dc41b98b468b0326149a7456986d6305a2b3c5a12b4d085e2fd82170fd21fac2fc8c608ab70dc442345578ba61fea2a9d1c319c515363a9824f044d150e3dd85210de23aaa29ec641142d14ee61e836916e514e66d685cd15ad14b61b58c728a57234c1f18ead0cad148e4a98c588a3b07cc599444b8c82112a289c62f15dd143e1b58a8489ff552c40841b5875e4d1c271943b0eb6092c0da89d889c7093c8a796912f150116022903e89b331042e98a988983168c56d44bd8ea6058218dc31b06123cd406b4041a2264fac020903e8957150442c85570a7d00e6015803886eb14841ba44a5800a475a1d8c5a30761122e01788ba84b7096c245405780ae0042041c64701050e4629183908943249c37343ed82520fb21a6c34d0955127618b8de089333d4c4a040238046200224ac7b711f9122e25e88aa8487090c82b409390c226343eb809288f30fe400a446ba60a2bfc34244678a42060c2fb82f888bb1eec74e40ada65e02b481f445b8e5e4c7a22aca7d0ba62eda228c7b92606148483f846d1ab1112e9818521142d0d46b7a852706a110c605e8034885f172c4848c6b18de5a5c62d4421a9a6314220fc9d11b3510662e78fd2882b4c0c290976b2ee217bc20385bf077e136c4034407aed65dc4bac83bf0e6d0ff67ae85ef13590fce6d38dcf1b92353c5118dc287e317b424583188027109c8b685590a3a004a1efc7cb0ff60f062e98fd2877330ec2e98a92876b43841b2959286df0ed41b786bc876b26541b4896886a30d442bb43858f861f044b88ebe86ef564c1b4816e86bf148481f80dd00fd0d4e3d78dab0a890d2e3d78d7c866f147c2069747066b10542068a4286475fac82b907f07ce1362186c1eb28610466290811918ed08be1178b6e85f3060c81f42e586e629c2170c40b00661ecc21b857685af182cb7e84e10f2d0b46b2e88f6855f147c8148859055d0ae698586c50a3e168c157c1a12e8e04d214dc3a32dd1) (ReplayFast.packedGroup 6 0x1bac047801481ef022c04382c0802b00e404d81df076a088410a864d05c61bfc3eb871707aa0f6c1d681f7017603dc3578283069e1ed410f83c907d600521dac28d0c9a096c4888343074a15e41bb902903e90d0e1b9879e85c745d437f41db8686181a04dc0390f962c8c2c181db076a0b8c0ed87cb16460a34aaf93df013623142268d490b2a10042c0444d8f821f2c98b88a5159e0fe4397866127921324468844d11ba185a21cc94d0f410b8e0ed87cb0b062c8c01c82e3076b08841c6c24f2a3a2534ba1884085c715a434687cb27be557c2b4859b22e2246c469887d1fa61c8c3e0862f0b062c8c146870d2c360b8c32941db8f962c8c01c828d0c9a1c1c12793df0b42076c6a485b1080242dc11094b109d6190c34941db8f96076c0478fd285c724ac1fc80830d0d076e01c87cb1646076c383824f051a4f7c2d082e3118a1d3c05987bf159d076e3e58b2300720a342b483b503b6093c17188c50b664f7c24a84f3219e43b428642e38f96160c38e85910e822b3caad892a83b700e414682e30f9615a4aaf83b5269e246c469862f27be4d0c7e985b30b062c8c1c8843f218a109c0ed8221042a1a020edc1f903b640ea112c5fb04490dbe17687fd0ef90c4610a822108f2195a170d523188109fe1b98986807300e43de93d904fd0b662ad85d30b0d0ace1998027018a0214515411b81ae27b4569403980721f2c591811b0c9a0c4413f82e11f3a51cc0f581f30756035c281874b1eb1046e1b7803708720dbc199821b22d201343e587bd04fe1c7401c828d0c9a02043df848905b20acc813848b0222161c1c6811a8917586c2e79652837b0ccc10d91691e163bc40de917f06b512263e580110666193409586e3008e4d34042867f306110e63e5827f06de004424484390666086c8b4804d0f7a0b640888329119d12261999169018a031c4e5930d00ba0f0c1ac443986de0ccc8b4804d043629dca8c87bd0cfa0b620b7c37302dd0dbe13f8039051a1f2c1708b2328e60ebc1d583ad07265644148975703ea173c8be87271eb214042e4853a86231f2c37142e1a61a0dba16cc64d0f9600e4371427f80721f2c32686e684b70dcc1b58b3482230ccc3de8ef11fb20d6c08897ae80ab0e8c604403b8052005c11b4039851a1934002803b007201543b6871d0da20c4c757809b078a5fbc52c97332a963e74a3982b9027207ac1c983ab01ae140c2f9951f0b261c9c51382732966210410a827f0a525ba42b78ca90af245f442d88551ce2399473691b51cdd026e38e80052abe1f0431787cb2b4e0a348ba8d490b2a1004c0987cc80ab00e401d8005051a1f2c32686dd0cd2093c02a830f2fde29648d08f1907260eac1d6809b0e46088413f917502720e3406b89970be610e431194b305b215e4393917d10b61f647388e651cda39dc12d8e7281373c641d683ab061e468452c97ef000a19342608417027202a404d808d01924c04181851106f21efc50589eb2b8e285204dc221049e035c2f98439296628dc42082d92cc60ecca6640558c9a1f2c36e803900760014462809b00a907a682a892a813700143e5803b0072160cad3824f042a088413e809b159e1efcae38d490b464c2c34091352e8604d204dc72302c217ecbf684bd15d624f49464055800a1f2c3268fd30b9e35242d1851f0daa2cea01cc0550da200ec0f487cb013616d4245947307564c3442087090afe00e204dc29100ab07a401d80050f96193436e824f060e015437e872325ea0854110809b0296210429484372a4e0b6484784e10f22481ca688d9c8137085436e8307049e453c1ad87a70f5a0cfc1884055807607a432687cb0dba093cbf7830f042a0884170872325ea01549988681013615940a582d9146e019c39e83ec80ab1c8c97a8221000a12240a58841026a0152170c1e90c9a1f2c36e97ef000a0a34170973110960c0c3df961b142602cc4ff430386d62702170c03b03d2147c32687cb0dba0c3c11085170136052c51b87bb0985026e11082150a3e1eec36e824f2fde453c1ad87a707560cfc4a6830305c210dc4e884a10ae60fb43c781ed0135145e110851f0f7619343e586dd061e12240a58a37098747641ea44898a3e1b74183824f06b60cfc4a6913509110c4636e822110820b8421b84a10f1e1e440f6809f02f50c0e36e822110820b8421b84a12cc6123426141e9800a07a4171c68d0ad107a63a287bb10aa07a2152c14b0a2e52ca113c94d2e8507a600287cb0e8a569c2b4859b051a07a4567933d0e0224847da892a83d319343e586dd2fda093c01d8745000a15a42c1851f0f76088413e81e92662089c2048a1705c660c2113c72327da1a1c0948083054907a63e581418b9a1fea01dc3110eb235cc3ac8227062219343b78a810f961dbc2d880052b4e16842c18759044e0c44146864d0dba23140f482ed060617dc56784b92562248449587fd028200ea2fbc5fb10e507a612780051a921f2cad380a52e42571c0f481ef0f7e1c3c56797ed0bed1dbe04782268eb30c4411380050f9619342d98759061e4cc410a822101161a04310875b0dba552cb7494728eb70c1cb7487428eb3089c0028569011e1a362e48d48844f0c443468d730d1a00143e58fd3044e173c6a44227852200143e595a707fe1684146864d0dba231412784ef0e9e2b3c3df84cd00c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c00280df02df156c1b885cd06e62d3206fc00701020a34002816f0f7e0054326951922d2180c026961b019a503410483711d1201d465f40078332001c0f380de845f1b149858135067e052c1ad824f0571079e3e587fb1646174c2e88fd31a92168c362930b05720e4409a894d2e89037e1b887cb000e1fec0cc8b23002a0a3432685d30ba23f4c6a487bb0a4203dc2b380df0f9a246c46980792c3624aa03cc5210c9a16ac804901700f216e40e5861b0c3e4f8c07240f7b04217ec551839f0e065daca82882903c21d24335835a81670d6c08596e0800f02cc6a4800703321f2c2e78fd320aa24ac0f380f7159d079e9b790551376231c6f382250d6d03de3e587bf2902569a059c00703ce0662003c37103321f2c00387951a921f2c2e78fd32cea00541468acf01be12e448d80b3045e23bc3e59675002a268c1468bfd01ee24ac3f1863105120fe437982fd08ea1e0446240f791a61f2c00a8b23051a121c07b82958c82092423440b38a661f8a003c7cb0ace14c400a83711346063c0cc860d051a1f2c059803d052a3f4c1b58c1517fa1f0cbb7891b11a623bc00382be852b17ecbb583fd0e4e23149ef90390f3a0182059c0150f9602cc7e982950e0a593214ac371002a268c14684b912360a545fe87cb01663f4c47788d301be2b3c3dd8531031e06643068b230a4253ec15d82bf92561f8c318828927be0fec37984c70ddd0aee13d828d0e2a07142a784872012405c1c9853d0d52072cb96835d0a0a181214ac8d30f962c8c146827f23861ecc292955f049e5b82141c39313e902ce1b880df0f9602ccad3427f91a60f8caa88656845f5934327939283cf4c2c09481db87621b1442e80310ae1001e01e8015051a001c38a82172abe141c39f91728353089451c41998ad21a340cac015030f193456141818a3e53ec80b854f030a21720bec2490a4253ec2d9868082bf583463941538e2a121c30c40f78aa603dc2008656822f061cb2640f7abea108206fc7bf2a55026e3688740808752e401a40398b961b246e74015802a00dc04d808b0086005400280df0f960054008809b018e00141998027010a0d5c21a884b051a00e48b4804d017601c413f87bf1396032404380890f7a19342c380f7026e122c9ec81a70af2045c6ec92531d1646fc231819481ef0054021809b0f960044159802b0c9a2fa206fc723260e3aca04dc015006e026c00a821b22d2013419987bd00720a3404084a501be239c316865111ae248499e83711d15037e3e585b10aaa12ea04dc0150f7a43b400a80372a32026a021c015006e005400280430e46161c38b80f72a32037a07bc01501021efc002828d0b0e402c24540df8ba6156a054c21b010629da04dc00505b1010e80a801580720a3404d81df002a010c12d80a92342135c982900d0af226841c983ad2b2227b473394d512560d0c38b82be8153010c05497570072026c0ef825b051a193401d89a12b22037c49585991ccd037e06f80a9027200e41468e9d1cf644240b28e6881bf010c054809b002a0f6c1ea81eb03e60eac17290ef0d8d02a601c809b03be010c12d828d08ba24ac8ba82bb07aa0ebc7cd959111a60602021c09b002a00e40ef83c5051a095c18797ef14b2085478c91a10726010c391871701520a6c07b813901be05f442d87bf237e47a206fcfb11f56000406f8857239248cc7d3827106aa054c7c840f7802a026c18791a100861c8c38b8f1907461934233404381360c3c1ed8039008649847464043802a026c18791a1051a00e48ba81391e320e4cbf781df0fb239ec42d817d1ff60bfa00ac09b00860c3c0af80150e4608ba00ac09b00860c3c326803b0136010c187815f03ea03dc01c81df04b60bb400a828d1342564411792b1267a02944958921057e1ff44f6877d03ce139408684b682bf03dc01c809b03be010c187825b002a45d438b892b26061eec14689a12b221efc7338ae10af20ddc46981992052147c9a49699025e0fe49c640f780860aec375809b00860c3c326803b0136010c18780150c9a2684ac880f70a3e1eec14140f78072026c0ef8043061e096c1768015051a0ddc99e92b1124224ac3fe8641299e1c9c400911d0d1d010e04d803903be0a3432680f70086096c43b89a12b22057c0fa822f2662399ca1b85fd040a24ac8478033052a01440d4415f8086026c43b89a12b221efc01c81df04b60a340ed804310ee0054326815f05c7147c3dd943708da182411b80510a89057e021809b10ee2684ac8803901ee08b400a828d0f9619341bb933d12423ed449582bf0c16148418c90091171010e04d80f7002a00e474680430176487a021ce8d0086093c14687cb2cb20e3493085b3126e072c0af40f781ee1baa0edc71707aa24ac1c991be81ef00e404d801501ee076c28f87bb0c9a0a0e236952d046d076e01c809b002a03dc43b89a12b221efc146837700aa1f344908fb51256190429081191dbe50c207bce8d07aa0f6c1d68afc802b026c01c81df01ee0c3c00a40f7851a193412d85fd00760d0c1d2857906ee07d428f89a110b210e4ac84015802a026c326821503b61c8c99880f7011e188410fc29b1e31076e04d97ef002a0a3437f82e30e2e0f6c0ed851f043e40a429f819b0ba9087e2bc823f0c0e246c3ce919883b715840ed40158072026c0ef83b5061e) (q (ReplayFast.packedGroup 6 0x1d2445e414790ea093c2fd80050a425dacbb895050e4e072c1d4835b1fa6051c1c14093849e15344a187530e2e44741e78092803b001c00283d9020a2b3c00e834d05ba0bac00294fd0e6618bc3e383ff0f7614841f193d907f50f8e14486ef291623c41ca8c210662555a175c007000a53f45678761000e001419688bd069a1ccc1ec81050c9a14841758fd33042569c36e844112390bae399862f07510b7600280070f76050485388bc82830014567872f0c5e0504126c2eb1fa505062908acf2012569c2eb8427099d007600e86d1049e14841d9834505ba093200ec007000a0504a7e8631159e22f439583a91fa60014567800729fa22f439586310492093c1ec87c707fe1484c1083b307265ef4b7483452156522c06882dd12620a2447783fb0dda1c8c99884750cca0074bad43b3ad220d740e5978b0b810ea600282eba072569a0a0c24f0c825fc43d987bb028203442f88345075217020a0c641049e00941ae96b907863fd41d9889d05d50416003800507c6050408243ff907232721eccc6506c634621dac483137d0506003800508c2172c7eb8fd2820b1eec0038005020a05021a6c34d1a6d041623085cb0b9a3f4c08287fa8283050428f87bb000e001423085cb0b9a3f4c3fd94fb2b4e1114103886a869b0d8c641432d917a0ed434d96688283001c00288bd065a118432695a7021e1b7400585b309e6433c286824902820d061c889b1082204bc2a3432d800e00141f183d9065a1934003800508c21b441a640fb849e1b4434a880926a21d243a88a3b06821e6407d8376869b147c3dd80050b9617347e987fb29f60e341a6432d8f760f64003800508c222f4ad386b109e610e419d97ed065a2b3ca7e84cd07fe3f4c2e681a50ff510e61ec80050872569a230c8371a4910e628f87bb000a001c222846d087231c4aa785cb1fa653ec43544398a3e10e41b18d251572172c4358fd2888b001c00288bd0d622b3c2228c710d7a308427985cb03c60e547e9808f177e4394226c8851f8d11163588005000e0d8c6928ab909e6172c7e9808f0302531ca7e443986c6349455c85cb29f63f4a1ecc3d9000e00141f143d987b216cc36881ff0492093c32f83cb0a7e066cb70803307ca50ca1fdcbbf06c62f4a1f5d64f1a150f66002800707b20f8eb608363302e31c21ecc005000e16cc0878249049e0f2c357854103360f6409a419b867e042c0cd43d98d0223ec7e9850d0156432caf0849b1f010f2e00c88590f665b821e4ca4526064c821e3c8d111a643a44828302876b323434d8c82869f0d3c46c43a5a62a57221cfc6351b2d065e55e8b89032e36d21bbc6d11d19026e127809a86d3144c47188e1126a241c181434386862eca178d3390cba11148a34031aa121a4c018946105e10d1e49c88d3120a234487483471a1e0c0c70943479272236445a88d111ba18bc28d857d0f92144c4608535068e31ca1a7c8b50a690bc688e82f109690c0e3978302868737ac05e4303878e521a17ec6990faa002a15fc4f30bb25f4a100c71b0a0207d4b5483ca83eb1c6c28080d707b221fa0e7c7610a1a002c36e855d21a602ae0558e3d1de636420aed00904ea01d480b8c89039e22b2029c0531cb9054e3dd852122ea1c9432087b506764f1488e867a80f7148403f40798e2a4024243868a802b39042e58dd0800f193400a80070052005c11a8007002e00a400a864d000a08e2031c3030f96160c9828089070e03140468027051a053c2e2975b02ba175c1c9892d06d6018a003c007006e01e403d81f500f201ec00381530af213140e2c4d70bd65c5c29387570c4a42eca5181e12496092cab4407b857e0bf403c8153000e0054146935d00f6149c1b58e97150a0bfc99e90550376246c01a85e911de080203dc00702a64d7417e8079002a0dac54281c52a9601ec13141c585fe0a349ae9499123623bc5428e970bd20714100803485ff29f42e88bb884032a1414485a72c0217d43938298838b4d7414687cb0402071438a8487052a0e4c098972d0f5e072c80b42fd80f2001c0a987cb05cb468426b900d0afe0c241d680d705b32bfc29385b0857f0054150c64d046501e60a9800700f215e400a864d04df135c290905710b20b0c016823880f300543268079046508be14691a1201a26841c983ab075a5644066964b125906d619d83a3071609bc1ea4079800e054c00a836b04120a343dd81b50c9a08bca4c891b11a61484a9682391f36470c236803500f213620dac1b128760ebc5aa85fb0a3a11840da80d6841346840cac57f061217e20a9c007006e001c4d0819520160654375836b032a0a340af933d1236234c0a98c4d0cae10046154153802a0a341b5819502be1efc00395bb1b46172436c961b02a600d20cdc24f06b505be3809470820304a4097806910ba251c246925503360f6a071c29d1139037e2438468819b040406b8503064d02060af83692e122e72003c007000a03342ad837106e63a9c00380df02de00541b88007000a0dcc066855b01be02043df828d16965dbc48d89210ba6234c47185870a4201e45a980e3025604cc1508b4514462d420b7d30b0256076a066c007066600143de80150c9a45a4301825d009a033492482092dea5b8206fc007000a05bc06f8007066600143de80150c9a0aee8b48603019a066610496f481bf) (ReplayFast.packedGroup 6 0x9e400e804b0fa244442d683470da63c34124864d007e1a642bc8297000a03d415a83f9079e2aa41b19536856b4f2446c889b056a1114217969706c6343a222ccf106c630f215ac5cb02b633bc1b18c3a84f31934025801d0fa21b4c002814101eb1f4488885ad0a421b4c7868249052e001407a9017097e104420481cb056a25341ad818504f211ea1a3c04b003a1f443698699222215e414b87b7000a0ea431784790f920d1c2c281dd088a118a07ac3cf01e90d1e002801d052e012c88885790fa21a64326803f04921b4c78683a9068e16b223ccc6306c6345a220ccf906c631121a3c3b70b9a0fd41e783f902b60d1c6d843f5953a0d8c55b415b884e1f249e488d111b222dc44d90db08de183c0ad855881eb218c8a3933901ea44321e7d03f025e04a42ba8492868f023c342404b803a0a5c02593190a9200141a3820f07ea0f3c16983bd877a0d8c532439d99d60d8c61b42d388021ac41ce862f1272234487488dd0b920b743e2872f09920f1ca4394bf0cea13a427a89db13ae0704169908087eb0a54126832d03ba18bc397903908820d8c62683f518711106397862f2072340467683f589e61bd4be94347a87e00720eecd0906c63152025c01d052e1edc002824903ba0d1c88887d1287e15e434c844108f2012c244849518520fd460a44958b9e174424d893907f210040e184951519126e46883c711ba144c60744898b9e0d8c244882719dd122609283630af2146c2e8848907f210040e18aa7092b451c99c861b01421262025c62f0a6219342478c3718ce100428d87c91272173c46c91951892121c44d832f0e2a012a247c363024a33ac68d84010917146c244c34f127111e631782f3088a318c3e284638b9e311438a851b1866100431785310c9a4f248ca88d9065e121c44d804bae22012a222c363024a339c68b84010a36262429a44418af214c43db864d087217446f18a992f3e0694243845908d21a743d7861b201110e61b181251a26338c28d840107fb14d445988d70cad0fd61e3840112710f8e1e393f4868f077400e8297287e0bf629880050c9a16b417e839d079e172416e82eb068e337a175c36305d630aa1e7c5c9076f31bc1b18d22875334d41b18c80868f10041a3439d8b9204120eec01d052e00140ee91110fa250fc2d48699052a093419687c5073a342467f872f03190e761b18c5506d2312a1a2d6131a010cb6686836318b1077600e943f052e077410842f3991e0d8c6a142eb8d3e0d8c62d836918dd0b7663983631a4d0846002864d0b5a0bf41088294849b34141b18c50842309341084295936e336a126c24d1a1233fc68682bf1a0109361b18c5518960da40af42119bea0d8c68241dd803a50fc14b80050c9a04340b041c3838630920edcc2f06c6338a0b0c14102c224240e185cb06c6337a0e1c36319b1058634f81610b9621f446989050386349c22d8d228387070c1e3961883870d8c636416182c233c467c8cfd057e33ba0b0c69f06c631b462283691875050608285cb01f50436290815d2012405c3d88c89039644341ac85b922cd041668f836318d503ee620836319e9028e64283631a7100760028007020a00741f580a302820434a7e81610e4e001400380e108ea569c20093370d3e1ac41a680fb1179043608683ea8283028c0038005003a0fac0828acf028253f40e1834d0e66038423a95a70d3e100499b41c3800e00140a08105003a0fac05181db049e1b44a8e86952e2e03842f5848f2a1a070c40d4141800e0014082801d07d6028c0a081db800a2b3c00388bd03b653f43958007000a53f445e863101c211d437688f111aa51d4ad341db800a043682a8418814700740828795000e0014086834d07b200741f58acf014653f4ad381478f921a7c9a591b31445028e0038105000a00741f580a30283193438880050b9e17447e987fb03ba141424391470a9e16f2086c0a31b5e028c08286d10136093c073810d0e961d340a08c530676535c285831f2dc2072c40d8c4307ea19b20a0d6b9252250bc1a2410d97b61a443d381cb07e9028e00e810501461e540038005117a0cb4567834d07d60f64ad384010a261a2446f40a3800e001445e801d020a093c05194fd000e00141f583d92b4e16c4a3a88d121d2128c56787c7021a42aa051c01d014619041278007000a0fac19d8a9b2dc20064017864d2b4e15542d8841d1d0d04361c980e7a9de0eca051c641000e001400e83eb020a173c7e985d10e2a121c13a87fb10860a543aa8807021a5dfa00ec105003a0ec43dd90a7020a007445283f9000a4c5c56785a3000e22f4051834d065a18bc3e2872f1272234487488dd290e52fc9e688030726175c07340a3803a0414985819b03b5007600e803d003a001c0028acf028e05044c080a2831b1a7c26940a3800a53f41a683d90e661f1c00280a30bae1f7c49988e10caa569a0a0c01d000a2b3c0a3800707b20bac0038005117a05041a64147800e00141ec87c706761eec326824f0422535c12497f107260edc02e87af0c821514a7e95a707f203dc45e93d92f0d03de39587e10d6259da00ec007000a0414326801d028e0d3412682dd0bf61eec29083fd01ee063216ec4150ebd09360028007049a260445e424d8c5e0014290976b05e61c9c12641478f760014003839d012653f4318976b028e))) (q (ReplayFast.packedGroup 6 0x12e29081d30b66561c520905710b21754644911301ba0392009c00d134200340038013009601a4a6f8105a6320a5ca1f864d01c6212456f86b5036e46f43d08393047a1ecc1d940e3a6321f448d0857f061209dc07d846a80d30014027806902464154002806902721c5406ac5b10aaa148a050c00b0dba3f32034c7152342329c8a68309128e265c24086a1231d013e17288a28097193402587b7287e0a5c4138196809700146d9806d0c42006a00ec715009600740ae401bab76116400d841d228e4ce4178865d0a12429c7fb9549108a329cb8c88188037116438a848700360284234933909661ebc0c48647009d004e00680130e0201a205fc45d0f761484804901700f2072430e81cb2e5a05544af4069aa5a1934002845d0412014611c8615005a04d481f4013800e003400983c5000a095c03482970fa2083c34c8051092e537c041c537106a14e4a9f95370a561cbc46f89050a2636943bb4051841e0924bcf864d29be0144add8499017e49dc30584e1079e0354071841a80a304bc028903e80d3004c3dd864d020a01a4413954c80d31eec853851f040e01a4a7d80830496023c28f94fb0e2a1eec8538141005e0cfc0a5820d2d3204a408e842906b215dc14e85bb24da1c2a0a0c45f28da099a041c7150f76147c10380050472020c113885c80d3005405a84e709f601a439789470a1a02ac36e800b21a6114c3ae8768820b0414380954c820b004c326817d0f76429c04d40f789ba182a05ace3d0b96373204dc6dd001616cc087850d0156433a009c0050c9a093c32097f1067a004c04d85a32616135c0d0873681371eec326882708ba093c32087bb0cda026c10481528027093c32097f10f660c1ca1f80b501ee1eec009853d082253ec1d040138c8210dc242801281ef50fcaa684fb00d2251c07ac57f07aa0eac27e40b5849e1904bf8833d0f661eec33680050b660f2c29f85410e6e04d44e8839107ca290434b96930eaa182a033c5a309ae0ae2025c7150c56007680b81850c65004e20483f6801b0074006804b052e50fc00985ff303a110c51e4013803a012c006943f2632152414b8005041e0b1429380130372019c1de829480cf0b4c196824d00ce02d42798344816b18bcbe98d61148d019e4128d0680270edc2e481dc801b0074025806700260a5c01e87d10da65dac2f79771080e1d7cb4381ef001a56742df87b30711004e00e804b00ce051c14b91110af21f4434c86d30c9a00fc78685ad049200f40028521016a175c0a08013020a03d460b8343182903d607a80f71a1d041631787d10d3244442bc8d151a42056c2e585cd07f233dc0828ab480270d8c01a801304d2316c4bc95cf016d004e39487c9068602f421383971806269c46f88e511a2240c47788bf269202dc0b4872d2b36100c27a828b002505063268141011e2b0a0a3c297222215e43e886990da6193401f8f0d0b5a09240028479076e0ea42e585cd02b618bc22083f507f2041621387c905be1f4434c91110af2148405a903f29f6175c02e81290066120c1fb85c50f4e067c11e84b10cee1394472889b117e45aa07bcbb304fe241207ac7290f920632033c04b003a0a5c3db800500ce44443e8943f0af216a434c80a381ea028c07b810502c2051c67f8cdd0ee2173ca3a8cef11a243b40d288ed179a0b3c64b41478c6206fc2e785d1028e070c5538c0f034a04942db8c92837f1f14395818d0529058612681db1a26306c20081252696146c1a741059a0e34cc68a8ce5006a1004092848a81ef11e40ee83a919ce051c69d40a39a1a0bcc051848f184503d61b1803501ea010c08280f7189630a462f83c7269503de3e380f706d20a5439a85d1151a43b40d28bb517fe0e541d240f7849a30bc6f184010ba203dc54c8395034a301a082c47903ba0ea40a38c3281eb3164179839d0146319c9a591b30179019e00e806701e903ee3db87af0f662a6a07ac2970b5a52a417e821080cf007402581d301ea0a5c12480050c9a019c0b080fb05ba0414175872f0f8a337c0c68d0e81eb1b4c07a41618a42092414b80050c9a52a483f885902c210243408ec10c9631da0dcc6b10d36076a07dc5cd0c9a001414b824900ce14843e8943f0d32058407d8363037e085c12a8cdd155a13cc0dc42558e561b2413f8930842f34cc68a82bf19c906fe69f8d1b19d60d0c05140fb800a00d40df80fa83a7072c12a807a837f17341248297000a1f44a1f869902c206a454982690373271c07541a98e561f1c2ec86c92cfe24c427988d3127e4d241fc80ea81f7173412480050c9a31b461b8aa118ce1ac41a180eb014612fc36988e901e9019e29083b70b96173422083f5068253ec07584bf0812019c4a681852d0e06e40e9807a81eb093ca6b835b06ba50bc0df888081d740fc29094fb025200cc241833906321714b4984ad2dfa12c2061c5d909e61f1cb3f404b803a012c06187d10da61edc2ff842b147a1fb46bc90a306a1030e07d801d009603d42c283470c9a00fc88880052ed61c9c2f7862f042e030c060903903520d8c13c8a3909ca08940758401187109e63818a8483535dac39385ef042e030c06081a91472139411283df01d506a6381894e81f7012c07a85ef000a007402587d10da603d42c2824d042e030c0608699222215e42e785d1087203ec0d48a9881eb) (q (ReplayFast.packedGroup 6 0x5420ddc36d022d06de0db8b2a83730db460a41b786c62d2a0d2c1a506ce0db461141a596722d620cdcb4506c62c920a9c36718dd04661b18b30822f0d9c60d41158d661ae4619836119cd0346199825d2dc245fc21a835901a2053a077c33322d204b409392492dc1015e051800d00ae44442d683330f6e193415d864d1751015e02b80ef06da015c05181192a323e8455440ef801a066c08a405781460464006819b01de015c1b68bcf1a46337c68095c10d6601ac2cb84010cae236446d889b107e2144237826d084608f4b0187270ce2347c34b86411a420aac3958c992152349a02bc36d0f6e193408b91110fa200fc02b85790d321bc4279970105ea582c1ef8401192a26d44138d06822f1bc419981170b92336a08bc6b30b3a13cc035970105ea582c3be8401120a241c4818d0d11a620f444c90e9048e194413684711a0a18b43ce823d08460d5c581869681df066c05183330232003432680ef22221f4401f80570b5a1a64370815307260efc08b8b9917062c7c5a68b3f08025704afe95f9172e1aac64584e50e2a1bea08bd70503c61b04156844d2af903be006864d01de2e645c18b1f173a2d8435884012b82504c3558c8b0e56045c5cb860329620bc2077d70516ba1b040f186b1055a55f4482890f0b92213444395d901de3f1a0cdc00d0c9a176a0cbc19706da0d9c60b4197965a0d8c5a6418d86da0d9c545418986da0d9c607415182a25b6c059415186b20d5c0a8805c82a71edc1ac83570cfe5aaa08cc037014504567d08b6e803344443e887b7067e205400c407f80fe19fc08c4105875a05341ae40a3801a0a82017c55f23b100660168019005e5a6427b85ac80431f44996800d800e1934002800d0112007c01089bd0b060e1c4e780a3260a25740908105061e0a3c3538a5e8147001c00683c90043003408a8f5d001a045414b8021000a50fc88885a902a615e498c87b7003e028a0a9c64d002e00a4bcf8238822b008414b800d002e031405d81fb25e21934064808d010e00ac28a8115083a0b6a08ad3030019008614b87b7001a032406380c5017600ac0138017000a1934a1f9111087a444c0a99305263216a409a9357083a4c040c48635022a00820c4c64d020b005c0148238804304140104153801a031c14b80c9287e054c3b2943b14d1054e006802703121f441d7847d02a506260068297287e022c04680c9018e1da42f1870a82c300140b08466830f174454f4185800a066c8474147a04e16d40a3417da29e60cc2b684e282cf0cfcba1410587d20f32050d0270b6a0282081c4872012170c3d787b30396255c1ac407f80fe0462076cca70fa203b404c409d8492093c2d9839107961abc019819b0a81020e16082050535010600586dd0b66043c86a40138d160c62006c00d000e004c020809d0106059a04cd6912b49020e98c808304920a5ca1f87b7134219340be818507560eb40828791132e0574325814b01ae07cc04c8ec1119d026603780990205061698c87d11342039c0828277061a05820bed1a1201a329c1878309183e052a0b3c007013a013c1728167038a5c5c29381bb10221fdc0b4c24f06b60e0c8a74167800e0274172804f0106059c0ae81610756265c06b81f31cfd059e0f585f12bf505860ae894707a905762f6847f2eb5052e1e89819128d0276326809d222216b4888943f0f6e149c2398aab029641f4351839f151e51c43fb93c5268a11d42f3414b88e60a5ca1f857f194e052c1c983ab01ae19bc9b78475089d052e3db87d91e320f543248724813b36cc036809d061e4cc410a821e813b01b44d08db3000a052c9b7864909f60f541d580d703da0274b9041559c821724704414b80da56ec6d980050c9a00c40a584ed1c1237ec6ee873b031a357a0a5c5c918e238e46638e411c220cc439d961480630014127804b075a01fc07b814b0e361b4401840f7849e01fc07b869680ff1ebc3d381cb00fd03de88e80f70e8d052ebde84e109b61d1a025c24f229e138ca7781cb0b810106009800d00965edc0204067800a019c98586c5033604d2020c64d04121eec00283b10106119c87685210c9a082400283b10106119cc1089a102aa010418e82990e3605e418681f52dae092c0eb802d003208e2020c64d000e08241d880830a4200142339821134215740a586dd001626843b0852130421474020830d02b7354cb2c40418a4260844a381eb207a01040b58f2c82ab193410483b10106148400284673042093c1d9814b87560eb452c80d681070e8c78c8262809700344d08013001a012c10782490fa250fc32681d3010618d4a38814b0f22192c08c83ad02a703b41ae414b8a42329ca7d80eb00fe102475a4083841e09243e88699052e50fc1e2800504ae052c24b8082829714843e88699041e0a5ca1f87bb000a1934add8ca70fb2184c03f872502e60c3c78c83db07260d7c06e83f92a5a0c4450e841f11a2236419785d721d221bc44d837d04824774658404b801a004c0258005011e061a072c52103a616cc12188591912059c88980e4823b1484add8fd729f6052c324811d014a4cc4c118215129a082a0a5c5210f7616cc087834108da1d842ae814780161b7486b404b800e0504aa695bb002a1934025811d0522073c05a80ab2a5a531c34c838c828355cc71c411d800a2b0a022c12f0089) (ReplayFast.packedGroup 6 0x26f2010c019001a001c0118b3701b60154011800d00322c8c01080070c9a028c18b8f9d134251cc0ef830d03e632441c9811b0a0601ac7ac80350e4e1d2c7da8c83126a4b3a079c18718ad036e35c8c3480d71c7418b94a50e621b8a02ac0190046001c6389817000e00640118c710042172c7eb8c46809348b41ea40238046008400680191646193405183171f3a51cc0ef830d03e60eac06b85031eb21d2c37140238046003400c800706ce07f2011c00d0032008400383671736172c7eb8b7c8043003400c8b23000e19340118049240a2cdc01084d700aa315c09c81230dce01142cb8fcc80ab008402480230032003459184d70c9a481482b82c30216474c37381708043001c00c8049001a2cdc01d9817000e00640118049001a2cdc01d8c8d1646268464881cb190601543dd85cb0042311a02ac0070032553a024c3670046003400c8b23000e1934051804909ae29ec02a85d11715015626b845d00aa023c260405580aa023c1914049801a00640038b9b009217245c540498032003459189a10046193403588f9003200340038b9b175e19343738b6b009213cc867850d20ae4dbc8e994d11e5605ac81d406b803200340038b9b17622ebc011864d17260a7c2ec88f90dce2dac86a84f3191244348674023801a006459180070c9a008c06d80d30d66040c0798c5701461b9c022840100d6045c8d08ca705b227b208bc13902463eec9c48ea48207036c003801901a61acc0068579008a03cc03582a108ba00d431883bb011e311a079c36701b7008c00680191646001c06d8b8b0542174453d85cf23422df418a830521de11aa06dc019001a001c5d78b230f762dac05189a11d3a2ec45d686310e5640e48768b7c804700642da800d00322c8c003864d0b66008c06989a106ce32440e582e31905034e1b38c8c808b0d9c61a403b86ce31c2011c0190b66147c006864d0f762c8c0038b9b0542172c2e68b7d14f64dbca7d80a509f6608c4f689bf2662084c11b40198032031c0628087004e005c044800d0c9a008c19989cb006e4c0c8b487d1026e00ec98c814f22225b840688359034e1a0c30e93fc80774c0c013801722d204dc01b958280470064006864d007500663db800d0c9a006498c91110b52008c199804501a1008e06d8019222216a407980d3031210043e880230d9e1a642bc93190cae236444d836d06ce01ac08b81b9084e11ba079c0190fa2008c06d91110b521edc0df885501e5008e06d8019222216a43db802301a6028c876836d06ce5c3a011c01922221f4406d86990b5215e498c87b700461f64bcf863501e6329c0f8900d2342184c1d5831527820af40a7846b0356146408f810307fa101420083671849040e326841706ce51ec4ad40f386ce2a12011c019222219343e8800d0dc203e406d86990b524c643db81030fb2329c0f8900d23420eac19380cd01e6463c0d381ab02f616eca7983810c7e12c40118724820719340b285d106ce2a2417f8103153905960c183670c9a2ee46008103950a0bd408189b50069036e326800d00324c6488885a90fa2071436780d10d3215e406d81c90336046420093c911b2226c45a81b70a36109c29a816508dd036e3269319222216a43e886cf01a21a643db80f9037e15e406d81c30ba2036a081c7910205036e5948b87167a29cc31780da838b00643e891110b524c643db800d0c9a1b840e28333008b01148b48057025a0ca410d88ce808b0ccc3268044838b006488885a90f6e003405181c50392173c87680c2838b006488885a90fa24c64006864d2f3e18d45388301082e184c65381f12342053c9e0895a838729bc5358a750802049428d83fc8207040c30d869c837f4a4c8d040d1866603448b4821b02a1060e1b38c5480af44442d481110fa101160778ba88033015c00c8959008a006402b821b22d2013419987b7001a00dc46588cf030606fc2328329093e20bc0a885bf2efe28f42eb8b89157a17946da41bf86da208a0c1c6ab16de119424181d8808b006402b821b22d20134199800d0c9a04ac0e18253037d006600c8057001a065c4d09829001a5e7c3db8183008a18d40eb8db483070034bcf81c50c6a060c0ebc15306ce242401a8c3d0c621cac81c41c596c22e645ce8b970c621cac81c808f16e5006600c982900ad006600c91108043148423683408033172c02b87b7001a006401090ed0353030c1b3836d0b8d00862e589a100fe008431a818386ce31b2010c08f16fd00662e4800d0032008408ac1c901a70d9c0e24021801a006440f80210b961edc2d280d3022a0d9c0dc852108da060c1b68c1083071f6c326810d035200d2069c00d0b9a063401085cb0f6e1934290846d03b6030e5a38363164d00662e58057001a01fc00c80c30c6a0d9c62240c3811e2dea03fc7b7008a18d40eb4045a1da2dba00cc00d00ae00843ed80190fa21a643db864d0b4a01fc29081d30c6a11b411b850d025e01141b395a102d901febcf85cb0c6a2d6c5b880c316f10066bcf80f90fa20e7c2d2852103a601fc00c863501a64f140c1945e831b0634535836314d907260e48b2883b753ec11b41d786ce56f202dc33303f23bc41ad827100b5073ec1486e083971acc39794af120e09643bc411982322d420e4c363169107161b68c1283870ccc3e8820f0d9e05420dfc6e12c2e)))) (q (q (ReplayFast.packedGroup 6 0x172c05185c901025d5c074c51f014f1eeca9694f8813b001c02f40819342001c01080150b96028c2cd828d0b9213cc04e808117024cf42ec892106de03aa04ec0a70f72001c01080150b96028c2cd84f30a4202745bf952d04624abc2368b76813b0084290809d014f001c01080150b96017c051cba5014e07f45be87b91252103c29086292b0e45ec4df401589e6008400a85cd0b92172c093859b014604cc0748d4900423f4c81887fb025e086443540e9851a03a41d3933d255e248421087fd2ec255aa074cfd3081e2b3c3fd8353255e199c366955e8147172c0108fd301d204dc09380210226028c05bc6cd0c721aecb9b40a38d5a166c14685c909e61db41c284210f9a246c49088ef0ffa1ddc05b87272afe028c5f2957d0efd03a609b81270b360a342e584f30eda008425c89210ffa1ddc393956b02820b8495780e92afa33f20a0c7270226028c1624137824e04ce00387f2825b589468141278042001c3e985cb1fca3f4a08ec6a50685044e2d98030820b08f40844093849e15343a989430fae1fa426e809281d32f541b28bc0802b268400a401ba68e0ebc366817c802b006c279876d004201042e685cb002a5664074859b020a2f046428aa102be31b48b895bb1252148448d8c0d003a23bc1678034820b1db499e92af124224646fa8c410ffa43a42908777205a010a074c76d008256642e584f319063244aa78c4701d2050c3249516802b00841b5801481d7166c99e8923119a24b4762826a802b17343dc80eb02aa005458d85210e3e53ec20795870c5226fc2a284fb020903ae2e485cd0eda01043dc80e901d62c442738dfb09f624a438f9031081e18a44df8105ada6120c2a8819f2dfd03ae27986a50f8a1cbc01f81430eee175c1c9890511de149c9a291870b7e044c23a90a30526549c19a903f01d60406a38863b28d903ae0a681e101ba04041e98649028103a62e585c909e61cec075803f09ce03a46fd40eb8bb236a46ee80e98a420276207958680831b3431c956b049e1a4c26f80410612251c3b3810515221ce2020c24f0c721ee4366956b0cda1a4c26f8d6707ca1ce4bde83d480630e444ea97e6803726842798021000e006c63d8c7d051a166c99e8921255e1ff463a87770e4e1cac01a86410b9609d461f401b803617342e485cb0042001c03d836b000e37cc58581810239006e279876d0042001c2e5804100f602744b0801b006101ee1b58dbc8083172408785b300161b7486780e92f8a5bf486280410c2203ac81d8dbf1baa56ec82b80dd00f504361b58e5481d717642138e48814718ec13a4055851241da01fc72f21f50086010803f032e015410780ea80ab00fc01087d1000e1fe40cb91110f6e16b42e6818d0a4224a409387b522f6253201fc021000e3fbc01f820f01f900fe02a8fef007e001c01080db1162033ca1f87d10d32045c051810d18ea0d0c01a40a3a22216b400380211fde033c05185cb0d0a03d2051c0071fde01ae03580ce80ab008402a80a3041e04ae0cb80eb8b920452051d31b000e008402a87f9288a001c01080550ff2065c05187b70b96074c290892906961ed44a6833d081a03ac0d441278cb20d4a02acfef287e001c01080fd041e001c010805501f9045e62e83631a2103f60678ce90b92581202ac0070042036c45880070042033c06d80a301fa4b7c02a810d821a0d8c69486a519c104361b18d291a2233841a18d2a820757fc63e40fd800e033c2e5810d01eb30fc1b18cf281b7001c14b8f8b0ff1028e01080db01463fbc0cb40db8042036c2e6818c81df148431d8c7706ea25cc4a640db9fde028e01080070146033e63483631a39028e003802100d7173454b85cd06c62ac202acc7d183230b463c8c75180a13cc1ca86a50285008601082971f1608ca010c7d10042033c11940219fde1f4413e87b707aa0eac1d680550afe035c5618021263501560038fef12c21f441398fef2222169412480fb04725e1ca92402181ea1f649b78724803331a41b38b94801b44a4a6880fc800f1934003800d0032008402a8029002e08d4531936b1431015601083330f7a01ac02a80a322d2049c0968e748147015403580a30042006400880ef01b608ac8b483331de200dc785883b13ee3f643de8261054a0e3c15b87d881df015403580a300420ccc006864d1752036e1998aba80ab01ac010800d0c9a0154054d169024e04b4077821b04a5015600c800d000e01540548103027a001c00c813700424dac06d4103804202a4199806b22d21ef433e81cc81530084199800d0c9a2ea40108333001a19348b480b302664922035c0a300420ccc3de864d022e02a48b4812d00d6040c10d87868207008419987bd001a19340cc823481b7173c06d406b804202a48b4812d024e003408b80370666006400887bd000e1934853883100d62e7c36f85290592040c2328203064a474c76840a9801a008408b83330c9a02a40de8ba88153028c05483b1022d02a608b80a300420ccc006864d01522ea43de930b0256147c362883081531c5c0de822b0152079209bc36d1a15045e326800d01a20082081cb5717620f8c5d540db86da33ea051c055003200840068007014654640fe836d2d81028e00c800d000e029c1b68ab880d735041b68bae808f04ac0234055806e008600c800d000e00844c1802386ce) (q (ReplayFast.packedGroup 6 0x155402a40bf800e222457189a101f2537c3c8843f017e17445848b0d0ec202fc2e88ac5292e2c1205fc7611aae37b42238fc2813b001cbdb8c7b1ca2386458580dd0f8e174c6de852102de1e44c108ccd004210ec1988e4d08661cac04e804b072628c43f0409d9afe391c00586dd0ec2247203ac0911f460002029c55d1cc636546488e251cba382466b8e6100a63a54352851b066218dc48940558aba1d847e740458f721f643898262807336445fc8e211cb6335472f842700a900863dd83a1017e10442254015802a2e92006c039001a00841b98c7e804300340108039008a2daa01dc54b2b3600ec43d9232807301d401c800d06d630aa03ac075134203ba03ac07520560272077c00d0042569a04ec039001a03bc03a809d00720a34006810d186630bc397859f255e183c875410d86d600e2080c7cd12421ff440540ef86d630da03ac039001a001c2974039801a008401c8d7480770b3cacd8287073500e601c902b00e900e60068021186a00840068039013a00ec4d095a6813b0034010801b2b4d00ee00680211b2a36445ee809d0072361c01d8d8d01de32b496f87fe81df18dc3e2872f06620b3c80088f302e624d4b7d87de8077172401d8d5e813b01d40068021013902ae3028d6b001102762e585c91aa2044c6af40758042003401cc0071afd0036006902b0072001cb218074801b00e403a800d06d631ba01cc09d015601d401c85c9249a3522055c039015601d204ec075000e1fcc01cc9a100ea03bc01c902b013903be03a800d0072096a051c6d7014d00e601c902b014503ae36b821904521aec01940ab801a2312053c229014d028e03a8039001a3f942e5817680870dac021403980ea04cc055831d00722b2c1bb4039815600e403a859b051a008400380eb047e03742da954912320e4c87480a322dd03ae00380ab00423f5c074c5cb00f701ec61f40d38b9a02d61b58a96815701d400680b4807300e481580ab013a01d2055c039205602aa037c24f0da20c741bb9659049201bc11c40ab807201d400380ab01a6172409640d3800e27c400380d312c103760868c7c81a71c6c18e822d0afe43d47fb954905ae16fc2e083ab08fe2402055c0750072001c05580d30b962082069cfd7007102ae010831d2a963f5c29088b90b66171482b80dd07b500e6006807504b601d4146859b001a388c3e6891921d202ac12780b50d9a18e4ab5801b15221c9c5a78667007102d60038af88157003403a80ab004203ac1b586f681570a342cd8e230f9a248447180071ca6391470b85c91446172c6f88e4b0e0236ea053c24f2a3a2534ba28d6680eb01d4010800d1c7a001c8158e2a81031f1c0534075810240ac03a40a792aa02569dd8a2280eb01d401080070029020603a800d0042034a03ac00d0042001c0408075175d02060038021001a1724040902b0b96172401080071be63f5c6de40819ca2025405a8e050f7224a420781130c5240fc4df84830aa2067c92a4075a0562e92036c5210f721c4c31d854d040e31dc4b98457067e0cec4a6849307ce247a020c6d704321ee431d8d4d0e7208a4b7a89bf14360cec1f0403b8a421ee4389863b1a9a51b448f848d1acd00360068373001a008401d800d0d7e095c01084f30b920204020806d1b665a545f395bb05ea1df4482884d2b5a0a14268863b00e90106010800d0eda0102040c2570465010612b8007002a03a429085b320ae41fcbf3845123a6143437282d0802b0d9c63d400d804200540068b9b06d62cb200ec521014d003600a801d0ad226843b68015003a0104040801b00420034146852d024e402c2da872f21d6028e2eb80ab14fd00363b68015003a0104040801b0a920a34010852d001a049cadd80a301de15e419b864481df1cbc3df92af29aa43ac030815909ea13a40e08a0d141e0e6484040a3806219242bc83d507265352006c081003614b414682af0af208fc48c90e9001a0daca9b400d80360abc2bc851f051a1c7c2079031001a177cba4936f205a18044a39471027e0f4c141940a8083007400a85691342005400e876d0146006c01080ef0af60104375852d0202049e1b58c6a8203536448c90e912421ff4146872f255e5354a5f81010ef213d427481c114662fac51782ef21010406a6c891921d224843fe88e3051a1cbca6a94bf02121de41c985d7047a0bb4b43835d045a053a077c0a3004203ae29085b320fe2164206821913620392051c01d002a02060039642803b00540108461002a00840038e2b010226843b6801b1c661a945f78e41014601b46d985272b76331c00e85d72a4e02ae85185dc803b38cc720872f0f8a1db43ef803f126213944778413059e007471c40a38eda006c0808e330e5e1f145f78c710eda331c05180ab2a9a1ddc8a28929120a175c43888ef06fe1774b438e39091a290a051c0310432028c2b292792689028e818840f0f72028c4948353076a0fb2051d0310a3e1f1407787f728123b4c64384750c6e175c99f4081802a00843b680071c56006c71986a51c22109c4d080210eda001c715801b1c6639043978e331c221f2463885b3021e02040368db31bd256ec28d8125198e0cc4489862d0c6e38e422b82f100f2358c7df4081806202ac28690cf21a2129c85e40418f861f04706401b8036010200ac021002a2c8c0038021002a) (ReplayFast.packedGroup 6 0x3400087cb0096008400680510f7208a410c88cb0012038400d881112f655a41068762801300340008021036a004c02882290432232c14687cb003616c42aa805d294608fc48d892111de238c004806f0d6900263e585b10036086431d87130012132c06090730a22198c22488a680270034000802100a20a342c681b50036158400983230af208fc48d892111de238c03783f30ba62bd40328ae680df0dac22a83b909b200d405e82cf17fd004e00d82290432232c31d871307e2004c302800901560c6c45480c10216596433189cc80a3001c571952d00a1008600680010f96012c7f2802080cb0dac6408c33144600d2025d1a1032a0b92010c00d00424154b8b947103c205a44084021800e000401080410ba202d2010c00700022b1c57c87cb01ba003414685df0a4209bc0b78021304215e499e852f1242238c032804b07260eac1d6892d01ae175c9ad406586d610c463a404186d6313a000c00d008201940008b230b0a045403785cf00f101060328001001a010498c8b22808301940208001164606943e88f8b0d321b2c40f817f00ea020404884ef1fca01e6061836d00f1024639787c522861ddc1c9890701ce23840824081836e0d9c0dc407981860d9c608407583760462032c001001a01d40f891a1201a329c1d580cd0c4e17ac000800d00ea019426b801d0b6101d6000806500ea000400e4075827a0d9c079406580821ee4032406f9fca0106000823280072e141b38c4e800301040018001007f1b340534001800600340208fef000200fc98b83eb00d33f9420c403f808240ac00680411fde000400188bd069a569c56787c500d23f4c277803f0bae01b42e783ea80db168c452851f122e15ba034c05307d617443fd80e115f6120c6b340538b4602e2022c5fb1dce1d4406b8a3b0a161e92001c0412056000c00680411fde00043dc8045049e1b34ab58639274608a410c84df0cda00cc35d83e50e7201a443a85fb030a014c2d8826480d3093cba997bd2b49017693b979b07de10fa022c003001a01047f78001117a011402e8795192101760208fef000230841ec834d0f920fec00183eb0e5e061c02e8865074901761c9839527260ffa022c00d00823fbc00187950089014e7e983fb0ff604e40918074808b00040208fef00062b3c1ec88bd07d60d3439795a70b62155421384190e3e014c092804480a75e6cbe2965d095d011638f90c71f7e1d8431d848700f2132c6b184d480070104815800d2f6e01043dc8001008a30d45df8c8d18420bdc001824f0d9a55ac31c8a911ade07fca8487270e72311ca88803509de0ffc3bd907b05550116000800d2f6e01043dc8003049e1b3431c8a9103fe542411495b30e722734a88832f023e0ffc1a483fb29fa217c144886f06f60e4c1d94003801a0104001804500da1052022c00d00823f942a14003801a5edc00083d92b4e2b3c45e83fb069a3a5439786a5000657241d2890707260e5447083ff02120cec11e838a8007000400697b7069a0104ad388bd0d4a2b3c39783d91d2a01140298cfb09de116c01f8143120e148413d85d707262384b438109029e000a029c18f0d4a5edc298860d0922103c1a982190452273435781291ace0f7416a8d3d1446020446f85e111de11dc9994045869a22f43528e95159e1fec2e98fd3008a34f4511808111be175c47795df06310106000800d000e010498c8c7b263201a2020c0070002014c020805d0fa501a600394fe80bb001c00687b7052e44443e8943f1162045c124804f0d32146c0348c9f020600f42e785ef2ed65dc4393839300ba30645dd806f187d0176bb58727000e0d8c02e406f835a0894b23405d9a5233cc3e4842700b901a628d800711621f1c2e7806918322eec63a872f074a0e4c1ca9393180901a600383630f8e33846948cf3084e1cbc02e833b03a9017664d8331122618b431b80df1a55014e0008041000e013c2e895431561013eb028d028083001c000800d2f6e1f4a000c00d000201740d8804f063a028c02086d70e320c343d28179243e140c185404f80a64c6400d82b91fca013a02ec00d000200b4029d31909ae168c172402da632001c5858067017d0006006802d063a0c3400080398dae1e94281850b02b500060168297000e0034b998b0b017e00b414b80071afe38640378e47084e552c006973316162fc463d831d061a04842c58039015a36f40488001034204fc02e843f1eea3d3c0ab81451ebd00e64d0806f063a0c34aa59733052e1c0410083ab02c100b600680691fde1ee400d802d134207c48d0900d194e2b441768947072608247f2867315fe1f640a58e950f661c4c27297c50f1208ec029855d0d8600e2016c069003600347f7802d11464d7402280558b62048c2aa813900a9011638f863b026100b600d8fef134201147f2802d05f215742ea817301c6174c58a8b11154a2a7c04e8a8681c7311c65b8dc517c2372c04ec3311bbd00b67f78fe50a421b6c4d08045003618ec389845707e225cc18d830d005a15142a083f90af202745668b1115ee2c6c56e86a50e5e4c7cb4b8899120d02762e98d51188e37146d484270d4a048404e402d826a017401680aa813b15143318fc080d3003403484d70412038c2d84069801a001c4d0809d26b204e4034943f059502fe2e88df280d3268405f80690b62))) (q (ReplayFast.packedGroup 6 0x2a001c0190012000400380030017422c00640038016002400080072f6e1b2c00190210e46173c0094019803200c200dc01b00722d8200dc167211e05d4286801b004a47640b64025878a0d741ea85650562032c0588ee90076009490481071b120f3201dcfb9020e403a01cc3671855006e0c983671d1e054a00cd08b0001002e000908b001600240008019000e003200cc0070032083c03f401396ea0d9c61f400b8012001c3fc8009000e003400089a100620024003915d0fa25e7c34c80190016004c3e385d90c6a00e400d967f17420d9c01a403997460d9c63c403180120004003800d039e1f42016c1b30fd100961518ebc804301241eb40158f721ebc31e894d195600ca009cba706ce31f2006c05f0029002e5c8836718b900260038013052e002c004973320561fd2004c013052e002c00082230012001c3fa858f09fd002e009902b00260a5c00387f500160004009871d06260084004400b8002088c0038025001a002ca3e4025801a0a340008013052e001c4d0947307263e740e380dd03ee1ba407f918522f900867ce9473045a07b41d580d7294a19ba009c0012116000400980211ae6002498c80248043004c004802103ce00b4010800900264c647e993190aad00b601680210012004c98c80530ff617441f5402d8012004c98c8021004b001c3fa40218012004c98c8001000e019c1118021008200942e7807a804b0004004830f14b20c349b7811a8043002401680138002088c006800715f2001c01087cb01d2004a010c0070f961fd44d080dd0f7e0a34010892b0e561f2c009852f0dd213cc33c40218002001c3e587f500421c043104021800e1f2c0698012801b0004111800c803b0b9c37c400d800e00343fa8009041e001c07e400d800e00340578009000e44442d289f0801b000400680071c56023cb11400d8e460c3c78c801d014a003200ec30f07b63c641d687b70e4607dc04f88270105002600082230042001c3f9800100120074010828d06260a5c00389a128e60c3406e852f158e29641c983ab01ae16248be85032309007600082230042001c3f980090002001c00e829113e10076004800128e60eac1c98f9d038e00844d08007052e0a342808f590e4e3f5c2bd917d2c220072010c0092056008400482970002001c3fa8313052e001c8d0954b061a2964585811b0ba605746de4021804240ac004402180120a5c00080071c5617241488df2803b001c715947d134238b200dc18b09e2352a006d4df0105002e2e68a1e801300048458009000e002c3fa97b7009e00342e780f4801b001c005800d0fe9002e0048001000e0c3c78c8a5923420c341d1801b003a0854110800b049e1c3c010849d15c5008623385b080173c641878a592342006c1ed926107461b74005965906aa05c425585b0803b001c000800900360c3c8d08723011e04e49ac80d480370c3c8d080072f6e18d457140098002422c004401398d20dac7154009801200040038013021e1fd44d0830f01ba08b400d801d0e860e4c057828d22fa1c9c07b401d8a1a043c2d986dd0016026c8678af9031614ba00dc007002600043fa89a101ba0c3c2d98009266208141a086210eb61d840a380430ab9004e0008009000e003400980cf0b9603d2009c00713421f44a1f80ed0d320e4cbcf801b1ada38a471680131c4d006e00d85cb1b76352c6db811d1b71006e70d8e171aca3854009c18b0285003631a8000801300041118009000e01aa004c001044600240038ad4801300240008723061e0a9c7b9931b0af604e42d783c504ae001c9ac80a11f5e19a412787431f4a0eb416382452392215c17d919d01b23ca2004c0010e46268481080e4800300043e5800d000e002400987f300364c5c0348d48803700340008013000e1fcc01080090f962c8c02288c50f7217ecad3801b1fa600f42e78d49003a0e1412786cd2ad618e40498693004a44741ae87830631007603087272ed5006e0008013000e3f943f9401393420026000800700121fcc81580010012231400480010f962c8c00387f3003a00fcaaf80131fa62b3c39787bf051a0034ad384ef00c245142ca85d700da3522009c0010f960024567828d00364cf448c90e912421ff4471891b11de003400e80131646095c18194d5297e070401d81e8803b000400480070fe640ac00080090f9600747e98acf051a008499e89210ffa23149ef80070fe61f2c591828d08b64c7c04b955e803b000400380090fe640ac00080090f96001c3f98021164602dc0008009118a001c3f987cb159e0a3499e891921d224843fe801d1646557ca5f95310bae1394b438e931acd007600080090f961fec00e83c0804316849ef401d80021f2c0048acf000e1fcc591828d001a1c7c00d801d118a1b5c28280eb1036223c5ed91f9063e1c9c26d80d722fa05241c9972e803b002400d8001000e1fcc38f800d0f961fec56787bf16460a340f385d11a92103c2ef852100e66084495843b291e04041c9955f0d9a60ca00dc001000e1fcc3e58b230af200c46a485952b4d004e1b889a28013000400680090026135c2bc822e802700040048013003a143a009c007000200247f2805e801300340049733063a0c34009803900a1004e0068009063a0c34b998001051a1f2c003850510361e9436880dd033a08041d595488013) (q (ReplayFast.packedGroup 5 0x42c180db0006607c06480c7018a02ec043807d0056009c00b808b00520224003876500164d5403880750656207c0069319032e07ec28a817f270e13cc0078729006a0d9c772400fa186417c8418f27203a425c7c1903700b21094166825f035e0aa48d2400d801200042c180db001602ec00b80710192031406393550006607c3b287b9004e4d5c04c80fb069652dc1e191110fd24c0c09d812b0c3a058a005c00100063fbc2c140098002000c0049445001600dc006400b8002000cc0f80c9018e02ec12786cd2ad6002cb2c831d08e61d9a005c24f0d9a3aa49d14009806e0004004800b001b003c1b980228017003400080bb002e002406480c5018e4d5404480030f72021c0138f8b0fa2444498c820f0276004c39088770cb6198c97a800b031e068c1e894ef003603c41b385cb1335002e00187b900020314005802f0041004e00b80290461003e4b2836b1305003600080c9018a02ec063800926aa4d5ca17974a801702ec00b8071018a009c09a81f702c50026000808900125c5c0008027002e003400580031fde0004064981f018e1dac91e981f0192031c3b59303204e16d4ac080c50176021c04481f7260206444758fce80170004001981f0192031ca1d83af2a921d92004c0011dd60004013801700160024006d3030275002e0008027075e12a2004c001018e0324001981f0ed648f47f78009260a4c0c03180548013005c05d9113018e032406293570b66003a001c001000e00244f08003001600dc4d5400b86d60d9c528943f12ed00261b1836d135600144bb4003806e001c00080c901760234043802b004e005c4d5836b06ce29444bb829700064c641078515144a04ec20e84b1024a0de45084003800202ec003836b14a20d9c4bb89f9052e29343e88a49003e032406380c5146a4d5c3e4827301321e9c1c983af2626294c5258095290d000600980090002000c31c842c8007002400083330f7a004cae98005000e000c005931922ba0034023804d002a086c23280330816059c33f95ed03a20db402d86bf1a5900560008009001a013403b40138002004c00480052f2e087400a842c8027004c0008005000e003401b800b222200644ac800900020ccc1ad855f02ce00143de860305d100660008013001a256419080008027000c0008005000e4c9c005400980020ccc0048013050256ca009c00900020014054800700020014001800b0012003400980570222570a009c00900020ccc05982510f7a19f4557400980120004199800522d208740a8400da2d20002004c0090001002e4298ba506da34ba004c00501a1000e01b80018012000400380030fa2) (ReplayFast.packedGroup 2 0x1000e03140018009000a002c008833305661ee4ad989cb003a15acc0f80c9018e40ac3b392212849002e00294450005001619980050002000cc0f80c9018e031405d802726aa0d5c0428011222213e47c5835b0ac600b2003c0090002000c2c194450012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41948 : (runProg 6 (evenMask 217) (s41948,get4 s41948 0) p41948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h100 h109 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7295,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4504 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5330,Z1726,Z1726⟩,⟨(R u109 Z2440 109),Z5784,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3613,Z7677,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1015,(R Z4925 u100 100),Z1015,Z1015⟩,⟨Z1900,Z5409,Z1900,Z1900⟩,⟨Z2645,Z6470,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z370 71),Z3825,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1208,Z5040,Z1208,Z1208⟩,⟨Z2059,Z5610,Z2059,Z2059⟩,⟨Z2758,Z6858,Z2758,Z2758⟩⟩,⟨⟨(R u109 Z629 109),Z4182,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1484,Z5148,Z1484,Z1484⟩,⟨(R u12 Z2246 12),(R Z5697 u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2907,Z7027,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,Z7417,(R u65 Z25 65)⟩,⟨(R u82 Z902 82),Z4564,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1764 u100 100),Z5350,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2498,Z5814,Z2498,Z2498⟩⟩,⟨⟨Z291,Z3665,Z7771,Z291⟩,⟨Z1073,Z4951,Z1073,Z1073⟩,⟨Z1951,(R Z5522 u100 100),Z1951,Z1951⟩,⟨Z2670,Z6744,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z452 12),Z3862,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1228,Z5071,Z1228,Z1228⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5634,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z2816 126),Z6874,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z689,Z4278,Z689,Z689⟩,⟨(R Z1579 u27 27),Z5179,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u12 Z2262 12),Z5715,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u57 Z2945 57),Z7081,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7576,(R u65 Z63 65)⟩,⟨Z940,Z4662,Z940,Z940⟩,⟨(R Z1816 u100 100),Z5368,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2544 121),Z5852,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3742,Z7825,(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z4993 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z5554,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2686,Z6785,Z2686,Z2686⟩⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,⟨(R u121 Z1279 121),Z5111,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u110 110),Z5650,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2852,Z6895,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z725 7),Z4312,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1598 91),Z5207,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5743,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R u57 Z3020 57),Z7156,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,Z7628,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z979 28),Z4722,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1833,Z5386,Z1833,Z1833⟩,⟨(R u82 Z2599 82),Z5871,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R u7 Z338 7),Z3787,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5014,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z5592 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2715 u100 100),Z6820,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u12 Z557 12),Z4124,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 Z1405 28),(R Z5131 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2220,(R Z5671 u100 100),Z2220,Z2220⟩,⟨Z2872,Z6940,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z776 12),Z4448,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u1 Z1666 1),Z5266,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,Z5768,Z2418,Z2418⟩,⟨(R (R Z3233 u61 61) u64 64),Z7232,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7337,(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4512 u100 100),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1743,Z5336,Z1743,Z1743⟩,⟨Z2446,Z5788,Z2446,Z2446⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3620,Z7699,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z4938,Z1032,Z1032⟩,⟨(R u109 Z1908 109),Z5413,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2652,Z6694,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),Z3829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1213,Z5044,Z1213,Z1213⟩,⟨Z2072,Z5614,Z2072,Z2072⟩,⟨(R Z2767 u125 125),Z6862,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u109 Z641 109),Z4192,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5154,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2250,(R Z5701 u100 100),Z2250,Z2250⟩,⟨Z2914,Z7046,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3447,Z7455,(R u65 Z29 65)⟩,⟨(R u82 Z906 82),Z4582,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1787,(R Z5354 u100 100),Z1787,Z1787⟩,⟨(R Z2505 u128 128),Z5840,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z295,Z3690,Z7783,Z295⟩,⟨Z1079,Z4980,Z1079,Z1079⟩,⟨Z1962,(R Z5528 u100 100),Z1962,Z1962⟩,⟨Z2674,Z6752,Z2674,Z2674⟩⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,⟨Z1232,Z5078,Z1232,Z1232⟩,⟨(R u121 Z2123 121),Z5638,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2826,Z6878,Z2826,Z2826⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4290,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1583,Z5184,Z1583,Z1583⟩,⟨Z2280,Z5723,Z2280,Z2280⟩,⟨(R u121 Z2951 121),Z7112,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3524,Z7599,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u91 Z945 91),Z4676,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1821,Z5372,Z1821,Z1821⟩,⟨(R u121 Z2551 121),Z5856,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3758,Z7832,(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z4998 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z5571,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2693,Z6789,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z531 91),Z4080,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5117,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2189,(R Z5656 u100 100),Z2189,Z2189⟩,⟨Z2856,Z6899,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z740 71),Z4394,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u28 Z1612 28),(R Z5235 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5747,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u57 Z3032 57),Z7160,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3582,Z7654,(R u12 Z159 12)⟩,⟨Z989,Z4732,Z989,Z989⟩,⟨Z1837,Z5397,Z1837,Z1837⟩,⟨Z2613,Z6022,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z3799,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5018,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2036,(R Z5596 u100 100),Z2036,Z2036⟩,⟨Z2719,Z6824,Z2719,Z2719⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4140,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1409 28),(R Z5135 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2228,(R Z5676 u100 100),Z2228,Z2228⟩,⟨Z2876,Z6976,Z2876,Z2876⟩⟩,⟨⟨Z788,Z4464,Z788,Z788⟩,⟨(R u65 Z1694 65),Z5276,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u45 45),Z5772,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7266,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z7377,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4532,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z5341,Z1756,Z1756⟩,⟨(R u46 Z2458 46),Z5800,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z267,Z3645,Z7720,Z267⟩,⟨Z1049,Z4942,Z1049,Z1049⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨(R Z2661 u123 123),Z6725,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1220,Z5049,Z1220,Z1220⟩,⟨(R Z2079 u100 100),Z5619,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z2800 126),Z6866,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z653,Z4260,Z653,Z653⟩,⟨(R Z1499 u125 125),Z5159,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,(R Z5705 u100 100),Z2254,Z2254⟩,⟨Z2923,Z7051,Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7476,(R u65 Z33 65)⟩,⟨(R u82 Z911 82),Z4594,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1791,(R Z5359 u100 100),Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z5844,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3708,Z7801,(R u7 Z305 7)⟩,⟨(R u82 Z1103 82),Z4985,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1972 u110 110),Z5533,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2678,Z6759,Z2678,Z2678⟩⟩,⟨⟨Z485,Z3882,Z485,Z485⟩,⟨(R u57 Z1242 57),Z5083,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5642,Z2136,Z2136⟩,⟨Z2832,Z6885,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z710 7),Z4298,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1588,Z5192,Z1588,Z1588⟩,⟨(R (R Z2292 u76 76) u100 100),Z5735,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z2962 121),Z7126,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3534,Z7612,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z958 91),Z4688,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1825,Z5377,Z1825,Z1825⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z5860,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3775,Z7845,(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5003,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z5579,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2699,Z6807,Z2699,Z2699⟩⟩,⟨⟨(R u12 Z548 12),Z4096,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1379 91),Z5122,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R Z5661 u100 100),Z2207,Z2207⟩,⟨Z2860,Z6911,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z748 71),(R Z4422 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5241,Z1640,Z1640⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5752,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z7182,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3591,Z7663,(R Z188 u76 76)⟩,⟨(R u82 Z999 82),Z4910,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1843,Z5401,Z1843,Z1843⟩,⟨Z2632,Z6126,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z3805,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,Z5023,Z1191,Z1191⟩,⟨Z2044,Z5601,Z2044,Z2044⟩,⟨(R (R Z2743 u54 54) u61 61),Z6833,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4154,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5139,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2238 u123 123),(R Z5689 u100 100),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z2885,Z7015,Z2885,Z2885⟩⟩,⟨⟨Z800,(R Z4478 u100 100),Z800,Z800⟩,⟨(R u65 Z1701 65),Z5301,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2431 109),Z5776,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7275,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,Z7385,(R u65 Z21 65)⟩,⟨(R u82 Z894 82),Z4548,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1760 u100 100),Z5346,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2479 u64 64),Z5805,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z286,Z3654,Z7728,Z286⟩,⟨Z1058,Z4947,Z1058,Z1058⟩,⟨Z1931,Z5514,Z1931,Z1931⟩,⟨Z2666,Z6740,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),Z3858,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5055,Z1224,Z1224⟩,⟨Z2083,Z5623,Z2083,Z2083⟩,⟨(R u126 Z2809 126),Z6870,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4268 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1568,Z5175,Z1568,Z1568⟩,⟨(R u12 Z2258 12),Z5711,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z2929 u128 128),Z7067,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z7483,(R u1 Z37 1)⟩,⟨(R u82 Z915 82),Z4614,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1808,Z5363,Z1808,Z1808⟩,⟨(R u121 Z2535 121),Z5848,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3718,Z7817,(R u7 Z317 7)⟩,⟨(R u82 Z1114 82),Z4989,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨Z2682,Z6767,Z2682,Z2682⟩⟩,⟨⟨(R Z489 u76 76),Z3886,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1271 121),Z5087,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z5646,Z2166,Z2166⟩,⟨Z2848,Z6890,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z719 7),Z4304,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1592 91),Z5198,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u109 Z2334 109),Z5739,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7147,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3548,Z7620,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z4704,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1829,Z5381,Z1829,Z1829⟩,⟨Z2589,Z5864,Z2589,Z2589⟩⟩,⟨⟨Z334,Z3782,Z7852,Z334⟩,⟨(R u71 Z1158 71),Z5008,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5587 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2707,Z6813,Z2707,Z2707⟩⟩,⟨⟨(R u12 Z553 12),Z4112,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5126,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2214,(R Z5667 u100 100),Z2214,Z2214⟩,⟨Z2865,Z6926,Z2865,Z2865⟩⟩,⟨⟨(R u12 Z770 12),Z4442,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5251 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2407,Z5757,Z2407,Z2407⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7198,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3608,Z7673,(R (R Z192 u76 76) u100 100)⟩,⟨Z1006,Z4915,Z1006,Z1006⟩,⟨Z1894,Z5405,Z1894,Z1894⟩,⟨Z2638,Z6154,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z366 71),Z3821,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1200,Z5036,Z1200,Z1200⟩,⟨Z2053,Z5605,Z2053,Z2053⟩,⟨Z2749,Z6850,Z2749,Z2749⟩⟩,⟨⟨(R Z621 u45 45),Z4172,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1461,Z5144,Z1461,Z1461⟩,⟨Z2242,(R Z5693 u100 100),Z2242,Z2242⟩,⟨(R (R Z2900 u54 54) u64 64),Z7021,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4492 u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨Z2435,Z5780,Z2435,Z2435⟩,⟨Z3326,Z7284,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z7301,(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z4506 u100 100),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1728,Z5333,Z1728,Z1728⟩,⟨(R u109 Z2441 109),Z5785,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3615,Z7681,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1021 u92 92),Z4926,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u109 Z1902 109),Z5410,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2646,Z6478,Z2646,Z2646⟩⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,⟨Z1209,Z5041,Z1209,Z1209⟩,⟨Z2064,Z5611,Z2064,Z2064⟩,⟨Z2761,Z6859,Z2761,Z2761⟩⟩,⟨⟨Z631,Z4184,Z631,Z631⟩,⟨Z1485,Z5150,Z1485,Z1485⟩,⟨Z2247,(R Z5698 u100 100),Z2247,Z2247⟩,⟨Z2908,Z7030,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,Z7428,(R u65 Z26 65)⟩,⟨(R u82 Z903 82),Z4566,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1765,Z5351,Z1765,Z1765⟩,⟨(R (R Z2501 u110 110) u128 128),Z5815,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z292,Z3666,Z7776,Z292⟩,⟨Z1074,(R Z4967 u100 100),Z1074,Z1074⟩,⟨Z1953,(R Z5525 u100 100),Z1953,Z1953⟩,⟨Z2671,Z6745,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z453 12),Z3863,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1229,Z5075,Z1229,Z1229⟩,⟨(R u121 Z2117 121),Z5635,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2818 126),Z6875,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4280,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u91 Z1580 91),Z5180,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2269,Z5716,Z2269,Z2269⟩,⟨(R u57 Z2946 57),Z7101,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3519,Z7577,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z941 u27 27),Z4666,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,Z5369,Z1817,Z1817⟩,⟨(R u121 Z2547 121),Z5853,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3754,Z7826,(R u71 Z322 71)⟩,⟨Z1129,(R Z4995 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z5558,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2689,Z6786,Z2689,Z2689⟩⟩,⟨⟨(R u12 Z497 12),Z4060,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u121 Z1280 121),Z5113,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z5651,Z2186,Z2186⟩,⟨Z2853,Z6896,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z733 71),(R Z4374 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1603,(R Z5223 u100 100),Z1603,Z1603⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5744,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u57 Z3021 57),Z7157,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7632,Z141⟩,⟨Z980,Z4724,Z980,Z980⟩,⟨Z1834,Z5387,Z1834,Z1834⟩,⟨(R u82 Z2602 82),Z5872,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u7 Z339 7),Z3789,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5015,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,(R Z5593 u100 100),Z2024,Z2024⟩,⟨(R Z2716 u100 100),Z6821,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4126,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5132 u100 100),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2222,(R Z5673 u100 100),Z2222,Z2222⟩,⟨Z2873,Z6942,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z777 12),Z4457,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1672 1),Z5268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u45 45),Z5769,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7242,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z7347,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4516,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,Z5338,Z1744,Z1744⟩,⟨Z2452,Z5796,Z2452,Z2452⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3635,Z7712,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1041,Z4939,Z1041,Z1041⟩,⟨(R u109 Z1911 109),Z5414,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2655,Z6713,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1215,Z5045,Z1215,Z1215⟩,⟨Z2076,Z5615,Z2076,Z2076⟩,⟨(R Z2769 u125 125),Z6863,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),Z4214,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5155,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2251 12),(R Z5702 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2916,Z7047,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3449,Z7468,(R u65 Z30 65)⟩,⟨(R u82 Z907 82),Z4584,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1788,(R Z5356 u100 100),Z1788,Z1788⟩,⟨(R (R Z2506 u110 110) u128 128),Z5841,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z296,Z3691,Z7784,Z296⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z4981,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1966,(R Z5529 u100 100),Z1966,Z1966⟩,⟨Z2675,Z6756,Z2675,Z2675⟩⟩,⟨⟨Z476,Z3875,Z476,Z476⟩,⟨Z1233,Z5079,Z1233,Z1233⟩,⟨(R u121 Z2125 121),Z5639,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2827,Z6879,Z2827,Z2827⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4292,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u91 Z1584 91),Z5185,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2289 u100 100),Z5732,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z2952 121),Z7116,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,Z7605,(R u65 Z68 65)⟩,⟨(R u91 Z948 91),Z4680,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1822,Z5373,Z1822,Z1822⟩,⟨Z2556,Z5857,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z327 71),Z3761,Z7833,(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z4999 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5572,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2694,Z6790,Z2694,Z2694⟩⟩,⟨⟨(R u91 Z535 91),Z4082,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u82 Z1322 82),Z5118,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2198,(R Z5657 u100 100),Z2198,Z2198⟩,⟨Z2857,Z6900,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z742 71),Z4412,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5237,Z1614,Z1614⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5748,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3071,Z7164,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3583,Z7660,(R u12 Z161 12)⟩,⟨(R u28 Z990 28),Z4905,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1838,Z5398,Z1838,Z1838⟩,⟨Z2619,Z6030,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z343 7),Z3800,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5019,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2038,(R Z5597 u100 100),Z2038,Z2038⟩,⟨Z2735,Z6826,Z2735,Z2735⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4142 u100 100),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5136 u100 100),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2230,(R Z5678 u100 100),Z2230,Z2230⟩,⟨Z2877,Z6986,Z2877,Z2877⟩⟩,⟨⟨Z794,(R Z4472 u100 100),Z794,Z794⟩,⟨(R u65 Z1695 65),Z5278,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2428 109),Z5773,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7267,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7378,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4540,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z5342,Z1757,Z1757⟩,⟨Z2459,Z5801,Z2459,Z2459⟩⟩,⟨⟨Z268,Z3647,Z7721,Z268⟩,⟨Z1051,Z4943,Z1051,Z1051⟩,⟨Z1925,(R Z5509 u100 100),Z1925,Z1925⟩,⟨(R Z2663 u123 123),Z6726,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1221,Z5050,Z1221,Z1221⟩,⟨Z2080,Z5620,Z2080,Z2080⟩,⟨(R u126 Z2803 126),Z6867,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z654,Z4262,Z654,Z654⟩,⟨Z1553,Z5163,Z1553,Z1553⟩,⟨(R u12 Z2255 12),(R Z5706 u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2925 u128 128),Z7056,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7478,(R u65 Z34 65)⟩,⟨(R u82 Z912 82),Z4595,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1802,(R Z5360 u100 100),Z1802,Z1802⟩,⟨(R u57 Z2515 57),Z5845,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3712,Z7808,(R u7 Z306 7)⟩,⟨Z1106,Z4986,Z1106,Z1106⟩,⟨(R Z1974 u110 110),Z5535,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2679,Z6760,Z2679,Z2679⟩⟩,⟨⟨Z486,Z3883,Z486,Z486⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5084,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u46 Z2154 46),Z5643,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2836,Z6886,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z713 7),Z4299,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1589,Z5195,Z1589,Z1589⟩,⟨(R (R Z2293 u76 76) u100 100),Z5736,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u121 Z2963 121),Z7139,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3545,Z7613,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),Z4692,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1826,Z5378,Z1826,Z1826⟩,⟨(R (R Z2584 u18 18) u58 58),Z5861,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z3776,Z7848,(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z5005,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z5580,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2701,Z6810,Z2701,Z2701⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4098,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u91 Z1381 91),Z5123,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2210,(R Z5663 u100 100),Z2210,Z2210⟩,⟨Z2862,Z6912,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z749 71),(R Z4424 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5245,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5754,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7194,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3593,Z7667,(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1000 82),Z4911,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1844,Z5402,Z1844,Z1844⟩,⟨Z2634,Z6142,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z363 71),Z3806,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,Z5024,Z1193,Z1193⟩,⟨Z2047,Z5602,Z2047,Z2047⟩,⟨(R (R Z2744 u54 54) u61 61),Z6837,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z599,Z4162,Z599,Z599⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5141,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2239 u123 123),(R Z5690 u100 100),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z2888,Z7016,Z2888,Z2888⟩⟩,⟨⟨Z804,(R Z4480 u100 100),Z804,Z804⟩,⟨(R u65 Z1703 65),Z5302,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z5777,Z2432,Z2432⟩,⟨Z3318,Z7278,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,Z7387,(R u65 Z22 65)⟩,⟨(R u82 Z895 82),Z4550,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z1761 u100 100),Z5347,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2485,Z5806,Z2485,Z2485⟩⟩,⟨⟨Z287,Z3658,Z7729,Z287⟩,⟨Z1067,Z4948,Z1067,Z1067⟩,⟨(R u46 Z1933 46),Z5515,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2667,Z6741,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z431 65),Z3859,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1225,Z5056,Z1225,Z1225⟩,⟨(R u57 Z2086 57),Z5624,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2812 126),Z6871,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z679,Z4272,Z679,Z679⟩,⟨(R Z1574 u27 27),Z5176,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2259,Z5712,Z2259,Z2259⟩,⟨(R Z2930 u128 128),Z7070,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7484,(R u1 Z39 1)⟩,⟨(R u82 Z916 82),Z4618,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1813 u100 100),Z5364,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2538 121),Z5849,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3719,Z7822,(R u71 Z318 71)⟩,⟨(R u82 Z1115 82),Z4990,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1981 7),Z5542,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2683,Z6773,Z2683,Z2683⟩⟩,⟨⟨(R Z490 u76 76),(R Z3927 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5102,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2171,Z5647,Z2171,Z2171⟩,⟨Z2849,Z6892,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z720 7),Z4306,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1594,Z5202,Z1594,Z1594⟩,⟨(R u109 Z2336 109),Z5740,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7150,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,Z7621,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4712,Z976,Z976⟩,⟨Z1830,Z5383,Z1830,Z1830⟩,⟨(R u82 Z2590 82),Z5866,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u7 Z335 7),Z3783,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5009,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z5588 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2710,Z6816,Z2710,Z2710⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4114,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z5127 u100 100),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2216,(R Z5668 u100 100),Z2216,Z2216⟩,⟨Z2866,Z6928,Z2866,Z2866⟩⟩,⟨⟨(R u12 Z771 12),Z4443,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5252 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2408,Z5758,Z2408,Z2408⟩,⟨Z3211,Z7199,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3609,Z7674,(R (R Z193 u76 76) u100 100)⟩,⟨(R u82 Z1008 82),Z4919,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1895 u45 45),Z5406,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2640,Z6162,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z367 71),Z3822,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1203,Z5037,Z1203,Z1203⟩,⟨Z2054,Z5606,Z2054,Z2054⟩,⟨Z2751,Z6851,Z2751,Z2751⟩⟩,⟨⟨(R Z623 u45 45),Z4176,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5145,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2243,(R Z5694 u100 100),Z2243,Z2243⟩,⟨(R (R Z2902 u54 54) u64 64),Z7022,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4494 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1715,Z5312,Z1715,Z1715⟩,⟨Z2437,Z5781,Z2437,Z2437⟩,⟨Z3328,Z7287,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7303,(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4508 u100 100),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1729,Z5334,Z1729,Z1729⟩,⟨(R u109 Z2443 109),Z5786,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3617,Z7683,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨Z1903,Z5411,Z1903,Z1903⟩,⟨Z2649,Z6510,Z2649,Z2649⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨Z1210,Z5042,Z1210,Z1210⟩,⟨Z2070,Z5612,Z2070,Z2070⟩,⟨Z2764,Z6860,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z632 109),Z4186,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1487,Z5151,Z1487,Z1487⟩,⟨Z2248,(R Z5699 u100 100),Z2248,Z2248⟩,⟨Z2910,Z7036,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,Z7437,(R u65 Z27 65)⟩,⟨(R u82 Z904 82),Z4568,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1771,(R Z5352 u100 100),Z1771,Z1771⟩,⟨(R (R Z2503 u110 110) u128 128),Z5816,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z293,Z3670,Z7777,Z293⟩,⟨Z1075,Z4977,Z1075,Z1075⟩,⟨Z1954,(R Z5526 u100 100),Z1954,Z1954⟩,⟨Z2672,Z6746,Z2672,Z2672⟩⟩,⟨⟨(R u12 Z456 12),Z3864,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1230,(R Z5076 u100 100),Z1230,Z1230⟩,⟨(R u121 Z2119 121),Z5636,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2821,Z6876,Z2821,Z2821⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4286,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1581,Z5181,Z1581,Z1581⟩,⟨Z2271,Z5718,Z2271,Z2271⟩,⟨(R u57 Z2947 57),Z7103,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,Z7582,(R u65 Z65 65)⟩,⟨(R Z942 u27 27),Z4668,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1819,Z5370,Z1819,Z1819⟩,⟨(R u121 Z2548 121),Z5854,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3756,Z7828,(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z4996 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5567,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2691,Z6787,Z2691,Z2691⟩⟩,⟨⟨(R u12 Z500 12),(R Z4074 u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1288,(R Z5115 u100 100),Z1288,Z1288⟩,⟨(R Z2187 u110 110),Z5652,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2854,Z6897,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z736 71),(R Z4376 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,Z5229,Z1606,Z1606⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z5745,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R u57 Z3029 57),Z7158,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3568,Z7636,(R u12 Z156 12)⟩,⟨(R u28 Z987 28),Z4726,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1835,Z5388,Z1835,Z1835⟩,⟨(R u82 Z2605 82),Z5958,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u7 Z340 7),Z3791,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5016,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R Z5594 u100 100),Z2030,Z2030⟩,⟨(R Z2717 u100 100),Z6822,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4128,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1407 28),(R Z5133 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2224,(R Z5674 u100 100),Z2224,Z2224⟩,⟨Z2874,Z6965,Z2874,Z2874⟩⟩,⟨⟨Z782,Z4458,Z782,Z782⟩,⟨(R u65 Z1689 65),Z5273,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u45 45),Z5770,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7259,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,Z7364,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4525,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z5339,Z1746,Z1746⟩,⟨Z2454,Z5797,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3642,Z7717,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z4940 u100 100),Z1046,Z1046⟩,⟨(R u109 Z1914 109),Z5415,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2658,Z6719,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),Z3831,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,Z5046,Z1217,Z1217⟩,⟨(R Z2077 u100 100),Z5616,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2770 u125 125),Z6864,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z646,Z4244,Z646,Z646⟩,⟨(R (R Z1497 u94 94) u125 125),Z5156,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2252 12),(R Z5703 u100 100),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2917,Z7048,Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7474,(R u65 Z31 65)⟩,⟨(R u82 Z908 82),Z4586,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1789,(R Z5357 u100 100),Z1789,Z1789⟩,⟨Z2507,Z5842,Z2507,Z2507⟩⟩,⟨⟨Z298,Z3694,Z7798,Z298⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z4982,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1969,(R Z5530 u100 100),Z1969,Z1969⟩,⟨Z2676,Z6757,Z2676,Z2676⟩⟩,⟨⟨Z483,Z3880,Z483,Z483⟩,⟨Z1234,Z5081,Z1234,Z1234⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5640,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2828,Z6883,Z2828,Z2828⟩⟩,⟨⟨Z705,Z4294,Z705,Z705⟩,⟨(R u91 Z1585 91),Z5188,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5733,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z2953 121),Z7122,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3528,Z7606,(R u82 (R u65 Z69 65) 82)⟩,⟨Z950,Z4684,Z950,Z950⟩,⟨Z1823,Z5375,Z1823,Z1823⟩,⟨Z2560,Z5858,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z3762,Z7838,(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5000 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5575,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2696,Z6791,Z2696,Z2696⟩⟩,⟨⟨(R u91 Z538 91),Z4084,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5120,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2202,(R Z5659 u100 100),Z2202,Z2202⟩,⟨Z2858,Z6909,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z745 71),Z4414,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1623 28),Z5238,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5750,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7168,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3585,Z7661,Z164⟩,⟨(R Z993 u18 18),Z4908,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z1839,Z5399,Z1839,Z1839⟩,⟨Z2620,Z6118,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z344 7),Z3801,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5020,Z1182,Z1182⟩,⟨Z2041,Z5598,Z2041,Z2041⟩,⟨(R (R Z2740 u54 54) u61 61),Z6827,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4144 u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5137 u100 100),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2233,(R Z5687 u100 100),Z2233,Z2233⟩,⟨Z2878,Z7003,Z2878,Z2878⟩⟩,⟨⟨Z798,(R Z4474 u100 100),Z798,Z798⟩,⟨(R u65 Z1698 65),Z5283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2429 109),Z5774,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7273,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,Z7383,(R u65 Z19 65)⟩,⟨(R u82 Z891 82),Z4544,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1758,Z5343,Z1758,Z1758⟩,⟨Z2463,Z5802,Z2463,Z2463⟩⟩,⟨⟨Z269,Z3649,Z7723,Z269⟩,⟨Z1053,Z4945,Z1053,Z1053⟩,⟨Z1928,Z5511,Z1928,Z1928⟩,⟨(R Z2664 u123 123),Z6731,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z3839,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z5052,Z1222,Z1222⟩,⟨(R Z2081 u100 100),Z5621,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z2806 126),Z6868,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z657,Z4264,Z657,Z657⟩,⟨Z1557,Z5172,Z1557,Z1557⟩,⟨Z2256,(R Z5707 u100 100),Z2256,Z2256⟩,⟨(R Z2926 u128 128),Z7062,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7480,Z35⟩,⟨(R u82 Z913 82),Z4600,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1803,(R Z5361 u100 100),Z1803,Z1803⟩,⟨(R u57 Z2516 57),Z5846,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3713,Z7810,(R u7 Z315 7)⟩,⟨(R u82 Z1108 82),Z4987,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1975 u110 110),Z5536,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2680,Z6761,Z2680,Z2680⟩⟩,⟨⟨(R Z487 u76 76),Z3884,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1268 121),Z5085,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2160 u58 58),Z5644,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2839,Z6888,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z714 7),Z4300,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1590 91),(R Z5196 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5737,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7145,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3546,Z7618,(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4696,Z966,Z966⟩,⟨Z1827,Z5379,Z1827,Z1827⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5862,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z3778,Z7849,(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5006,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z5584,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2703,Z6811,Z2703,Z2703⟩⟩,⟨⟨(R u12 Z551 12),Z4106,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1384 91),Z5124,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2212,(R Z5665 u100 100),Z2212,Z2212⟩,⟨Z2863,Z6920,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z751 71),Z4430,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5246,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u46 (R Z2370 u45 45) 46),Z5755,(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7196,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3594,Z7668,(R Z190 u100 100)⟩,⟨Z1002,Z4912,Z1002,Z1002⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨Z2635,Z6146,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z364 71),Z3809,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,Z5026,Z1195,Z1195⟩,⟨Z2049,Z5603,Z2049,Z2049⟩,⟨Z2746,Z6848,Z2746,Z2746⟩⟩,⟨⟨Z602,Z4164,Z602,Z602⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5142,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R Z2240 u123 123),(R Z5691 u100 100),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z2897,Z7018,Z2897,Z2897⟩⟩,⟨⟨(R Z805 u76 76),(R Z4486 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1704 65),Z5303,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2433,Z5778,Z2433,Z2433⟩,⟨Z3319,Z7279,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,Z7391,(R u65 Z23 65)⟩,⟨(R u82 Z899 82),Z4554,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1762 u100 100),Z5348,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2487,Z5809,Z2487,Z2487⟩⟩,⟨⟨Z288,Z3661,Z7732,Z288⟩,⟨Z1070,Z4949,Z1070,Z1070⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨Z2668,Z6742,Z2668,Z2668⟩⟩,⟨⟨Z436,Z3860,Z436,Z436⟩,⟨Z1226,Z5063,Z1226,Z1226⟩,⟨(R u57 Z2097 57),Z5632,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z2813 126),Z6872,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z680,Z4274,Z680,Z680⟩,⟨Z1577,Z5177,Z1577,Z1577⟩,⟨(R u12 Z2260 12),Z5713,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u57 Z2939 57),Z7076,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7488,(R u1 Z42 1)⟩,⟨Z917,Z4650,Z917,Z917⟩,⟨(R Z1814 u100 100),Z5366,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2541 121),Z5850,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3721,Z7823,(R u71 Z319 71)⟩,⟨Z1118,(R Z4991 u100 100),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2684,Z6774,Z2684,Z2684⟩⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5105,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2177,Z5648,Z2177,Z2177⟩,⟨Z2850,Z6893,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z722 7),Z4308,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1595,Z5204,Z1595,Z1595⟩,⟨(R u109 Z2339 109),Z5741,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7153,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3551,Z7622,(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4714,Z977,Z977⟩,⟨Z1831,Z5384,Z1831,Z1831⟩,⟨(R u82 Z2593 82),Z5868,(R u82 Z2593 82),(R u82 Z2593 82)⟩⟩,⟨⟨(R u7 Z336 7),Z3784,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5010,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z5589 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2713 u100 100),Z6817,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u12 Z555 12),Z4116,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z5128 u100 100),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2217,(R Z5669 u100 100),Z2217,Z2217⟩,⟨Z2868,Z6934,Z2868,Z2868⟩⟩,⟨⟨Z773,Z4444,Z773,Z773⟩,⟨Z1659,(R Z5256 u100 100),Z1659,Z1659⟩,⟨Z2409,Z5759,Z2409,Z2409⟩,⟨Z3231,Z7200,Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z194,Z3610,Z7675,Z194⟩,⟨(R u82 Z1009 82),Z4921,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1897 u45 45),Z5407,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2642,Z6270,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,Z5038,Z1205,Z1205⟩,⟨Z2055,Z5607,Z2055,Z2055⟩,⟨Z2755,Z6856,Z2755,Z2755⟩⟩,⟨⟨(R Z625 u45 45),Z4177,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5146,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2244,(R Z5695 u100 100),Z2244,Z2244⟩,⟨(R (R Z2904 u54 54) u64 64),Z7023,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4496 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1723,Z5327,Z1723,Z1723⟩,⟨(R u109 Z2438 109),Z5782,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3335,Z7288,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7326,(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4510 u100 100),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1735,Z5335,Z1735,Z1735⟩,⟨Z2444,Z5787,Z2444,Z2444⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3619,Z7687,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,Z4935,Z1027,Z1027⟩,⟨(R u109 Z1905 109),Z5412,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,Z6614,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z3828,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,Z5043,Z1212,Z1212⟩,⟨Z2071,Z5613,Z2071,Z2071⟩,⟨(R Z2766 u125 125),Z6861,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u109 Z635 109),Z4188,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1490,Z5152,Z1490,Z1490⟩,⟨(R u12 Z2249 12),(R Z5700 u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2911,Z7038,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,Z7438,(R u65 Z28 65)⟩,⟨(R u82 Z905 82),Z4574,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1773,(R Z5353 u100 100),Z1773,Z1773⟩,⟨(R (R Z2504 u110 110) u128 128),Z5838,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z294,Z3689,Z7782,Z294⟩,⟨Z1076,(R Z4979 u100 100),Z1076,Z1076⟩,⟨Z1956,(R Z5527 u100 100),Z1956,Z1956⟩,⟨Z2673,Z6749,Z2673,Z2673⟩⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,⟨Z1231,Z5077,Z1231,Z1231⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5637,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2825,Z6877,Z2825,Z2825⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4287,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1582,Z5182,Z1582,Z1582⟩,⟨Z2274,Z5722,Z2274,Z2274⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7105,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,Z7586,(R u65 Z66 65)⟩,⟨(R Z943 u27 27),Z4670,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1820,Z5371,Z1820,Z1820⟩,⟨(R u121 Z2550 121),Z5855,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3757,Z7829,(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z4997 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5570,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2692,Z6788,Z2692,Z2692⟩⟩,⟨⟨(R Z519 u27 27),(R Z4076 u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1291 28),Z5116,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2188 u110 110),(R Z5653 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2855,Z6898,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z739 71),Z4386,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u28 Z1611 28),Z5233,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5746,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u57 Z3030 57),Z7159,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3581,Z7637,(R u12 Z158 12)⟩,⟨(R u28 Z988 28),Z4730,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1836,Z5389,Z1836,Z1836⟩,⟨Z2607,Z6006,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z341 7),Z3795,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5017,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2031,(R Z5595 u100 100),Z2031,Z2031⟩,⟨(R Z2718 u100 100),Z6823,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u12 Z561 12),Z4138,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5134 u100 100),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2226,(R Z5675 u100 100),Z2226,Z2226⟩,⟨Z2875,Z6974,Z2875,Z2875⟩⟩,⟨⟨Z787,Z4462,Z787,Z787⟩,⟨(R u65 Z1692 65),Z5275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,Z5771,Z2426,Z2426⟩,⟨Z3257,Z7265,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z7372,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4527,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5340 u100 100),Z1755,Z1755⟩,⟨(R u46 Z2456 46),Z5799,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z247,Z3644,Z7719,Z247⟩,⟨Z1047,Z4941,Z1047,Z1047⟩,⟨Z1920,Z5416,Z1920,Z1920⟩,⟨(R Z2660 u123 123),Z6723,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z421 65),Z3832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1219,Z5047,Z1219,Z1219⟩,⟨(R Z2078 u100 100),Z5618,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2771 u125 125),Z6865,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z652,Z4248,Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),Z5158,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2253,(R Z5704 u100 100),Z2253,Z2253⟩,⟨Z2920,Z7049,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,Z7475,(R u65 Z32 65)⟩,⟨(R u82 Z910 82),Z4593,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1790,(R Z5358 u100 100),Z1790,Z1790⟩,⟨(R u57 Z2509 57),Z5843,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3696,Z7799,(R u7 Z304 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z4984,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R Z1971 u110 110),(R Z5531 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2677,Z6758,Z2677,Z2677⟩⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,⟨Z1235,Z5082,Z1235,Z1235⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5641,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2830,Z6884,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z707 7),Z4297,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1586 91),Z5190,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2291 u76 76),Z5734,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 Z2961 121),Z7124,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3530,Z7607,(R u65 Z70 65)⟩,⟨(R u91 Z952 91),Z4686,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1824,Z5376,Z1824,Z1824⟩,⟨(R (R Z2581 u54 54) u58 58),Z5859,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3763,Z7844,(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5002,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z5576,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2697,Z6806,Z2697,Z2697⟩⟩,⟨⟨(R Z541 u76 76),Z4094,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1378 91),Z5121,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2204,(R Z5660 u100 100),Z2204,Z2204⟩,⟨Z2859,Z6910,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z746 71),Z4416,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5240,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5751,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R Z3118 u123 123) u128 128),Z7169,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z179,Z3589,Z7662,Z179⟩,⟨(R u82 Z997 82),(R Z4909 u100 100),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1842,Z5400,Z1842,Z1842⟩,⟨Z2623,Z6122,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),Z3803,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1186,Z5022,Z1186,Z1186⟩,⟨Z2042,Z5599,Z2042,Z2042⟩,⟨(R (R Z2741 u54 54) u61 61),Z6828,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4152,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1412 28),Z5138,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2236 u123 123),(R Z5688 u100 100),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z2884,Z7010,Z2884,Z2884⟩⟩,⟨⟨Z799,(R Z4476 u100 100),Z799,Z799⟩,⟨(R u65 Z1700 65),Z5296,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u109 Z2430 109),Z5775,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7274,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,Z7384,(R u65 Z20 65)⟩,⟨(R u82 Z892 82),Z4546,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R Z1759 u100 100),Z5345,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2472,Z5804,Z2472,Z2472⟩⟩,⟨⟨Z270,Z3651,Z7726,Z270⟩,⟨Z1054,Z4946,Z1054,Z1054⟩,⟨(R u46 Z1929 46),Z5512,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2665 u123 123),Z6733,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,Z5054,Z1223,Z1223⟩,⟨(R Z2082 u100 100),Z5622,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z2807 126),Z6869,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z663,(R Z4266 u100 100),Z663,Z663⟩,⟨Z1563,Z5174,Z1563,Z1563⟩,⟨(R u12 Z2257 12),Z5710,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2928 u128 128),Z7064,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z7482,(R u1 Z36 1)⟩,⟨(R u82 Z914 82),Z4610,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1805,(R Z5362 u100 100),Z1805,Z1805⟩,⟨(R u57 Z2518 57),Z5847,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3716,Z7813,(R u7 Z316 7)⟩,⟨(R u82 Z1109 82),Z4988,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1976 u110 110),Z5540,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2681,Z6762,Z2681,Z2681⟩⟩,⟨⟨(R Z488 u76 76),Z3885,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1270 121),Z5086,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z5645,Z2164,Z2164⟩,⟨Z2847,Z6889,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z716 7),Z4302,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1591 91),Z5197,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u109 Z2332 109),Z5738,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7146,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3547,Z7619,(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z4702,Z970,Z970⟩,⟨Z1828,Z5380,Z1828,Z1828⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z5863,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z3780,Z7851,(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5007,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z5586,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2705,Z6812,Z2705,Z2705⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4108,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5125,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2213,(R Z5666 u100 100),Z2213,Z2213⟩,⟨Z2864,Z6925,Z2864,Z2864⟩⟩,⟨⟨Z758,Z4441,Z758,Z758⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5248 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2401,Z5756,Z2401,Z2401⟩,⟨(R u126 Z3204 126),Z7197,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3596,Z7672,(R (R Z191 u76 76) u100 100)⟩,⟨Z1003,Z4914,Z1003,Z1003⟩,⟨(R Z1893 u45 45),Z5404,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2637,Z6150,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z365 71),Z3818,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,Z5027,Z1197,Z1197⟩,⟨Z2052,Z5604,Z2052,Z2052⟩,⟨Z2748,Z6849,Z2748,Z2748⟩⟩,⟨⟨Z620,Z4168,Z620,Z620⟩,⟨Z1447,Z5143,Z1447,Z1447⟩,⟨(R Z2241 u123 123),(R Z5692 u100 100),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7019,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4488 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1706,Z5305,Z1706,Z1706⟩,⟨Z2434,Z5779,Z2434,Z2434⟩,⟨Z3322,Z7280,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,Z7412,(R u65 Z24 65)⟩,⟨(R u82 Z901 82),Z4562,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1763,Z5349,Z1763,Z1763⟩,⟨Z2489,Z5810,Z2489,Z2489⟩⟩,⟨⟨Z289,Z3663,Z7769,Z289⟩,⟨Z1072,Z4950,Z1072,Z1072⟩,⟨(R u46 Z1942 46),(R Z5521 u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2669,Z6743,Z2669,Z2669⟩⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,⟨Z1227,Z5066,Z1227,Z1227⟩,⟨(R u121 Z2112 121),Z5633,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2815 126),Z6873,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z683,Z4276,Z683,Z683⟩,⟨(R Z1578 u27 27),Z5178,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u12 Z2261 12),Z5714,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u57 Z2941 57),Z7078,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,Z7572,(R u65 Z62 65)⟩,⟨(R Z938 u27 27),Z4654,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1815 u100 100),Z5367,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2542 121),Z5851,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3722,Z7824,(R u71 Z320 71)⟩,⟨(R u82 Z1121 82),(R Z4992 u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1986 7),Z5552,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2685,Z6782,Z2685,Z2685⟩⟩,⟨⟨(R Z492 u76 76),Z4052,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5108,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2183 u110 110),Z5649,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2851,Z6894,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z723 7),Z4310,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1597 91),Z5206,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z5742,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R u57 Z3019 57),Z7154,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,Z7626,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),Z4716,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1832,Z5385,Z1832,Z1832⟩,⟨Z2598,Z5869,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z337 7),Z3786,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5011,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z5591 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2714,Z6818,Z2714,Z2714⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4120,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5129 u100 100),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2219,(R Z5670 u100 100),Z2219,Z2219⟩,⟨Z2869,Z6939,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z775 12),Z4446,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u1 Z1663 1),Z5262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2411,Z5760,Z2411,Z2411⟩,⟨(R (R Z3232 u61 61) u64 64),Z7221,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3611,Z7676,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1012 82),Z4924,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u109 Z1899 109),Z5408,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2643,Z6426,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z369 71),Z3824,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1207,Z5039,Z1207,Z1207⟩,⟨Z2058,Z5608,Z2058,Z2058⟩,⟨Z2757,Z6857,Z2757,Z2757⟩⟩,⟨⟨Z628,Z4179,Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),Z5147,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2245,(R Z5696 u100 100),Z2245,Z2245⟩,⟨Z2905,Z7024,Z2905,Z2905⟩⟩,⟨⟨Z811,(R Z4500 u100 100),Z811,Z811⟩,⟨Z1724,(R Z5328 u100 100),Z1724,Z1724⟩,⟨(R u109 Z2439 109),Z5783,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3351,Z7292,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41948 ok41948)
