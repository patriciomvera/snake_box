import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s15923 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1053962167626055770) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12819243169) (lf 958517) (lf 810740296735686696)) (node (lf 117110136316053) (lf 16040714439) (lf 3424597) (lf 918828888426643500)) (node (lf 1351717) (lf 122060489244826) (lf 702645111196188696) (lf 112162400469064)) (node (lf 4228243495) (lf 7047258153) (lf 7527028272577902870556) (lf 1053962166686400584))) (node (node (node (lf 9740061028098951421958) (lf 8560027917512914272268) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 56630687899719) (lf 210014640521278) (lf 1035920280117641256)) (node (lf 88520954929301) (lf 14430150867) (lf 3408231) (lf 1053936877919010860)) (node (lf 10847144907794660253702) (lf 6510338135) (lf 810731500642664472) (lf 1053958873251922004)) (node (lf 11879653521) (lf 130857656139978) (lf 7527082315773431414812) (lf 963882476886474828))) (node (node (node (lf 112711552966797) (lf 8191291210914331230250) (lf 112711552966797) (lf 112711552966797)) (lf 99740291233317385788735498) (lf 3277089) (lf 1035920280117837864)) (node (lf 119859250970779) (lf 1108007568553951382) (lf 3187075) (lf 954862082686779444)) (node (lf 128104447402149) (lf 7181475939) (lf 100065759658008) (lf 128655075246186)) (node (lf 855784546461073558) (lf 7449960551) (lf 1026906483658915868) (lf 963886876543598676))) (node (node (lf 5436219409) (lf 112713566560397) (lf 3178809) (lf 1026920782142144556)) (node (lf 10805829783) (lf 5704851481) (lf 1053925882802143239) (lf 954862085102796852)) (node (lf 33538393350187) (lf 125909249589412) (lf 963853889584152600) (lf 1035940071326974024)) (node (lf 104466155454618) (lf 974947) (lf 8634058096983858167836) (lf 1026938369496318038)))) (node (node (node (node (lf 1613961) (lf 1053968763756265568) (lf 1613961) (lf 1613961)) (lf 5033730115) (lf 974951) (lf 8412526037910170271784)) (node (lf 14295670933) (lf 6510223439) (lf 3391835) (lf 7896161321232462676012)) (node (lf 55528894341157) (lf 6241869909) (lf 7895963151853741735960) (lf 12214599752)) (node (lf 11745452199) (lf 7047028777) (lf 8412471988117571960860) (lf 128649974775880))) (node (node (node (lf 106507) (lf 8781695095570539806740) (lf 106507) (lf 106507)) (lf 15436726471) (lf 3482023) (lf 918826691014000680)) (node (lf 84122707067016) (lf 6241820693) (lf 3391851) (lf 1035922480349102124)) (node (lf 126455515512999) (lf 122610245099727) (lf 8043591147639215128600) (lf 1026938374999277654)) (node (lf 12282405043) (lf 1071985919098699946) (lf 8412526031313100505116) (lf 8634058123372137234508))) (node (node (node (lf 1695889) (lf 8560289157077627813956) (lf 1695889) (lf 1695889)) (lf 119860593524939) (lf 3195179) (lf 1035920281325846568)) (node (lf 85837127663781805736230924) (lf 5839167561) (lf 3416479) (lf 1026919677798449204)) (node (lf 1044931881915957412) (lf 15504023779) (lf 963853888912949272) (lf 102262635036730)) (node (lf 1107989974220062870) (lf 909359) (lf 7896125283639350624284) (lf 1035944469373648980))) (node (node (lf 11879456905) (lf 114362968211596) (lf 3359035) (lf 837764095133827116)) (node (lf 14966841503) (lf 8120967193) (lf 92363808899083) (lf 963869284357554228)) (node (lf 90673421238057828838834188) (lf 108203214782563847118798886) (lf 981868289704280088) (lf 116554675683400)) (node (lf 4094124077) (lf 811059) (lf 1053928081825988636) (lf 8634103164865969160278)))) (node (node (node (node (lf 1351829) (lf 1053967665184194660) (lf 1351829) (lf 1351829)) (lf 55530505183301) (lf 16577650871) (lf 100066833203240)) (node (lf 100615985504407) (lf 5436416017) (lf 3408225) (lf 8043744281021662281772)) (node (lf 12148088997) (lf 6510321741) (lf 756688308335345688) (lf 12214796360)) (node (lf 3288719405) (lf 15638249640) (lf 6862963500321660567580) (lf 125352379449416))) (node (node (node (lf 42334217805837) (lf 6494001601647080685604) (lf 42334217805837) (lf 42334217805837)) (lf 5436416069) (lf 3244301) (lf 8634031081983163662376)) (node (lf 32437673631771) (lf 14295908500) (lf 3375473) (lf 1026920782679015476)) (node (lf 3288670247) (lf 122610177917086) (lf 8633886957998994522136) (lf 1053962171786805338)) (node (lf 4094074901) (lf 7315742765) (lf 837755299040804892) (lf 1053954470105055308))) (node (node (node (lf 113261375897744) (lf 8191291228506517274698) (lf 113261375897744) (lf 113261375897744)) (lf 1679437) (lf 3522861) (lf 7822230229749414133804)) (node (lf 87971467575444) (lf 6510272537) (lf 3539325) (lf 7896125296833490157620)) (node (lf 58827831877675) (lf 107598678076773038304280644) (lf 1053925882802536472) (lf 981886981401952314)) (node (lf 8120606745) (lf 131407344877774) (lf 8043735265026314502172) (lf 1026937271326900308))) (node (node (lf 29139004465171) (lf 14027448523) (lf 3350935) (lf 963864884029227052)) (node (lf 10625756950164884619280) (lf 52233044189211) (lf 12214796299) (lf 1035926877187604532)) (node (lf 96768634470564) (lf 9076870067985174806694) (lf 83570937561112) (lf 116556286296136)) (node (lf 4094009373) (lf 2023603) (lf 1053928082765594652) (lf 1053959968602800214)))) (node (node (node (node (lf 73735) (lf 8191291192222633558024) (lf 73735) (lf 73735)) (lf 14295867589) (lf 761917) (lf 954855485617012776)) (node (lf 117659959279767) (lf 14027423888) (lf 3424613) (lf 981879283209945132)) (node (lf 15369412773) (lf 6241755165) (lf 8043555118842196099096) (lf 963886880704348244)) (node (lf 11879702701) (lf 13355938164705535475786) (lf 8633850931400998748188) (lf 954875277631717452))) (node (node (node (lf 112710479126669) (lf 8560289139485441769508) (lf 112710479126669) (lf 112710479126669)) (lf 50033081294923) (lf 3211543) (lf 963862687287787560)) (node (lf 120409073885339) (lf 1761367) (lf 3482023) (lf 837768493180338228)) (node (lf 7046766629) (lf 6510321745) (lf 981884784526180376) (lf 128655075131488)) (node (lf 12148162708) (lf 7315693645) (lf 954848888547246108) (lf 1053954471044661324))) (node (node (node (lf 5435957261) (lf 8781695136252470034526) (lf 5435957261) (lf 5435957261)) (lf 100344827939109294114947140) (lf 3391797) (lf 100067101442092)) (node (lf 4228128799) (lf 6510256201) (lf 3473791) (lf 7896161325630509187124)) (node (lf 128654538801323) (lf 128108474425541) (lf 918817894920978456) (lf 963882476215304264)) (node (lf 1531963) (lf 1657385143260479568) (lf 8043744272225569259548) (lf 8412697199984778100822))) (node (node (lf 10537345173) (lf 13893198023) (lf 3195211) (lf 1035922479140896812)) (node (lf 10805780625) (lf 12765570287955624935450) (lf 8053850119) (lf 1026919679140855860)) (node (lf 3288719403) (lf 8121032807) (lf 1053925883742339096) (lf 1035945568885194824)) (node (lf 12819325103) (lf 135255098540210) (lf 7822194198753371848744) (lf 119854821277786))))) (node (node (node (node (node (lf 1155209) (lf 1035953265466703968) (lf 1155209) (lf 1155209)) (lf 1564849) (lf 2023543) (lf 7527082322370501181480)) (node (lf 12147990677) (lf 8781650092566125297862) (lf 3490133) (lf 8412634126500250615852)) (node (lf 29140078370853) (lf 122060489179290) (lf 702645112806801432) (lf 116560447045704)) (node (lf 7449600047) (lf 66527500738633) (lf 7822176177757792567324) (lf 119854821228616))) (node (node (node (lf 9740205143287027277830) (lf 8560289126291302236172) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 98531217785703672605851654) (lf 210014103650366) (lf 92367030386728)) (node (lf 88520954929289) (lf 14698586323) (lf 3424615) (lf 94566053838892)) (node (lf 10847144907794593103878) (lf 6510338127) (lf 7527082313574408159256) (lf 116560447340628)) (node (lf 797232803100295312) (lf 130857656139946) (lf 7822230220953321111580) (lf 963882478497087564))) (node (node (node (lf 918828892453732493) (lf 8191291214212866113584) (lf 918828892453732493) (lf 918828892453732493)) (lf 120410416455883) (lf 3162407) (lf 1053934678895755304)) (node (lf 1286173) (lf 1108003719927611542) (lf 3219847) (lf 963869282075738164)) (node (lf 97318121824393) (lf 6778806339) (lf 837753101628162072) (lf 954865381221662778)) (node (lf 1107989974220161190) (lf 909419) (lf 1035913683047874588) (lf 981901273442500692))) (node (node (lf 11879456909) (lf 114362968260804) (lf 3211577) (lf 1053942379906416684)) (node (lf 10671579287) (lf 8120868889) (lf 85768349646855) (lf 963869282746941492)) (node (lf 33538124898341) (lf 127558718357668) (lf 963853891194765336) (lf 1053954470104891464)) (node (lf 104466155389082) (lf 974931) (lf 981870488727535644) (lf 1035945568885276758)))) (node (node (node (node (lf 1220749) (lf 126451891093600) (lf 1220749) (lf 1220749)) (lf 5033746499) (lf 974935) (lf 8486313014205142695976)) (node (lf 954862087519273109) (lf 5436448841) (lf 3473755) (lf 954857685445673004)) (node (lf 99517413531813) (lf 6241869901) (lf 756688306724732952) (lf 125356540198984)) (node (lf 12819226795) (lf 128108608659625) (lf 8633832917002489233436) (lf 8053850184))) (node (node (node (lf 352267) (lf 8560199059796312801302) (lf 352267) (lf 352267)) (lf 15436792007) (lf 3227913) (lf 7896161319033439420456)) (node (lf 87971199107208) (lf 5704818709) (lf 3441003) (lf 1053936878858616876)) (node (lf 126456052433063) (lf 122610245099679) (lf 810731502253277208) (lf 117659958968406)) (node (lf 12550840499) (lf 893035) (lf 810733702887145500) (lf 981896877006602316))) (node (node (node (lf 1433759) (lf 8781587036667273412678) (lf 1433759) (lf 1433759)) (lf 128656686547147) (lf 3391789) (lf 1053934679835361320)) (node (lf 88521223397525) (lf 8120885333) (lf 3441021) (lf 1035926877187407924)) (node (lf 1044931881915957384) (lf 15772459235) (lf 83569326751768) (lf 954865382027067450)) (node (lf 9076653868811560468630) (lf 7449960551) (lf 918820092333621276) (lf 1053958868151566420))) (node (node (lf 14027202705) (lf 5436465227) (lf 3473723) (lf 837764096744439852)) (node (lf 1318945) (lf 8120770585) (lf 92367030124551) (lf 981883681256456244)) (node (lf 90673421238059478307602444) (lf 9076870068535266394310) (lf 1026904284635856920) (lf 1026937269984591944)) (node (lf 4094124061) (lf 679987) (lf 85769960816668) (lf 1026938370838528086)))) (node (node (node (node (lf 1613973) (lf 1053968764695822438) (lf 1613973) (lf 1613973)) (lf 55531042054213) (lf 991351) (lf 837761896110571560)) (node (lf 118209782161559) (lf 6510223377) (lf 3514795) (lf 963864884700430380)) (node (lf 125906229469349) (lf 6510321693) (lf 6641602569237720039448) (lf 954875283403079756)) (node (lf 3288703017) (lf 15638233256) (lf 774704902646890524) (lf 126451891093576))) (node (node (node (lf 9887797112474236461066) (lf 8560036937906308562980) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 44535120437257) (lf 3162383) (lf 954855488033030184)) (node (lf 50031738724379) (lf 117112082825364) (lf 3408241) (lf 100067638706228)) (node (lf 7046766631) (lf 122609909481630) (lf 810731503863889944) (lf 119858982223962)) (node (lf 3557072917) (lf 893029) (lf 8412553052910864777244) (lf 112158239883340))) (node (node (node (lf 1187857) (lf 8781650089261079969866) (lf 1187857) (lf 1187857)) (lf 44535388921925) (lf 3178801) (lf 7896017206044386557996)) (node (lf 87971467575436) (lf 8120885321) (lf 3359103) (lf 918833286473154612)) (node (lf 90068884478223274941366282) (lf 107598678076773038304280612) (lf 83570937364504) (lf 102262635233338)) (node (lf 8120508441) (lf 131407344877742) (lf 954848889352650780) (lf 1035944470581657684))) (node (node (lf 46732801122323) (lf 14027448519) (lf 3547567) (lf 981879282807144492)) (node (lf 10805829785) (lf 51133398212635) (lf 119852807815175) (lf 1053941275965521972)) (node (lf 96768634470540) (lf 1908841) (lf 8634103130781108699160) (lf 981902372551442504)) (node (lf 1564735) (lf 1859795) (lf 6641602578033813061672) (lf 1026940568519573594)))) (node (node (node (node (lf 188423) (lf 8560226073697495678984) (lf 188423) (lf 188423)) (lf 15369609413) (lf 1711431637323710524) (lf 963862685005971496)) (node (lf 1253401) (lf 1728595) (lf 3457381) (lf 981879284820557868)) (node (lf 1026919682631073957) (lf 1826911) (lf 774702705234247704) (lf 981901279213862996)) (node (lf 11879702697) (lf 13355938164705535475754) (lf 774704905868115996) (lf 8634031101774372962380))) (node (node (node (lf 11611119757) (lf 8781695104366632828964) (lf 11611119757) (lf 11611119757)) (lf 58829174317131) (lf 3490077) (lf 981877084186689576)) (node (lf 102265185861787) (lf 6376054855) (lf 3539313) (lf 8412553066105004310580)) (node (lf 7046832169) (lf 12986944728738600452128) (lf 100065759461400) (lf 12214796384)) (node (lf 99517749035156) (lf 7315693613) (lf 963856087936204828) (lf 8043744303011894837332))) (node (node (lf 3288473609) (lf 100344827939109294114947084) (lf 3424565) (lf 954863188104085548)) (node (lf 4228112407) (lf 8120967253) (lf 3506559) (lf 8043735278220454035508)) (node (lf 128655344124075) (lf 127558718603460) (lf 954846690329395224) (lf 981896874993221704)) (node (lf 11584834534455804051498) (lf 1657385143260479536) (lf 963856088607408156) (lf 8486484176279750525014))) (node (node (lf 99516339658901) (lf 14966972619) (lf 3342667) (lf 1053936877918814252)) (node (lf 725166411895472272) (lf 12765561280206010400794) (lf 8053850123) (lf 1035926878395613236)) (node (lf 3288719399) (lf 7047274569) (lf 6346436651858344083484) (lf 1053959967663112264)) (node (lf 12819325087) (lf 991349) (lf 774711501327269928) (lf 8634103167064992415834))))) (node (node (node (node (node (lf 1220745) (lf 1053967664244621408) (lf 1220745) (lf 1220745)) (lf 1450145) (lf 991351) (lf 7822230227550390878248)) (node (lf 14295474325) (lf 1712209) (lf 3408215) (lf 8633995055385167888428)) (node (lf 55528357437477) (lf 120410617757850) (lf 756688305114120216) (lf 117659958689864)) (node (lf 11879702699) (lf 8121032777) (lf 7895963154052764991516) (lf 125351037239368))) (node (node (node (lf 11342651529) (lf 8191291198819703324692) (lf 11342651529) (lf 11342651529)) (lf 127008023109831) (lf 3195139) (lf 918826689403387944)) (node (lf 720660063086346376) (lf 14698602707) (lf 3457383) (lf 8634103141776224976940)) (node (lf 100617059377319) (lf 6510338079) (lf 7822230218754297856024) (lf 981902378725490774)) (node (lf 1466419) (lf 130857655943338) (lf 7896017197248293535772) (lf 981896875395989580))) (node (node (node (lf 81605370723245044590002182) (lf 8560226095687728234544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 129206509478091) (lf 3227943) (lf 92367030583336)) (node (lf 85837127663781805736280076) (lf 9076798001593970114710) (lf 3375485) (lf 981883680853655604)) (node (lf 128104447385737) (lf 6778806307) (lf 918817891968155672) (lf 963872580610621498)) (node (lf 1107989974220161174) (lf 909415) (lf 85769960620060) (lf 981901275053113428))) (node (node (lf 14026940557) (lf 114362968260748) (lf 3227961) (lf 100067101835308)) (node (lf 12819095707) (lf 8120967241) (lf 85768349646859) (lf 8412679166894570913844)) (node (lf 33538393350181) (lf 1892455) (lf 981868288093667352) (lf 112158239719496)) (node (lf 102816283967642) (lf 974899) (lf 1026906483659112476) (lf 1053959967663194198)))) (node (node (node (node (lf 1351821) (lf 128650914381920) (lf 1351821) (lf 1351821)) (lf 1613893) (lf 16577781975) (lf 810740299956912168)) (node (lf 10256524826167014998022) (lf 6510223437) (lf 3490139) (lf 8634031084182186917932)) (node (lf 11611218085) (lf 6241869853) (lf 8412471985918548705304) (lf 126456051843144)) (node (lf 16040452267) (lf 15638249700) (lf 756690507358601244) (lf 1035953265466703944))) (node (node (node (lf 614411) (lf 8781559990880253329434) (lf 614411) (lf 614411)) (lf 126458200178887) (lf 3260681) (lf 8043735271623384268840)) (node (lf 87971199090824) (lf 102762974726246480931749908) (lf 3457387) (lf 100067638313012)) (node (lf 1384489) (lf 122610177982670) (lf 8412526029114077249560) (lf 119858982027354)) (node (lf 12550856883) (lf 7315742821) (lf 100066027700252) (lf 1026932871938179148))) (node (node (node (lf 1695903) (lf 8560289158177139441734) (lf 1695903) (lf 1695903)) (lf 128657491853515) (lf 3440941) (lf 6862999537914772619308)) (node (lf 88521223397517) (lf 6510272585) (lf 3473789) (lf 1053941275965325364)) (node (lf 1044931881915941000) (lf 15772475619) (lf 1026904284635660312) (lf 954865383637680186)) (node (lf 3557105689) (lf 131407411994831) (lf 8412634117704157593628) (lf 116556286394452))) (node (node (lf 1543675923) (lf 6376005711) (lf 3522875) (lf 918828887084433452)) (node (lf 53328528793629) (lf 1794139) (lf 92367030124555) (lf 981883682867068980)) (node (lf 97318390292645) (lf 9076870068535266394278) (lf 1035911484024815640) (lf 1035944469373550664)) (node (lf 4094074925) (lf 2023651) (lf 1026906485001322524) (lf 8634112172065223917654)))) (node (node (node (node (lf 1613989) (lf 999883787524096026) (lf 1613989) (lf 1613989)) (lf 55531042086981) (lf 991337) (lf 837761897721184296)) (node (lf 118209782210711) (lf 14027440332) (lf 3375461) (lf 8634040091381441675308)) (node (lf 15369314469) (lf 6241820749) (lf 819749700382326808) (lf 112162400632908)) (node (lf 3288702993) (lf 1925227) (lf 7822194192156302082076) (lf 128650914381896))) (node (node (node (lf 9887797121270329483274) (lf 8560081973902582349860) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 99135754491495030974873608) (lf 3244303) (lf 963862685677174824)) (node (lf 102815008792731) (lf 117112082825364) (lf 3441009) (lf 837768491569725492)) (node (lf 3288670245) (lf 6510338141) (lf 100065759264792) (lf 125356540199008)) (node (lf 93091568025196665124454420) (lf 893005) (lf 837755300651417628) (lf 1026932873280389196))) (node (node (node (lf 1140957193) (lf 8560289163674697580624) (lf 1140957193) (lf 1140957193)) (lf 44535388872717) (lf 3244337) (lf 810742497369554988)) (node (lf 86321998758028) (lf 5839069209) (lf 3383707) (lf 8412634130898297126964)) (node (lf 129205167038635) (lf 107598678076771388835266596) (lf 8043699234030272217112) (lf 1026922977675739194)) (node (lf 171531867422744) (lf 131407344681134) (lf 8412670146501176623132) (lf 1053958869091172436))) (node (node (lf 46732801155093) (lf 14966989007) (lf 3342663) (lf 94564443029548)) (node (lf 10805813401) (lf 12765570287955625001034) (lf 116556286296071) (lf 98964100350004)) (node (lf 95119165653132) (lf 7047274597) (lf 1026904285978066968) (lf 117654187327560)) (node (lf 1432179320012783646) (lf 1859763) (lf 6862963506918730334248) (lf 1035947767908532314)))) (node (node (node (node (lf 319495) (lf 8560289124092278980616) (lf 319495) (lf 319495)) (lf 15369674949) (lf 210014640652382) (lf 92365419773992)) (node (lf 1677893641) (lf 6107603027) (lf 3539301) (lf 1026915279752134700)) (node (lf 1368103) (lf 53332690034775) (lf 8633850929201975492632) (lf 116560447144020)) (node (lf 11879686313) (lf 13355938164705535279146) (lf 6862999529118679597084) (lf 954875279242330188))) (node (node (node (lf 13758603405) (lf 8560081975002093977638) (lf 13758603405) (lf 13758603405)) (lf 58829979623499) (lf 3522845) (lf 981877085797302312)) (node (lf 119857371906203) (lf 103367511432038389123694614) (lf 3252619) (lf 837768494790950964)) (node (lf 89464347790445215167578120) (lf 1859683) (lf 1026920780799967256) (lf 1053967669344944228)) (node (lf 12148048020) (lf 7315497005) (lf 981870486714122268) (lf 963886874932985940))) (node (node (lf 5435957257) (lf 100344827939107644646129676) (lf 3473717) (lf 981884785868357676)) (node (lf 6375858207) (lf 6510256153) (lf 756688302966505479) (lf 954862083492184116)) (node (lf 1417261) (lf 127558718603428) (lf 954846691940007960) (lf 112156629106760)) (node (lf 11584825526706189451290) (lf 1657385143260282928) (lf 963856090218020892) (lf 8634058128869695373398))) (node (node (lf 117108525703317) (lf 16040714443) (lf 3457357) (lf 94566053642284)) (node (lf 2885984291) (lf 122610245001371) (lf 6346382606463792283672) (lf 1053941276905127988)) (node (lf 4228259887) (lf 8121032805) (lf 6641584557038233780252) (lf 117655797940296)) (node (lf 12819292335) (lf 958565) (lf 774711502937882664) (lf 1026940569861783642))))) (node (node (node (node (node (lf 1351817) (lf 125352379449440) (lf 1351817) (lf 1351817)) (lf 12752126112) (lf 8121147495) (lf 810740298346299432)) (node (lf 117110136348821) (lf 5436465225) (lf 3359067) (lf 918828890037256236)) (node (lf 55528894308389) (lf 6510321755) (lf 7822176175558769311768) (lf 119858981978184)) (node (lf 11879702695) (lf 8121032745) (lf 756690505747988508) (lf 126450683084872))) (node (node (node (lf 92919001391241) (lf 8560289130689348747284) (lf 92919001391241) (lf 92919001391241)) (lf 14362984647) (lf 3326211) (lf 8412634124301227360296)) (node (lf 87971199107220) (lf 6241820741) (lf 3359083) (lf 1026915281094344748)) (node (lf 127005875314855) (lf 6376087639) (lf 7896017195049270280216) (lf 117659958771798)) (node (lf 3959857203) (lf 129207784521898) (lf 810733701276532764) (lf 8486484170782192386124))) (node (node (node (lf 1302673) (lf 8191291221909447508030) (lf 1302673) (lf 1302673)) (lf 129207314784459) (lf 3408169) (lf 1026913082071089192)) (node (lf 85837127663780156267462668) (lf 6510272597) (lf 3391869) (lf 98962489540660)) (node (lf 792726454291169416) (lf 7181492323) (lf 954846689523990552) (lf 102261024423994)) (node (lf 1107986125593821334) (lf 909391) (lf 7822338307344378200092) (lf 1026937269984690260))) (node (node (lf 10805715081) (lf 112713499443340) (lf 3277113) (lf 837764093523214380)) (node (lf 14966579355) (lf 6510157849) (lf 92363808899079) (lf 8634040095779488186420)) (node (lf 90673421238059478307651620) (lf 108203214782563847118798918) (lf 8634058094784834912280) (lf 963886874261880904)) (node (lf 4094124085) (lf 811091) (lf 1035913683048071196) (lf 117655798022230)))) (node (node (node (node (lf 1613965) (lf 1035953266674679908) (lf 1613965) (lf 1613965)) (lf 46734412161093) (lf 16577781943) (lf 100066833006632)) (node (lf 10256777027746147745798) (lf 6510223433) (lf 3318163) (lf 954857687056285740)) (node (lf 125905692598437) (lf 6510321749) (lf 8486258962213521129496) (lf 128655075131464)) (node (lf 1450033) (lf 128108541542568) (lf 6641602571436743295004) (lf 1053967664244621384))) (node (node (node (lf 1155085) (lf 8781650062872800903194) (lf 1155085) (lf 1155085)) (lf 40136939708425) (lf 3195149) (lf 954855486422417448)) (node (lf 1269787) (lf 14295908548) (lf 3285391) (lf 100067638509620)) (node (lf 2751782949) (lf 122610177982622) (lf 8486313005409049673752) (lf 1026940574022533210)) (node (lf 4094074917) (lf 7315742797) (lf 100066027896860) (lf 1035940071327137868))) (node (node (node (lf 1695919) (lf 8781695123058330501190) (lf 1695919) (lf 1695919)) (lf 128657491869899) (lf 3457325) (lf 810742495758942252)) (node (lf 86322065875085) (lf 8120967255) (lf 3506557) (lf 98964100153396)) (node (lf 1400875) (lf 1876069) (lf 1035911484024619032) (lf 963872582892437562)) (node (lf 8120606761) (lf 131407411994799) (lf 918820093944234012) (lf 8634103163766457532500))) (node (node (lf 1220629) (lf 5302214727) (lf 3309887) (lf 954857684640268332)) (node (lf 10625473221738958618640) (lf 52233044189259) (lf 12214796295) (lf 1026919677798645812)) (node (lf 97318390292621) (lf 9076843046387410583718) (lf 1053925882802733080) (lf 1053958868151468104)) (node (lf 4094074909) (lf 2023635) (lf 1035913684256079900) (lf 1035945570093285462)))) (node (node (node (node (lf 882795696851353736) (lf 1044949470611832912) (lf 882795696851353736) (lf 882795696851353736)) (lf 125908377247941) (lf 893021) (lf 918826688061177896)) (node (lf 117658348617879) (lf 14027440272) (lf 3391845) (lf 963864886311043116)) (node (lf 15369347237) (lf 6241820701) (lf 774702703623634968) (lf 112162400829516)) (node (lf 11215841098488869093392) (lf 61030076604459) (lf 774704904257503260) (lf 8043735291414593568844))) (node (node (node (lf 95118293082253) (lf 8560226089090658467876) (lf 95118293082253) (lf 95118293082253)) (lf 1663051) (lf 3293455) (lf 8412679160297501147176)) (node (lf 120407194837147) (lf 14295793812) (lf 3457393) (lf 7527109350565335220276)) (node (lf 26940786647049) (lf 6510338129) (lf 954863186761908248) (lf 126456051843168)) (node (lf 12148162724) (lf 892973) (lf 918820090991411228) (lf 1035940072535146572))) (node (node (node (lf 2214731789) (lf 8781695128555888640080) (lf 2214731789) (lf 2214731789)) (lf 51132458639373) (lf 3260721) (lf 810742498980167724)) (node (lf 87971467526284) (lf 8120885273) (lf 3408255) (lf 918833288083767348)) (node (lf 102266259734699) (lf 107598678076773038304034852) (lf 918817893310365720) (lf 954875276826345544)) (node (lf 171531867324440) (lf 131407076245678) (lf 954848890963263516) (lf 981902372954128470))) (node (node (lf 46732801187861) (lf 16040730831) (lf 3424585) (lf 1026915279751938092)) (node (lf 10805813393) (lf 12765570287955625000986) (lf 116556286296075) (lf 8634103146174271488052)) (node (lf 96768634421388) (lf 66527500755045) (lf 1035911485232824344) (lf 1026938369496236104)) (node (lf 12819325111) (lf 1728691) (lf 774711499716657192) (lf 1053962166686449754)))) (node (node (node (node (lf 581639) (lf 7674584201973245181964) (lf 581639) (lf 581639)) (lf 1630279) (lf 210014640652350) (lf 1026913080728682536)) (node (lf 270361) (lf 6107619411) (lf 3359079) (lf 1035922479141093420)) (node (lf 10846892702916925472774) (lf 6510338139) (lf 774702706844860440) (lf 1026937275487649876)) (node (lf 11879686289) (lf 13355929156955920744490) (lf 810733699665920028) (lf 8043744298613848326220))) (node (node (node (lf 13758734477) (lf 8191291208715307974694) (lf 13758734477) (lf 13758734477)) (lf 99739700883462732043010058) (lf 3178785) (lf 1026913080728879144)) (node (lf 981886983952629915) (lf 1108007568553951430) (lf 3449251) (lf 918833285130944564)) (node (lf 97318121824421) (lf 6913040483) (lf 1053942378564239384) (lf 125356540362852)) (node (lf 105015642742935) (lf 1957999) (lf 85768350007324) (lf 8412679184486756958292))) (node (node (lf 3288604689) (lf 100344827939109294114897932) (lf 3522869) (lf 100067101638700)) (node (lf 10805829787) (lf 8120868937) (lf 756688302966505483) (lf 8634031088580233429044)) (node (lf 26941055131685) (lf 1044961022799544484) (lf 8043744270026546003992) (lf 1026932871938015304)) (node (lf 104466155454634) (lf 1657384043480219696) (lf 981870487116922908) (lf 981902374564741206))) (node (node (lf 14295441557) (lf 14966972615) (lf 3490125) (lf 7822338316140471222316)) (node (lf 2886000675) (lf 122060489244874) (lf 6641530511643681980440) (lf 102266795786298)) (node (lf 3154468903) (lf 7047258185) (lf 6862945485923151052828) (lf 119853210615880)) (node (lf 12819292319) (lf 958549) (lf 6862999535715749363752) (lf 1035947769116541018))))))
set_option maxRecDepth 524288 in
private def p15923 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7ac2d448e385b60b1c37448cd85b20b6c36748c186ea23021b3c40906cd07760f481dc85fb0ecc47142f9878623e20e0c3ab1199016602c81c084d70c1c17c402d876a00b2019c05900650826135820881cf039c17e4437875a10da479c3ab11e5234603488d091af0dd446b430381720c0a494c0b904a5249e0d681c291c7041c471492587660d420e3c3f7038d048e074833081ff03fc091492383de07c432b492186fe2482407c37f06f60e14407438792421e441c3861e92430e241c28646923f0dd41bf837d0f2524763c883790f19094e1518300847f039c05d42098412094c11f42fd84f60bf419843d380b600621e8c3d1009e0f4a460c33f11ae0f14460491b830e04a248cc3b906a1245e1ad891587e60ad21b3c3c506cd236e20888da875302e41d4491386820eb41a9491187e60fb4161490f87260e441a48360915f0a84457490d880a1072485c2470741242602082688417082c11f490782120eec1ab44af86920dba1d4c1ad03c10dae1a683a882ff0f341a6836a81df0364077412382fe048a121c243095d241610e801106c1240e0a782370751240615088ff88220fe21c1c3b9070523f61a08350858b024c20882a505fe21d4162438384220e0c1a848f987560c7c47c83e707c623ee1cc8893083923e618f83ab119a128a47bc24704cd23d6265847d04bd0afe20882be89470c1c18f82f482430c4409084a291e70f041a3839891e301040b948ef892612d2476c28b07b123ae431841e91d3126c22e48e780de0352472c34106a5238e1c0835288d7132c21483d883bb0ec40a881dd073612b423544b7896e132a470c4cb09360d42264c4c90735237e224841e83b707a40ed48dd863e0bda0c4c189025104fe0c3813f0251236e04982a105820b0c234c27f0451076e1d88151098a11a40ed48d98812107a46bc3b31185235615284d4886f0d040474179886e0bda07ec40f07f100ae0bc80fd02be00aa469c04f02510266071809891a3061c0a181a2919f0e6c0f9814f03bd233624684db091612b41e1839911970f8420e48c983ee06b40ef48c78082035a462c8630839230e19f835291830da424f849480f701ec0dc48bf854a0c0245ec3c3083d22ee15182ae9173124c25548b7808205da45ac4cb08520f7a459c2a305610e761d5839c91630a8c15a48af842e0ad2456c41103890ace15082b29157132c256839e91530d7400a835a914f0a8415848a5842e0d82451c41101260712450c15503c90e761e1839c913f0d2c1d04897848e0bfa42fc41101260b0226ac0b906010be618f82f889a30a341da825a899f021415a44c9894e1312263c1550745130e1a5835c897f13140d3846903b900b60168029051a096a25ec34d074112e60be804508de07d2257c329054a0bfa06dc0e30175023606d808c86ab0a841574223835206da019c23304aa008c44b803283f707ec02841c9834e076a0e0c2550065054e1408228824311fc266409d813a0062010c1c107e2072200cc0190041008e00c8022811f0ff41aa4035805200d2015c02b02a5007e00f8222803b0074090401b8036023a046c01b011908fe016823e806700a401944a3851a217a0dac40103690ab61ff82ac848300b4120435787fa0d5a1a8c3fd06a10d4e1fe8352893312fc2514477897e11da249c4bf093111ce26484c6889713242254465897a1192236c47308d9117e239845e88a311cc228443d88e610f2246c4930919120e249848288ff124c23f443b892610ea256c4b90959129625c84a488fb12e423e449b8972126a253c4d5094d127e26a849e88cf12bc2334441895e1102212c4c30849106e268841a899b133c20d44c7898e106a262c4c50835132e266841a884f132c20d4001884e0002212c4250001047e00e811e889f12e4227448f82fa017c0cb447b854a0c12237c48f08dd11c6238847a82470074091489d86f60a6208fc17f023d11e626184789137061c02848998856115223ac47108e9225e215843089130c1c14f831d05ed10de26b84c90911011621b8044912b049c0e1487188160c842104445897a1112215c4bd085511a626a8468885f130c21744d388921082260c3fb0922112620d887109a5110e4318494887f130c2244435886a0112219c4c1088503be0778045086610fa449c4d709531324254411f81fe047a229c197008a114c219c4c1086512de1ed8429885212da089c113036d224601380aa911f024c0e34491880a108222cc4c908b10cee20d833b0922131a446c1ab03711246264849091170a84444c07d0561221e04081b890970f14110884a890312fc240448789aa121a22dc15903c503de25f845a807303dc01c80d28317062c0ab488583120562441c21704c522061238262853310741ec84d309aa12c214ac29500920a6243fc1e103ca062c0ac487d835606da43dc3b310f30ff41ab88778836126425f84ca90eb09e411440fb84f2089a070c3ed07e60b02033c06701c2028c07d427584ea0a5a197c275052e011c198432d865e013419648738836121c438c4d5098921be1d7823d0739125e264849690db059c435c41b089e12e4266486987ee0fbc09381c690cf0c2c11e82fa90cb0c1c17b486389aa134a095c1890255218614f82f490bf0ed418882588e4f217438282e50e4d217616782d30e11216e145828f0f65) (q (ReplayFast.packedGroup 6 0x27e428d42fb880a031c200839d03a2116c26584c5095a218c24383c3121a107c19381f30a721c5411e82fa8a7323240a7888510de249c20887a088b70c2c4c789f90aad0e7601e826685eb05640c2820681cf20340738788849f0f141bc83d8844f0dbc1b68281044d039e4b282eb111615ba063c0c704f6039c19880e9809603a422d40c785ea0e7449480c70a72093c32e4539846e0be21cfc307073d0bd6063839d05ea24a41d881ed080208dc4e98539073f131424384cb095a0c7c13584a3015e0f9c1f1839f09a6053c4e749d3860e14e64e9888b0e66074429c49d38e662686167872485eb24a412741c1853e0c9c0e082f485f70bec396498f8e5a0c2c38a439d9252093c1ce888b0e7625b60e8853a873b24a412787270e75093e4648159009e093a17dc3c3073a1f941cc814f03e60f9c0f180af05f5239e0d689e28fcb0f0c1cc83e1083d1f760fb8781919210444c741698802109c26580f7089e06d40b4802f11cd031e06387810fb91dbe16d876e8fbb1f2c3c482df10191e06496876f8ede0b943ea425b851a00c412d427193161ce2063c2711252031c3ee87e50f0208344f885f106261784355881112da231608488789013103c4c947e5818e20323eec0c704e224a44f88401046e20343c0820d042e198c09087b88f1f0edc35540c784e20a8c063849f05d20b943bd855110be1c3a24fc6a1100a04241be81d10e7215bc0fb88c9110a00844938093081e1f9440482bb867e235c24a8863093e252415d8366818f09c449489f105460c040578401046e124406386630f02083409082e50ec51e0645d8270818f198c063449185460a6e10b82ae84e30a6c106849104e220343558811100207b4084896d060e21ea14dc49104e21e0414d82b5100201bc2f08237060e1004355881103da042421384c501ee121c4e981b48537178411b880105361004183868513b11e06248880c84e309c410b824c84e309c41264731898a10241e2832111891a160f686aa8cc70ed41db868484e32034400866304e20ad403786ab076e07b420084c5090e109c07b823709460fac0da810113ea2292138c3f306c2093c138800d04d1198e1838800892310044f989d70bc212441068567060e27dc0f684270926198c48382e50f1d198e1be83850f1d159e1728780892327cc4eb82af03a2159c24845e1876e0ecc352449188020a6c1f783f7054212440f689a10cc5124611b87dd13b20c7c251848d09b612440f989e307661cf22b3c3070bc21cc42b389f9919207dc03e8885056a0fbc49349d793ae09324fbc2e50cf5275e10b82af07ee21fc127804d04e2275c05e49f587ea21fc127804d12d602f24d0c8c903ee26824f9c24f009e056446487388f530c4418387a88bc30c4c18385e093e307bc2ccc1ed0b31031e3d885e9018e1a823bdc2cf05ca1dea4f7c1ed0212271a4b7c31f12dd27b608481070bf527ae4f5830b060e1eca4f5c7f906221eaa4f4c0f713cf0fa40da49e583da166a4f1c98f03bd27863fe8307100d277e193831f0fcd27762f187f9061a17aa2f1c3070626178a4edc6d306161baa4ecc8730945275e01e821904d114f60e8853c93ab1cd4183872e93a70fac25149d187d6023a480c1ad1201273e0f981e2939b0c9c3f040c78632031a4e3c427011f03dc24981b5138e023a4e4c2a31391272e17286be93930abc00988b2818f1334018843b08fe097406389c7841a01bc15a49c58dea0c4c2d545cf938a173c18885ea938b0c6418987b28b9b271418883130b9927163d683190bc9270e4e186d30632169a4e1c311062616824e0c2a3137f00544dec011056926ee38d83070e3917462e88307061a174a2e8c7c3062617424dcc399112624324dbc3bb08e526c618b89b0936b03d406b49b380de06d24d8c309061e177a4d7c4db135b0f2c204841c930f07dc0938986934b07b44d249ab86120c3c37547a586120c5418787a493530b6433e49a7815e078a4d2c10912f5268e24988c2934322140e1499f864210724cec2e50d81266e16f82db0b7d266605c830107ee21fa4cbc3f510fd26560f984d2932723240fb898e93230f2c37d498f910a249a4c6c2cb05b61f824c5c1ad03ee07824c4c1f7130f103c493498590d605a22e3c985130e171c18885d2930f0c4c18c8798930b0c5418783170b95260e47481b49303043c0b8497f829a000c0bb497d84f2092a072c1df01ca02f24bdc341075a1fde43b83528fbb1fdc16787dc92f307ac2cf497788160c9c2694975849e09c4134457383a215ca4b9c9710f0a0bac2b5497185ca0ba42a6496f86421f624b6c37d06fe1e524b5c219099d25a6255849311f9259e1fd83fd0df1259617282d30fc9258e0ce817692a7254c37a496186b60d84087839092bf129c258495d84261b3a4adc12f06d125660e2895781c602f24aac37d07b5254e17c86ec92a302bc0f0494f867e0dd41d988e0929b12cc1ec494b833a043c0bb494988120f1420e494786820bf24a2c2cf05ca1d9a4a1c29d0945250619387e2927f1e2c16487e6927b074c295493b822e0d8249cc3fb07fe1b8249bc3c511b124d610d82689267079c0f785b0926322e41a9492f85b20b6c3c8492d85b20b6c3ca492b80ee17c247cc2d905b60b1c3be48ab875a22aa25fc1e7097d22ae1a088aa8d770ecc40845a98d76) (ReplayFast.packedGroup 6 0x121c17b4083810604640dd40d9801e035201cc48d135d00a60148565007200a413b80b91316266418d82710e7619cc200856703b21c8c187892d098a129c23984d709661c5c277866509e20a341e1833b084610741ee80d907c2065425c823b073115be23984d7083909c6014827713320c6c01c82710ade07b416d82e50cdd15be05c898b0ace00a416d84010e260c442b7872084e309dc05c898b0e3609dc05c80390ace1e942008999063615bc13847a58f4a09dc05c898b00720c5438a47a584ee02e44c580290e391e5e13d824a86070c6c181455590c624321afc34906bd0bd63d2879684ef09dc014856484ef0bd401c802904ee1e942aa87b103da0b6c4d447b185b61f943d882d90f05219e01780d68f631004266848d0e2e0b643d887948f370b9438345558052155413b471b83da197a2aac5550e7509de38e871b0cfe09dc0f6865a84ef100438982770e4119fe33f83bd075e1a3233fc79b076219fa3d8c23d12850bd64648885131602d40fb89270042104404b80f505e91e5e3d88311060e1e5a3d8c79906161f0a07ec34901f90a7614e88dc8437086c1d783b10d01086e3d883bd0d41060e4338548818f0b6c16f82e30a9500e610d80390306031c121829710df00f449a421b8172031e01e821b018d15862aa856090cf0b74170c2e10f15214e147885183da1ea60c988b48f1f073c30e46eb8326059a342c73b05b21c422b0c5610e3919ce0f686648c23073c30882e50c1d155616d85548c23073c308465d861e0c243fc45658aca1b3c37a82d90dc115962b288cd1339159636382df0db9158617287028aab1c7416f87088a9315c42a982d90ab914fe438872a838309ec1994183805205660c188f9128a05620c1c1c1030624fa293c3070f89146607a84f381a2026405341c18f7a1f34169876883070b2c16f877482b31f041668770805b262c0fb80b5012e0082014c2fb02b200a4151892901720c1413d802c805300a40ac82170306070444583c109c30ba4172852083830e740e0445b851a0a3c35f43c18a560bac363439d873a0b9416686e8873b1b3c1c2c2cf0d850cbe1a383c10735056645d8158864b0e141bd86fa85f706ac17cc087037105661aa815885e70a341ec415980520adc03e808702b208e40c141c18dd61b8c36986f313b608f40e04277847a0e7a11cc2390a560b5c371423985d20b3c2934063830a018c0d141838dfa1bb436b823d12a5056615b82af07ee21fc06780c681df0ba416782e50a9103ae07582d705d61dd2075c54b05a61582069c69b09121a5a063c97504cd027e0c28158805300a415180b9060a24a413d802d055d015e0e8853e805b085c1254029818e00a402b832d11160ae404f80e70ace00b407582f901a503ae2ac82e70ec900b60ec865d0059039e28c857905ce1e5204fc029065a222c04f87f90aca0bac3bf409f81ce031c014805705f60bca02bc32f110500a61ce82170ace0e7413b8401064a00a402b8895013e0c44262886301a60c8420583c30839034e3c182e70ad2222c3ef409f842e1eaa02bc2170802015c0f6886e80af0c7c18384cb098a12b4431848710cd00a6192839d042e09dc06387a91002085c14a820d0802030c18f8685098a218c243845b051a23d419d8851005200bc02b80eb0472034c06b80af00fa0bdc1f184d3083a060c04f84e101dd116e10b87b8864b0e7410b845b04ed00b62aa802d03da0b94339402d8622100426288630a720c9419184010622131443184cb085211f420283c305ca0a3401683dd083e19cc27981950971197632e81ed10a50be611e82f88aa30d1c1e588cf11b1146617482e50ef6222c2a8439d873a14641d5878e8fcb1f941d783b10d0d1f9635583bd0f7114661ce85190fca22560f6869a8fcb14641ce827708021f9440083c3112a0c84205841d09ae27ac23948958fbe198e3ee87328a330e7413b80c70cc607b4342851910df0be411e86868cc70c7c1838401099613142568863090e146433188678786107421183e10fdb0f8c0f9839b10ca1a460a789a68cc70c1c200831f0f720a3419d809f056e01f42bc451984ce0abc15b83f7019e21fa1cec0c70a320e742b3c3ab0cc5146613b87e508b7116c2b381ed059e1a4444581d10a31159e200856707861fb448684d708e60c442aac2cf05d215523f6c401064207442aa8311051a132c214841507b115563cf888b0aa9116e3f681ed08b6214e17c82e5047a19b222dc45b0fdb0c7c1838401098a218c48683c3063e0c1c20084c5090e13040f98863063e0b944a4870f1316232405788850912249c208840f0fd920be03e89b4905b103c093834907160db23f2c0c70739197618f8307080215be26288630a730f0c486445b83da27da178c40f112909de13b877f0ff20744169856511161f5a177c1f7124d09de07382fb05de09dc10b80e705f60eac20082f1042e27aa13bc0e705f6031c13b82f385de0eac20089eb05e3132c26284ad10c6121c3d983c3047a21bc3f28399029e07cc1f381e3015e219a13bc40104ee0bbe0f686a284ef220c133806504ee0a141d583c305de033c45782f108161f9a177c2ef099610a41ec8373132e0d6a13bc277052d0bc615a88af07e6277c1ad837305310bbe177885305e220b2177c2ef05e620ba17dc3ab043a0bec0f681d10cbe))) (q (q (ReplayFast.packedGroup 6 0xc6c0478341075a0f0c4dc40d591161382069c08f007206b40d283f701d20444069848b06820eb406a83071341034e088803907ee03a404781ad01a60ff43cd8307073d044601c81ab073903561fe89ee811f044406a8075007206b40d283f70cca0d041d683fd011d044601c81ab01aa1bb432b83ad0d9e108c1e1837f02c1035606a807500720fdc49480b9060a0ca4042807a81ab00e40d6866507fa00e40d281ab035a0d0403a83f701d21acc1d6808f821207b40478427060e1cca03dc2b501aa0984125403980f600e4088880d0052127a088c2f70fba044417b888b05c200e44b6807a85ef0b841a080390222059401485e100f60bdc464814f110a0bbc201840f07361a4c34c869f064e0f2c439841c873700a408885e105c201ec01c82f71192053c084834107860e6c255849306fa239217bc96d00fa1462170c03905c21f7439d42e180721cec01c81650ff201ec351810900521784464888505de277c207880b06ea230c22189ac82c70a7c2668977091a07cc4a882f6822301ec01c802900ea127c0b2807500f600e417081630a2a0c241f581108a2b1f7439642e185c20b2c34985310fad0b861be8341075a1a2c3de87c302120c9c1a984430a7104463ee865e80f701ec17080390222136c44583c082230be403dc03900f61bcc43b873880f70b8401c807b0dba19540b289ab02bd01ee170803910ee01ec0db851d02221452298c30902bd14760e9853a8a2b18bc171850a89b71b8c16986c685c300e437a816985f201d201cc03905c20c1c0b482cf05d20b6c26d831f0a2a1a5428e888b0d19145620283fd077604240f684d3084e13340f98493091a078405782f707ce10541a944db80720b6c174816905c20c1c1f5848b09b6222c3ee865a89b71f7428a448b85ca0ffe167867087d70ff41cf439780de0e5a0b4c03902d20b3c17482db07d61b9c298888b0dbd0fae170803902d20b3c17482db07d60c1c0afc3c302bd0fae32986511116144a1cfc41513490b8617087dd007205943cd430382fa018422942e180720c0c3b782cf05c201f4158872507de264a181c039060600e405c898b059e0b6c38c4303859e0b6c3dd40d3859e0b6c344403982d201d418180390fba0a8418387b107fa0c7c359887f015e199408481ed084e1334246839f10c900e6181830705da01d43d8816907fa0ffc464898b110a02bc17783ef081e0c7c01c848b091a034c432810903da0f9c1f589c68917136c26681ed0d5626b43544039863e1bf437486fb007212221ffc30302d2122c05786b307fe1caa245c3070f620ff40f081f30a7e135c23986730d650ffe18382ed0f621f921cfc3e713a10e5e10682b686070c0c0b28662860701d43d8876f10021f7c1a083210e6623240a7888505de103c3ff83cb10e626b20b4c2f900ea0b6c0b442e1859e0ba42af416980ea0ba443b807b0a6d01d6014807502d20b760d6873e82d300a403a87d107fe204435383b1100e0c3c17087fd05ba1be40f684c5090e0a74057816885bb01ec16e857485c301d401480b902d3262c39f407580ea05a40f2c1ad0e7505a603a86a305c21bd40f6880d0f621c5c1fe81690cba11cc26284d7094e154439d8809101505a605c898b0e7501d63d8871700ea05a40d6866482d31aac18781650d3605a4057829d0916123425684db0aa21aa4404866482d3262c3324165817221fa03ac71705c205a40d681a5061e1ec41fe86b303da042420d84c508be121c0da806f00ea0c0c0b288010af20a7407a871a82cb0ff418781ed0e6607941cf839702c90c0e08481ed07fa106c22f81b500de02e406880f50a8105a638b830f05c21ec41fe816906061bf440081ed098a121c14e80af13161d02181c7b106820c0c464814f110a07944c580af1192053c18786ed053a122c256839b13122642181c7b1061e0ff446681ed098a121c0f2814f03be1cca0f2c3fd061e07b426284a706820f0c1cd41698172262c3a080b903ca053c0f081f3061e1ec41fe889303da11cc0b488ab09ae0f9411b83030841224e05c898b0d65223e208888e85c31c5c44981ab00f60b842b84893912621de0d5807b10ed224e38b81ab00f60b742a047b187760eb4355471787fa1f343d8868f11261b840f6872313161c5c3ee87c0912706ac03d872310ef23240fb888511ce1044016487391260e6a0b1c7dd0e39057e1be83bb07fa058423984c512f612cc25383db02be13c20b0c1610966125c25488e502c613c23f6c96909e11f961fe8673099a123424487328f630eec1d6868c8e2f02bc05c87170f891e9610886c6896323ac258403d807a035a3b7c2a301d11c6e05780d08d23232c1cd41df863e0c1c0ef81e503e602bc26983e387c621920b2c31f07fe11cc0b284d71195108e18383fd08e6131426b8487094e0c7c1a083c308461fb420e4165863e0c1c23984c509ae121c2538423053a0e6c0f9869082c30d041ed816102ca24c427845e18756178238bc3070e2721cc2444169821205a236dc30f137513c61a0839a81d302e426a830501d20702277c87711f912e618783070db50f761fe89a486770ff44bd425985820b0c13f8330832b0a2c12c408380920cca014c029010602e40ca4277858e1a5a138c2e70ee108ee3b7878905be1f2a0ddc19307b5020e13b81ab010506560d5887e8233) (ReplayFast.packedGroup 6 0x6de0a08101126e07cc0bc85db00ce059e08a85e4822717ac0e885af0a0207dc0d688a30a61019e1bc82ba80c3161c2f583fb022617940db83b306fa01840c7819d0342066c2cb85af0446169c084806703da23240a78167089a114424984bb120e0f7c11885be80cf165c1d985b100ce12cc1ed83bf078617a40ab83a280cf07a408483b3092e112c2398907122605ac10685e9005e095c2e58269052e09141334061822617942c380610b5e051c0a4830300ce07fc29e85eb03a2140401385bf071a014420782df05a6174c2ed82a10126089416140618bd60df41d9840509ca161c271811d0b5e049c2f3833f078a127c1b484a50932136425a8949126e093c1ed80dd02fa0184084853d8446169a181c303024a16ba181c1470b5e07f4033c02100ce081a0dbc5eb07ea06dc2d381d10b5e140418183f5111e14c62ed82d30b7d0c0e2c381130bd60fd40db85a70b5e0cf42f2840509ca138c08e81270bce0ddc1d9849f078a04241b484a50932136425a8949126e093c1ed826d84da037418141df81e607fc10341138b0e17ac29881df06ba0d8c1fa83490696044c2f383d10b4e0de441d81b3002620a21acc4a509b1077e2c385eb071614f41f983f506b2044c2d381d10b5e14042df82d305be176c2e988bb03bd14f62df836105be08742e9453785a6176a298c3c3078a17a42f3834b0a3b0e2c1ae4519926e110c46b451581ea081a229c1eb08e50186030826d08a513561a0849b095a13541a9450786960e8a278c34d098d04861da812089c308dc1d044898166122226ac4370202053c0b844bf922a0d8224fc4091181023e1d6808e886f0eb4278442393621742201c3ad11f908ce2008966804708cc01143eb87fa26da0cfc3fd08e506660cf819900a1042e085887c87970eac1da87b8878305d40cc815a873f0e7c0e881d30c090e7e29281cf0a0d0e76049885f07ee22b21cdc40f024e089a1ccc3f507da071206ac40501a90dbe207836e82c715840b143838546030218ec0df01810c5600880d6834b277c0d287f883b7076c3f842fb82a2059a17cc60105ca181a17bc2f70f9a0c443ce42f7861e0c543d942e1863622fa16ec2a511fd06160c28156812f038c04b42a9869622a20fcc1f90e8e0b7c3a541f985b607e2153c1cf0c3107260f381c884e30efc1d14261880224e206ac40b01a907060e0830484531e5c18240b7865602dc18041fb8e061c2416d871081df188c31982d90c8903ae07780ea83f30b943a141e58cea0b6c33741e38cfa1a8c16c868e83bf104404982590586013411441ab8356151c174876883570b8c16d854a834b0c843ef41838306152413887cc82f3024c0104173857e10440b4c3f70385059620084be82c71a14391416183f207ea05ac0b503c500de01b819f02e504661e1829881d307b446240e786820e0a06ac4090fdd02e608481070bf9023e1a08398805b0854016407b80de219a03ac4971299015e08c84c48073102c193829f02f21072016c2130ec900a603a80390052015c403807b0dde00b444581d10ad500b6014803900ae01d439a88c9110a00b203ac0390052015c047803900ae00a403a87c7061205943f94075807200a402b8075011f06b439a40758072015c01480750fc21f7439a407b8072015c014807a80eb00e402b802900ea1fcc40388050d3a0ec41fd832702c607b4377807b90ee1cd203ac0290072015c05c898b0e69015e01c802900ea01ec183830f0ff6015c3e7407b805200e403a807b035a1cf203dc029007201d403d86f7011e204406a87e9111615ca06ac029007201d4352807b0dee07b404780570ff620441fd831d01a901ee17d808e80af00a401c807510220a8c05c8929060a09ec03d80870dee015c0b240d58bc2058a069c0b91315023e014803900ea204416d87ce80eb01d404780d3035a0fdc01c802901d22752047c0e700eb023c445802901a606b40d5807500720352073c02901a617840d681ab07ee01d401c80e9011e0fec397872901aa01f407a80d101ce02bc38940d3807200a40b280d3060e1cbc3ee803902ca00a4069830700ea0b3c3ec40d381a607dc3c080d311922214047802d85de0fbc444802c8223003c06b40d381a600a404780750072044444580d48223034c01485e102ca01d401c83fb0e5e1ca418e816301cf19840f686b081a70be4047c0d30fba023a06ac53d0d61023e03a80390052023a069c075007200a44c682cf0f7d023e16d871e80eb00a401c82dd007200a435380750df207b420083b102ca1ff44f0831f08e6132c26284d7095a121c0ef814f07861a4203ac1ab02d100e601c81ad011e1ce40478039034a0fdc03a80d305620abc037807d041a03540b0851b05d619d206ac07500720fdc158807d01a6023c0d583c081a7023c0f2803880eb034c03a808f007206b40d280d507d61c7415382a902c1035601c808f035a197a069c08f007206ac0d686ae811f00e41fb808f01a60ac403e80e680af06b41fb80b909aa0c1413d807b00fa015a069c08f007206b403a82db0e41023e01c81a507ee023c06980d50222222c17282e905620abc037820d0a2e058608481ed130610da088c111011e00e40d682db0cb61b6c0af40d581a6023c01c81ab01aa04440478039035612e416d815f0ca1044605c803907ee0c1411b80d311aa)) (q (ReplayFast.packedGroup 6 0x1d060b1871f0e42222c393471f82c61c0c29a82e90e111c160ce8245848a258a043c1630dfe1c7c0f386ad0e06021c29a88a70e090fc61e183f08e3f1bfc0f585ac84f30f341e7805082ff0f340bf82790979199e333871f0d691cfe106873d80de0aca382c71105ae1c12307c1a10336014224ac53503a6183a21bc495094e10da399c30d06321d6a2dbc30b0b6d1cbe2d683130e111ca6394831906261d72394c5bf062216da18ec1d10a09036645982b701b2003c18e466783ce07b433346a58d4a2422392c3850d8d1b063c382cf0ef117861f985e08c9f07bc0f8864e854f0a9c36047238f1e1b1a390c6ad03a214d238fc1e903ce193a24ec1e712f11146228891282eb01040ba43f188520ecc1f883da88a3114424e471d851a1da238dc21d120a0ad215cc21911ed00b63b8802d0f21099615c8264863b0c7406b47198c8e074430440d98026036238bc3fd129d02f615180bc8e2707a40f5859a8e07020444383f70561139610b891688070ed4476408f880622e404744e389c61392228c45104150e1e381837d070d1c0e49083870702188a263c2cb05b618d213ec55f04fa131a37ec3b504220652133c10f04ce0d2c4b046f78dea19dc3a946f383d6079c2d5412b86220c6403040f18256051a070c0f101c1164616f82db0ce90b460f3859085830a94160404b8096011c0d142b9857203ac3c582d10aa5099607585630efa0b9c3f3426384ca003c13146eb85360fcc45246e7877e09ba229c3fd0766114a252c3fd09491b7e14786ce8db70a341ef46cd861a1dfa181c07f114d03c6234891080bf017c0cb830301e1015602a80188d731d4c18985b48d670f1417946b1861e169a313c3b30c4d0dd635782e50d590d6649985a7126607ac35c42bb86ea0d62137c40b133d082e1d882ba82d30ecc0b440df84de082a031c16f00c5032e06580de8183038c060425b8626096a268c31109a10eb61d687ec853b0c2414e46ab8ee60c843bf43ef87f61004376408b8116004c45d41c787de071a352c18f050a0f7a34ec6cd0de60b9437e44b1878a12c2179c3b505e5015e18680b300ad1a561a488a48d2307c41db84268d1b06744c04689876e1baa342c35311d219da206c3c3078a204a1ebc40d05850e860f88031063221ac0b54359867e25241ac8366831b0e9c1d0818d07ad12c625883d88cef069c0f381b4873b07cc18d839c8ce707dc0d688a28cdf024c2e84665866e2522050c0a1040d198e1dd8109092e11644f383528cc30a8c12382fa8cbb07c40f5866a8cb70f0c21b40a381460082197c151065d17a607c889088f704940fe8178847f08fc23d4549901e15222f3c15502e91786150839a8bab085448c45d384320ad20d4c1a90445174600880070151172e44281ca8b631f6c19087f480730f1401c454785b6151a0e2c3ef07ee071206fc0df017916be150829a8ae707c41de803106322612197c3ab065d15861f4833d042e229415a81011365157e0aa83a68ab7091c1d345018a020c5c18987cc8a4f197429387cc83870fd41f681c28aa3043c1334549923e24722a0c3d107ae09f41d34445888a03fa29fc34f072501a6034889a852f0d2c1b0406b80d60a5a0d5c8890175060e0c180c78356031c17582e50ab5001600280a6827f062409f81748a7b0c3c18985828a6f01dc1564531824e052a28ec217122a2292280c5d7061e17aa19cc313061e175219ac417066a0ce414c44ef843a24ea089c37f02250dc60f8831308e503ee1b880fb074101b61d98954803701b400d44e58c0e1bbc082865489c727b434e81030c7d13560e7850a85df073c28641b1836206cc4d1842681b70554464409981320bbc06d44bb83de175a02ec33f11c1008e02e8022894b0eb427744578fa224bc403444385be110a226c785125e1daa221c2e50f8d110600180ac8397103c0e5441f917a110c48943f1831e1352182c2a305f70c1411fc23f05fd0aee0f482fa84d308442a5413784d204dc15d43e385420f1e208809305850de618f890c84e70a8442f422d80260aba0c0c093015105a61ba83c508120a6209dc181003904e61f78168826709cc116412f825e04ec09c8133106104be1bc812f026a20f21bcc835026220ca0a4c12702910db618f8863090e0f8c20e436984222462191c103020a1be2181c44108ad0aee44c819684d304dc00c41bf876e0ecc33b41b9837e081a0d4c1a9002206e2133c3490a39095e1ec8209011d0916001814684630f1c191841c836f024c055416787ee0fc41604075878601d44894113851608441ec88ef1231018603081130b4d05161e288d711de25520a0c1270041044e2df85eb05d60b7c16985010ba6176c04088a680c3018408985870bd607442d7850102ce05040a2840502020df411881f3083e06dc2df4231820209140a081450b7e0df420281b704621072122c11d024e127c2f34231863600840bc80db0bb60c9c03385df0bce103c0e183f7060105161df83c50786179c2f48127081e0d341b6414182020dcc0a081450bce0e2c20785e50b7e08c41df83c30bd20d341d184bd06e203ec0bc810d031508c620281b7083e10740f9831b004205e40e180db0bb60fdc19383010bbd06de1d984d709b2125c214835704620f620a2c1450b62069c4998101036e135c22c81b500de02a42df80930a6d) (ReplayFast.packedGroup 6 0x168e0c18159002606021bac8c9131606244ab802081e303c4027816306ea1c9c0e8888b12da0b9429a4599809e159212fc28b04bd127624e86b48b2f130c16f84fe897f003c00584be81e3013c07885668b2b00c440f45678c220dd2145c28b08b61b1a090c3b5076e1a02078c12112c61a342a8819d01e1144e12585a689ff13fc0f781ed0b290486090816289ff19440f885a28243165c02785bd0ace09744e4812089fb13fc0f781ed09f913fe28981f109fd165e38a82e50e010c364e586d284bb130c172824b0b2e07b42d3424b83e2172211ec69d03de1662090c30b061a0fec265847d095a172c11e88f30bbe092c1068121032a097433a80310b7d177e39b82e50e19176e36582e50de1172e3cd872c861b1ce4172870e828b0c3416981448b33166434e45c983de19522dec16309b7087414b4385817606f20c2c18b030a081a0bec4db05ca0e1202fc17d00bd16de00785e68b630ebc16f867e89e30f1427840fb869a03ea21bc437122516b61da87ac8b3f0a3c3d445838b0e0b6c2c1451d8c5a0b6c31d4509876a189a25bc3fb096d131e263851c85af0b5c17482cf0a110b5e31a82d70a150b1e19b86450c720b1c319459d858e17722c9c3b7076a1a1a2c8c5f1062620322c7c3ab0d7514b62cd83130d450d7e145835e805b083c01642d5824a0b521d3c249074d10ae00585e683c310ac2964097812e0782281c3e10601090e28183130ae1063612182470319158e1e185788aab0edc1d986a686ab0d54132452586960b52226c3c50aed110e3ea85250e99084e226844308ad083e2aa820f0fa103c600180f0841f083c10987b48aab0844109879c83b71d3c0ed86968a73216c29c4541867e0c02258c80b06421fba180c3fd0fed0b560ab83a28383102425841bd83820c020d4c3b7076a0ecc34141a3834a2162044c7130cba16d2035c04900d5013e0d4816301120b5415081bd0569012602780490345054e43a8153113d14f61c8835c8a770a3c14586248a2314ec28882e50a1514ee17582e70c8914e63b2828d0f1514b62a2828d0a9510ae147828b0aad0b560ac870304cb099407582d4874715041d1429f833a25fa0cbc7f10faa0b243ca405b83d60a7a00cc05b02f6065c22a842b003106f6009801503790b5616a82e7059a158a16ac57105aa1f9a292c1510d1d0ec610e808511610c363cf830d0b910c661d887a7060e1eba185c31106160c642ef451d8c4a0c642c3450d80fe1472156c35107ce0ab2279c2e505a61f8a165c2cb0db20b3c36e42538786100a114c2a30452094a24ac5db061a1f5a1f5c52505b614aa1dec90f06c507961e181e487071a9445b435f851e1eb2070c34901c109ee0f6866284af07a424a41e58766095a0d8c401036106ae1c181aa82270ee4089413780b604da03ac3b300e9078e0f281e284b70ef412d41e583ca1644172868a84970e2c1af422f90922134117881c809b0c14125804d017609ea193c53b03a21aba14fc29f064e015a19cc3390b1e07a42ce42cb85b60b2c37140e392de0faa067c0e3019e0292278c5b1063e2502268c4d103de07b42bd44d18afa07c42f944c786260c442c0433983e207ac3264037867200dc3e34317862e14f4317435b842e0d6a1d8c30b06221fd21d7c3b10cda0ebc33d43b187620ef43b1423f854208fa261c64f0b2607b42cf4317862e0c3c2c3449583e207b42ce445380060532224c1cf0d9104a60c48128862b003418a42278692089a0dfc1bf0b460c4c36e435b86e60d6c1b143f986221124137418786e6045426141298252061c0b84337898e0cda1adc37306b60fcc4de42b183fe0ac2045c08b1165025e04b802087e3182c0e8850e87d727343f9427b84a609ec18243cf8dde073c31f43a18c6e073c37240b7854a02da1bec079014d020e04181ed03ce17d21b6c77b0f11020e2ff81e90be5011e023808286d706b40fb898b1192255c2e542ef85de074c38c850c85df0bbc296435385460fe219bc62b059e18ba158c091004109ae03f8219056d08b601d80d683f708b415841bf862e1ac20bac1ad03ee25644c54161877a0e820afc1a1040d0506080810b80de19da043c1ff0122050201bc339062e1792014c02906fa1c2a014c0370cb21c2c043810b0e1e057c014872e8217058439080370cb206fc385816302ea16b4327872f07f61a4413584cb01ee124c259847d03f6042439282a102160864157410b8d8e1afc22d810b0062134412783bf046e12f438641fb90f20d4c10683e90d5a1c9c39e81b482eb03d403e888b09e50586043887d002222320a2c7330b6e16f2040c71d0ead00de385840507f60ecc04080370e1e0f0c1f884cb066a1c22085c3fb0e021c24146831108d500de040870b0766021c085803707f60dac384872f08d6131419b85548217021c040870b07660fec3a08729099610a41b5870105e61c22040c08701021d040b040818216223424a808103f500de0aa83b3006e23c40ba870d031e04040a241618b5a07bc35640b587860bca01bc15509e200dc1e683cf02c202d4028436b877e0f141e1870d09e21c3a135c1f107d50596355831f064e1dd2043c7110e821c7c04381630dfe1c2c1fd85ad0d5a0ecc384872f08a6131426b816513921c1a0b2c48701660c7c1b6816504d614e44a483bf029e08dc387836b0e19)))) (q (q (q (ReplayFast.packedGroup 6 0x6840e78508810f137c26e80430a1d00c6014804f0acd00a620a8029009a013c018808105ca021c0f785c0810f013c36440818bca07bc37740298062013401487ad05ca1d7a014c04d0062021c1da8973009a00c4040808b059e0b943bb802904e60f8c093827f05622724198408b809a00c42e6808107f61e14169835f0e6a1f8445a812704e60f8c0c78147139209fc0914087809a00c40408973010e0b94167877711b61c2a043c9730f0a0b4c39a88db0fc100c620a80cf010e0b94018819d009a039c0144087810203c40438031033a033c045812d00c207bc02683fb077204ac266847308fe12cc073802908061bf412983bf046e12f439c40f1819e022c018819d12da039e0938244819f00c4026838d053d022e0188081009e01341fd89c30342033c17482e5011606541868249005212cc4c3849d08e5022e027830d010200c406782e505d2013402781a1080a022c0be88db0051022e297828d078a0a6418f808b0a51033e026804f0342270c36980cf06b2039434e83410786044c36340cf809e0fec266847f01e200bc4b14043878a093c49b894904da12da018c04f04ba00c4026808103a2033c17282cf008615140d4866d0e52058408485410ec1010e06782cf05ca00c40268081025a04ac073804302c306a41fd8029024e261c15881610ce2066e4e4825882c3109c2498109120e0c0410683e7117609642dd877302ca015c3a2404381ce01340d483fb025a04ac213849308e612cc067803105ca01340d4838d0336010c0b086b30cf1058608481b11186170a073c2af0101033e0188081019e039c043c715010e1e84169875c810f11ec13983e301260c6c10f827f0bd20aec02880870f5d033e096804d03520fec09584cd08e6109c23f84b30926058202fc3fb08e612cc266843b098a218c1e2824f0e2e033c49b8949096e095402f80c882c300c4096806103e204ac02681a90102092c0b0865f0cea049c4c382d30dfa0ac4349823705420bec12c416187f6042448381610ae60834108818f029e22ec01481df11921dfc12c874700b61dd2125c12d00c20e340cd804303621a7c0a1867483e3074428d8269120d00c6040804f04ba013c1868031009e270c02681a907f611cc25981f104930b94027845b02fa00a436d824f08f60f8c049818f0bb608942f481df00a107c617282e9032b013c2904031809e270c1fd804d0352133423f812d0da6018432a803101e31b4c3d2825e81cf07442ab4081810201341094081882a166409681f10766171c1fd84cb099a120c124842909360ecc0ca819d0b32060c2e3812d0472039c172815902c60204049847b03be093c2f4876d00a221a411283d681cf1da4214847d0936084407383690f960cf4078423985b608542ea806107ce14da0cac04f025a08e427f82db032908e62cc818304720926124879905ca1d5a124c2df05b61d7211cc3fb009a06a42e384cb093608e414a815903c6058c0498109120e17a410880430b7202042ca4239842a241c0f141f183de01844cd82e50b7106861d981a08387194c0f885a4831306242d441b1821200c441041a1876a1b520cdc02703420532067c3770361015e0f58056819b03340674195849601820aac1ef03ce15fa072c1550b6e10ac458819507ea039445041958abe09f4124418983de079c2d9412f83120e3c0974143878a100a09fc21d1175017e06e805e822301e408840f18806065405ec3bf09c1027e4b2836c813308e40e782d6812f0fcc2674091923605e2026c0f1012e0134048819d077a002410e839e8123025c02680f107aa060c0ac839f11a2080c0bc404d812e0a5c078804d033a0ef400780090b460b741e0813f072207dc0e1404d8882013407582a10355013614b8441012e03c404c81a103360b4414a83d111b6027c026832d017a0144158809101e6050c05540bd84560934141409f813e232204cc297017a013c12e8441012e063c078841500960c140be8363069202641b58145039e0ce41d7436388820e4410e8362860b024c18280e1120111060278597052e16c404b818f082a171c11d8339878612da04bc33907aa025a1f6c03b02ed0f56185835d843a0d52185c07d01ea1104417409786720fb419c8097055f07ec07541ab843a0aba04bc339052e03c402781df04ba025c05e830506ba072c14a83d103560cb40a2830b03e6081c12680f9028e0494028822b050506ae15181aa875f1dec321436b85460e12182c3e304b225f4182435d8672086e10e83bc817b086c17283ae812f077c0d6898b012e02f407e433981e2060c0ac809301c2169c1b042d1881e0b420e1c1c306b90b461c5812705a2089a16ec34909dd081610280ac85a3103c1c58127105a066c257822507a9095e19c825703de0b420e5c38b0291026620781ad03ee23244c5836b110a0b7404c81ca87db12fc0bb409783ee239c1f68411012d131e4e181cf098d09661508411012609620fdc2a103f513560e88600812f06b40fb88c9110a025c0a3c0a3028d0fb60fb88e707da14f21f5c093001202a20dcc1470372029214bc297043a16f218cc3fb080a237a185c40507f60c6446f41458616051218cc31909e21302051c0a3040d06ae0d581bc86330f1418c439f830616fc0ac42e3873e0b8c16d84d507d516fe07a81b68b7b0a5c07885a78012) (ReplayFast.packedGroup 6 0xa6030806900ce0584002841501ca19cc12b80290aca0ff42628487033e135c0e780830a3a06cc19d887906020aac19e83e70c6200c43174029800a03943398257012610442098161069e046c014841507fa0b0418d856f0982132c1df81f309360e644858565039e020c05185f900ee15ea051c1cf0106241c1ee82ab0c610286084809e80db042404c406780d200141a780610236019a030c3b300c21594002806900c201b40ac809100de19cc12b8423082a026408481e2812300940c0406d82b20146208809308f60b042f4832906560142030c069139201844c5806d000e019a030c005060601a44e483fd04ae0184048817c80c304b424580610d3219a402d8692812310540848091013f21e41cb8098812304b4048849500c20b4c366409186260c1c16785d880db255c05580cb015101a61d9806d01ea001420a8413061603940498673014e01bc03480910aca020e1a781cf01060264271810905b617e204cc3fd01cd024604881cf01e1024628e8307061218ba034c0f50126029c03785bf082202dc160831b065201a40f9842109ae159413d81e280d3081c034817880db0c2c0ac80250b7d017e1dd80e8802b0a844b54005809e017c0ce800505c607ec00a405f800a0284171805f00da02441f6405f800a017c05082e280bf01b4048805f0051024615089be80db001409b806d01320524003853080db001404f819d05c6001404f819d01220cfc0c78415078a01b42598497124a08341aa409f813e0014050834f02e204bc288831d05f1028604f8177026e114a04fc005021a004404c88a705c502461f881d3039e14ba00ac0eb000b0054002804381ea024c1be4015814600140a280e4800b010c00a80910052024c02f800501e608040cc81c5044a0f1a002c093000a06da048c66f002b028c072806704d6010c2078137082a00540b688c9138204ac1a6817f074d005600a80f900fe001c056401583be010c00a8101012100562e880a1002a0ada048c40f026e10540f981fd013e05fc02840438146010c0a6811d07da080c048411d829a010c0518029025207fc02f819911a604720a6c66f0087028c07288db0616010c033c26b0051010e02180f50629010e051810104d60d3c021817d032a073c0f780670b09028e09b819d014604340a4409f8826107c04f40a3814604dc337829e829700940a6411d8126223c0e3816708d20f1a051c13702b209ac0ce80a301b3145403e81f701b1028e46d8029020206740ca849f0a3204740f980a30295065627986c0802f043400b4129825205e200bc025002d04de09b853e82c30c5c0e781be826f0d3c09b838c828f17a40a382c282ab11ec04983e30bd2051e1128050807b03d401e414581ea01f41164137824e0434382413184f203ea095c029020205f40a2809f06760d640f782e5059e16ea089c2a300fe174a00bc03f00fe086400b40f1935612e436e40e7884e27a4180403d80f200f2072c337039e0b2a05ec1e708e502d60278163016a0c0c39340b5864e0b941748534810302cc14e40658546225c040827500ca0ae2045c131093d020610c888080bf00fc0bb403186f202f42514029809a00a402f803104460bbc0458081031207dc0d688a3016a073c16786e4816b18240f785888117017c02680290062173405a804d0446073c36a808b022502d602f804d005218fc172861e80bf00a40738031044602d402f80e5039e074c29185a103d61adc0fb81ad11460b3c36840e58c0607bc2c040b58062105411180e701ca073c0e980f1025604dc46480db016904de01880e701ca088c0e781d301e204ac172849c8257073c20a822306b2232406d814f0d3a196c1e184a9086e12cc09a806c81e3095c28984fd03ee06b445182cf0385039601884150446039c01480f109a20b6c09581ef02aa06bc2c180e5051a01d42c5412b84461344078857d0c0a07ac2ff88c901ca02d60a7869d0cb6257c05a40f18c0e07bc2c340e78062088c07881cf01ce0c32091c1cf0a41039e01480310446131c07380f1022710540e7804d07f60e4c14a828b116a04d441b40f1805200c411180f10256017a078c0290062088c26380e70226105416d82f903a20fec23982cf05ca12cc09180f10db6063c0ef819b0c35048e17285048227044c0ae802901ce00c411184c7082a0fec30381d1084e124c24082390c5e048c31a82d30c39048e1fd84730966109c23b850b082a01341f18393052a187410f853b0422100c11a88b5106e0f2409b411381ce00a40188223009a044c091812b85ca185a091c04d005200c411180e70226105426382e505f217dc1fd84cd08fe11cc2598427092603dc16d810907ba241c180820d067a0fa40da806f05e60efc15b83fb0b0618c412d89030ae5044e263841507f6138c2fd86250c0e161c213830110f215cc07b83e9041a08540a781b50c5e232403788bb0566184c31d805b0c6903c6172861881cf00c41118029009a022a02fc6d3039e1892021c08b098e10540ae805f0086073c1fd8473010e176a021c15d082a0fec23982e50085021e26b84b30cca093a021c4d70966188427484e70085017e26383fb010e026c02f81cf0de210141e28427019f0cfc249849912b6230a02fc6070b0e189402f8640810f0fec23984b309ae021c0e7893c810f181c0e880868117)) (q (ReplayFast.packedGroup 6 0xe540158177039200bc24780c8803b191431e8259091218e2001c005069e155400180490046030c00286f50dc20c3c32b800d0c1a006404d808b00660154339801c806704141fe819f099621e4227803280470014024834f0aaa0014006860d0032026c0ea846108ce022c219842d004501260018019000a012402c805503da19cc35182770d1d016600280f5001a02e41a785550136078c02c852701a6017c0c9806d07b612cc225827b00f605aa036c52705ee0efc1e1806d0faa0c3c406406d848e06141d2405f8c8a0c3c3194059833e030c1fe809909960c0443c844f06860d1419f805f006712cc22381930d120f7c0b58059006610c4222813c80bf075c27584ed0c66118c03984248093000c00c800500ca1404006809b00be23240a7804880cb248c4f2404981720d3c2aa804907fa0264265844f0d12163403b86328093012404c405f8a0202e41a7855507fa015404c80830676132c180844f067a0124344805f1256110a02fc501099610a42278689032602b2024c68f00ee166a001c005001a017c3068657020a1bd40c9834f0aaa046c00c809b03aa1184233808b086610b4011888b00fa20bc07a86e901a20c841c98003107220d406680490665008e32b81050dea064c1fe89c50b56248c1b88879116a21b4223802301fe04f2031c3931069017e002800d01720d3c08d801900be23240fb806d00ca20bc031851480db264c207838f07a2103441d406583ee01b41c7837500ca14e414a883680db06b4207834d06a605d202fc019011e01b40028055001a006404d8083012a02e40508055069e155408d839300bd028635c859103261142036c01900da023e03e882f01ea034400180a501820444458406d800a0154006834f0236025405c834f07260d3c2aa805f13ba173c151808e80bf01b402f806f041a22c4159832d034a20e204ac0b9069e15541fe852d013221e4037820d056622c4051408381720d3c2aa81d709d613b4322858d08c60c4c04c830100e20d0c1a2842480d30ecc1fe830110f60cec1f3820d0d3a22ec06d86ed0d7a015e18f80568033001400c800d0c1a032c29982e7019d018636f88b48033039400283810766041c0e680190aba01a4030851f01be150c0f380a880c30e041d9810703da025402f4019800a03940658381020e073404180df0a86079c13280610032154a030c3b300c221ea041c1cd000a147c1c081cd000a0284188824301061562050c1ed07660282072c00d000a144431140df9192036c0a785790ac610da00cc30706220a8400281cd020e090c2ac85690032034c0478578819f1b3c0e6855281971bd40e68570816f0734429851e815b053c13883da81570f0c21b408b87660e0420483c5019e12d41ed8135011502a643c809585560262010c1ff012a008200cc37f0031028e34d859b0cd6016c34b409d8dc219dc3a6400d813a00340c1409d801a07ec132409190160c443db408f92d619844ee4089854625aa042c3c50add020e10c8085056d01a62b8830f0ab9014e1fe8879084e06cc249848105590036006806900a501d625d86e080d3001403a804f00d101fe37986bd03de16d203ac67302b101a602e804f00ce079c37a82d90d9d019e3a982d90e91017637081e70e99015602a865703d21af202ac1ed03ce19aa029c005001a013c1a7805300aa0e342a4805d07661594048806f015a040408481e3033a052a02ec2f7007a140202ac05308f6024c208812710d20ac40a34053801a0562023c3c508d5009e1e283f8804b050c3d0401d8dea238c3704019851e01d200bc15d013604b4207812702620a5429c8027103220fc00c8842801b01fc0068005013604b40eb846108660c2c1a78017033a09ac0ef812d052a14e40518365024e261c0aa80bb04520cb40d2883f108605ec00e4017800a0d3c006858f013604b40eb846308f20c2c02780ab04a2229c00b8549071a0f44206822b109e02dc17688b101be0834047823d0b22017200bc8a7069e163c4c38089022627740d283fd024e229c2e9813900ce07cc1f2840b03b500360298017000a0d3c2aa8053114e026c09681d708ce10b4185804f00d215241c68047065a0694413808310720034012881c801b01540068822808f0a8c44b8247008e09d41314069914e103c0938987069a0e6c06582b101f602241b989dd034a0f3413c860f01f2009c0af81b9015201a2029c30b01560674002809b025a075c233842d069e0a5429c80530a920e3414f884507a6001c40d4053833a077c06d809b025a075c233842d081e049c0aa836b034a04c4196882500a6009c04e881881570a54002834f0a7222cc07280ab0a920e340d2832d10a9039604d812d03ae11842198365024e261c1588259034a0cb441f813b023e211c0c588408197049c4c382b106d5028e1e882950a920e3405140b7865a068a041c34f0a9204040d980830cad02b61fe84cb0936230c04c86fa81570fac159406982020ff415a85e106e6140c033405d87fa01a402e86a881530ff4265849b03e608341a883e109a5029e15181bc8147103429c885681070cb41a781a5071a20e408486f50df61b3c147816880d30ff402f805d0df5019e1fb899505e100c629c88b4800b00c400280c680c31cfc04c4031800a0aba014c52b03a6181a002c04f000a019c01483bb03c5) (ReplayFast.packedGroup 6 0x440184007802a001c151800107120a3c0d5801c802304b41c8850d0022139200dc001027e0062003c015025a006c0018259000200541c4828f003a04b400d8003034a0cb4003840f061605d405f8055003e10041f788150d7a02cc2d5401f87120b3434b83b70b3d001e1c88855052a04cc10b850d000e08ba00ec2330df2155442886a68037099400080150032006c1a482a10e35006e1478389025a0e4400d8593052a205c05b86fb0dda102418f801c803704b410b88af00220ef200cc6f9039a15d200ac0150032191430381d10a16006c16f862e8037006c181863480370b4c32240198032007c00d8023018e00b60288423007a0bd2011c0150032007c00d80230042236c1ae402380021bbc0e8856b0606008a00dc1590036007c01581150099006e00f80150035007e00a8001100e006400f8021005a105c28082f70a4e0a9401b831b008100de4058409003a0a14437402d805a00ac1d885ce805b0a844ee896b13d5007e00a80190002201c132815900560c2c2e74019802a000400c86450c7e181c0e8850b05a618d404982df0cde038431788a50099006600a8019003e00b401080370aca236c175852a806f007c016802103a2010c1d583b70d4200dc28d40438042010c0f181ed07f6060c23d80930ce6055c16f81f901c21f2426584ad065e0e8c11d40438042105446d856d0a3607b4019c3fb008e00ac0f0402d80021bbc0e8856b004b0c0c109401f82fa006c0128121076e007a012c02d03da0564010841507f611cc25982d3032a00ac012402d85a61a4a00dc00105a61f8200cc0150dea1a8c1db81ed0802000440380190d460edc27d84f9004211cc262880b0966135c253837b008e0f141ed8949126e0a441438191063607cc06e804508de07d40ec832f101a0d2c16a815302e50066000880702b2100400c87e705461004010880b08e6109c1bd80470442128407b85390ac20d9a00cc7e700420694205808510150056000801500320c1c18882e50c8e017c31e84910c51006617280150c1a006416c86328033000432385fd03da0edc200801b0c920d241668639084e03dc4808615005a1444001888b07c6096411f801912f900b645781410d29007e01581e2802b007c016804305ca0084188830f138a1b5c37080150065010e172830f06260c1c010803300861ffc2f783b10fa5010e20b828f06f610241e2801d07b20c6c2598459006a0a94020c2ff10ea0afa01ac311060e149c2f187ab115e085c04b806f06c2240408086770ea100ce188830f060e105c14780d5006600743ff809109221f4a019c1a506421e8c24887c0805b007c010802d00660edc172865680670b94192828f0df60f14204829906360c7c19086ed0dd20b1417385328043103c1c58349105a049c1b782810066183c0108226806704540e5402d85ca00b400f8033076e164c2d781e28067007c0168401051e0b64173803306f600d4235844d081a00de23d86730a4900d602a81ed0ce6147a019c57711b61f4a00dc28f003500b61728265005a0edc1668696805b10041478159059a0c2c3f78065003500ae08a86ea8047010c01b401f803e000401581270042008c0aa8001042500ae000802311b6084a011c97105ce15d200fc001059a0b943f5401d878a227200dc37b008d0066151834b0e3500361fb83848003013c0004005870e018a001c04b03bd0006000800d069e0e1a000c0010032000c00281450ac9001600280010dea0034306800301161bec20780190136075423184790766006c33988c901b605d4374814f0d3a0bb4205832106820f0c08c88fb04120eb200dc00500022714006860d07660ff403f801b0dc2007409a895d10f500764e280610de9006e0028001138a16ac37a807f001a183400183b307fa018409a80688003000c000801901ea006c46481f70a2a05bc03c80d680370ecc00c80030002051407a800d000a006c17b852700be0104463810700de007c18787530dee1a1422e834109360074406401f8e9a0274342845d0682126c3ea801d86ae083447b401b8032000c0008145000a006400d81e700ba0014033401b800a003407a801b020e0d3c43c809900de231c016401b87fa18cc30a81e7017a106c02984b308be083410a862907060504463400187660074002800300320034000867301b60b1c083801b03de01d42ce85ea8037140419d81968003001400e8019000217ac2eb82d90b890006002850107fa01fc265849b08e6135c04d800d069e008c176802b020e251c17e809910f2230c19e83e107ce0d0c1a2807700e21f3427a84f70faa0004212823108ea11c421c8241003e1f0400d8093072600b4123882a803f135c242832104de21c41df808d12160af4107801e8057001400680ee80470ff4266848d0996126c011810705fa02641f380770f9a1d3402b87c480471914319863d0102185200ec005000600641d9801d13ba044c2e7401d800a007404f81ef00fe232406d814f015617c200ec09b001a00141fe8107035e06cc0eb858d0996118c23284ad087e11e4217801d0c2a232406d814f0cb6192a00ec45507fa1334246841b08da10f426584ad08e612cc083864509da13ac0ae801d116a0f6c36d828905260f2421a803501da02c4062401d820e063c0ef801d05da008c32581e50949008e0c7810102ba))) (q (q (ReplayFast.packedGroup 5 0x19f436781ed000a188c08184010efa00043c8878b03260edc003847310da132c26b814f089e23243a4820b0f2a1b9c2834007800619f400286230d9e040c06780010f221e2c18783110ee21d941ad800c800b00440038005000619d436381ed076e07442a580210f0e101c00a88db078a00b41fd8319073a15ba00ac0210f0e19d40f6801502b200ac1858728802b0f142038675076e0fec2b7815913920592008c007000600043c240078022001c010800500060054174856511b6148200ac011000e0084002800303a2006c188830f003a00543b6401d91b600ac2a2401b87f6006c2a3867305b6078c0fc876d076e02f4043401b882a236c28b854f03da0edc0194011800e00140018010802b101420a83c50669004601083ff002a004433384c303da262c0fb83a90d861b2c05780390d8900561878311059e1d9c015875880230fec1678779076e11cc04340078002000c00286c903a2153416d876b06060b3c3bb400580061e2c00186cf0006001c01080030cfa07b40088007080210443c980050f2a00544c98748802b0d1c20483c503da0edc20081a7065e05440ee84ab095a132405780f709b200d4170841c800b19f41db81870696005418780050ee100563c98409078a15bc023831f0a7206343c1401180061b3c0088003080219f43be8021076e07b43c98731004e0c3c3b2802b0ee10046001800780021e42002c11509b5000e0008015025a00140e7800700521bbc001813f0ac9000e2b2800304b205f2003c2e5000b00541c48001000e106420b80050196201c37a86a30206064c00685010a4e034c07a875300da0f6c259844b08b205ac03d8676801b064c0068011082e106429c85cf07be20bc259802f089605aa008c9c10a1900364ee803d13d500160038417083200541c48001051e0c3c002800d0a020bdc293868f0dc2034c0c9810307be12cc2258689029e110c1a5855a801b00541c4828f000e0c4400682a30036000400284170022064c1ef84b30896116400e829b0dad00760c984170832040c344816b029e00bc464882f0b9e1ae410b810b0569004614d8686800b04b41c9811b0d4e0c8c0c9883700d60012006c3070bc627ac37681cd007a15a2003c015071200040038261001a201c37a86a3020607b40c983b710da11cc0a784b303760efc1e185071019003600a8007030600341db81e2801b09841c481e30b3e01540f686730dd20b243704007802a0e24003812d0196000440386f508021a8c0c981ed003a0a8c1db8003002222d418180fd0a7202240d6800c803b1a8c1db80030ff2096445a84c5034a1f9c1428539090e220c11b88608023) (ReplayFast.packedGroup 4 0x1a006c00b000225ca005c003000e0034346894b001611ec339815b001e099a005c94b0076043c38281250306252c346810f0822136c0ad821d02ea002c4584011807e252a006c00108ae001c00083030aea201c1738790800f05641328003000e043c286801106e6067402685390aa200343d186e90fce1fbc18883b50802011c0e081ef03e614542ee400d801a0046087829e801b154406a810f0a1a013429c829506e600341e583d1081a0a6419084b10456212c3c5400d869613ba003c15900060994003819d01b1001e000800700221faa003c265000606740ef8001001a17341198015081e049c4c381890176029c196840b01c6001c00b80fb077e15bc16785ac802b00042a480191392038c00a401990060b343c64015878a252426c8429002a1e1420187ac802b0bcc166875e801b05641358264800f0004003800d00231f841728776801b0b4c1678784800f1fac2f687550b1e016c3fe40058032191a001c00700060014006801b002a1c8c000801105b619bc02686eb054d006e0e984d4802b048c2824007800600140068623019e19cc3a4867d0d9e07b4081840100021e441db80070326132c4368429029e05443ca8507077e06ec1b982a8801b000c002800d0e4600340018005059e186c0e786c28023112430f400d8006)) (q (ReplayFast.packedGroup 2 0x405a40058002058a001c7110003013c0008007000600140048117077900260098117001e00241028176800b060c0018001000e045c10d400180160004109800700020c0c17780048017001c000800b079e0b3c1d0400b80021fac0008807059a1e42003c00b0006001c08780110099001e000800d004a) (ReplayFast.packedGroup 0 0xa07ec0008003000e1caa001c00110ba1cec1668002800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15923 : (runProg 6 (evenMask 217) (s15923,get4 s15923 0) p15923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h56 h63 h64 h66 h94 h96 h100 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s15923 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5833 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 Z1640 96),(R u62 (R u57 Z2972 57) 62),(R Z5076 u100 100)⟩,⟨Z482,(R u71 Z2022 71),Z3710,(R Z5261 u112 112)⟩,⟨Z864,(R (R Z2344 u110 110) u125 125),(R Z4744 u112 112),(R (R Z5443 u27 27) u100 100)⟩,⟨(R u7 Z1146 7),(R u56 Z2679 56),Z4910,(R Z5683 u100 100)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z6957,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1773,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5133 u100 100)⟩,⟨Z573,(R u121 Z2112 121),Z3786,(R Z5294 u112 112)⟩,⟨(R Z942 u27 27),(R u63 Z2407 63),(R Z4787 u100 100),(R Z5469 u27 27)⟩,⟨(R u96 Z1225 96),(R (R Z2766 u118 118) u125 125),Z4941,(R Z5718 u112 112)⟩⟩,⟨⟨⟨Z293,Z7679,Z293,Z293⟩,Z1897,Z3472,(R Z5173 u112 112)⟩,⟨(R (R Z651 u69 69) u73 73),(R Z2238 u108 108),Z3866,(R Z5353 u100 100)⟩,⟨Z1000,(R u57 Z2512 57),(R (R Z4811 u27 27) u124 124),(R (R Z5504 u27 27) u124 124)⟩,⟨(R Z1388 u92 92),(R u56 Z2826 56),(R Z4996 u100 100),(R Z5759 u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z1957,Z3581,(R Z5216 u27 27)⟩,⟨(R u71 Z736 71),(R u44 Z2257 44),Z4033,(R Z5380 u124 124)⟩,⟨Z1078,(R (R Z2611 u118 118) u122 122),(R Z4869 u112 112),(R Z5658 u100 100)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u57 Z2939 57),Z5032,(R Z5796 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z5843 u112 112),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u1 Z1666 1),(R u63 (R u57 Z3029 57) 63),Z5082⟩,⟨(R u66 Z486 66),(R u56 Z2038 56),Z3735,Z5268⟩,⟨Z882,(R u62 Z2354 62),Z4759,(R (R (R Z5447 u27 27) u100 100) u112 112)⟩,⟨(R u71 Z1167 71),(R u56 Z2685 56),Z4915,(R (R Z5689 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7172,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),Z3335,(R Z5146 u124 124)⟩,⟨(R (R Z596 u92 92) u108 108),(R u44 Z2149 44),Z3803,(R Z5305 u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),Z2438,Z4791,(R Z5475 u27 27)⟩,⟨(R u121 Z1265 121),(R Z2771 u125 125),Z4946,Z5728⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7815,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1919 u69 69) u97 97),Z3519,(R Z5185 u124 124)⟩,⟨Z678,(R u44 Z2244 44),Z3875,(R Z5357 u100 100)⟩,⟨(R Z1018 u92 92),(R u121 Z2535 121),(R Z4840 u100 100),(R (R Z5530 u100 100) u124 124)⟩,⟨(R Z1392 u92 92),(R u63 (R u56 Z2834 56) 63),Z5003,(R Z5769 u112 112)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1976 u110 110) u118 118),Z3589,(R Z5228 u112 112)⟩,⟨(R u71 Z751 71),(R u44 Z2261 44),(R Z4143 u100 100),(R Z5388 u124 124)⟩,⟨Z1101,Z2635,(R Z4881 u124 124),(R (R Z5665 u100 100) u112 112)⟩,⟨(R u62 Z1509 62),(R u57 Z2946 57),(R Z5038 u112 112),Z5803⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z5858 u124 124),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1724,(R u121 Z3060 121),(R (R Z5095 u27 27) u112 112)⟩,⟨Z525,(R u56 Z2049 56),Z3759,Z5277⟩,⟨(R u66 Z904 66),(R u62 Z2362 62),(R Z4766 u124 124),(R (R (R Z5452 u27 27) u100 100) u124 124)⟩,⟨(R u56 Z1186 56),(R (R (R Z2717 u100 100) u120 120) u124 124),Z4923,(R (R Z5696 u100 100) u124 124)⟩⟩,⟨⟨⟨Z267,Z7490,Z267,Z267⟩,(R u44 Z1829 44),Z3375,Z5153⟩,⟨Z602,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3826,(R Z5321 u27 27)⟩,⟨(R u28 Z975 28),(R (R Z2451 u112 112) u127 127),Z4795,(R Z5484 u27 27)⟩,⟨(R u28 Z1300 28),(R u62 Z2781 62),(R Z4972 u112 112),(R Z5734 u112 112)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7834,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1924,Z3534,Z5198⟩,⟨(R (R Z701 u94 94) u110 110),(R u44 Z2249 44),Z3879,Z5364⟩,⟨Z1032,Z2581,(R Z4845 u100 100),(R Z5564 u124 124)⟩,⟨(R u28 Z1410 28),(R (R Z2872 u120 120) u127 127),Z5013,(R Z5777 u124 124)⟩⟩,⟨⟨Z446,(R u71 Z2007 71),Z3613,(R Z5249 u100 100)⟩,⟨(R Z783 u32 32),Z2299,(R (R Z4363 u27 27) u124 124),(R Z5398 u112 112)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2665,(R (R Z4887 u112 112) u124 124),(R (R Z5670 u100 100) u124 124)⟩,⟨(R u62 Z1520 62),(R u121 Z2957 121),(R Z5052 u124 124),(R Z5812 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u66 Z1756 66),(R u62 Z3193 62),(R Z5128 u100 100)⟩,⟨(R (R Z545 u67 67) u73 73),(R (R (R Z2082 u100 100) u112 112) u120 120),Z3778,(R Z5285 u112 112)⟩,⟨(R u66 Z910 66),(R u62 Z2368 62),Z4776,(R Z5464 u27 27)⟩,⟨(R u96 Z1210 96),(R Z2740 u61 61),Z4933,(R Z5710 u112 112)⟩⟩,⟨⟨⟨Z288,Z7564,Z288,Z288⟩,Z1873,Z3424,(R Z5163 u124 124)⟩,⟨Z635,Z2189,Z3830,(R Z5333 u112 112)⟩,⟨(R u28 Z985 28),(R u44 Z2465 44),(R Z4805 u27 27),(R (R Z5490 u27 27) u112 112)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u62 Z2789 62),(R Z4992 u100 100),(R Z5748 u124 124)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7852,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1945,Z3564,(R (R Z5210 u27 27) u100 100)⟩,⟨(R u7 Z713 7),(R u44 Z2253 44),Z3884,Z5373⟩,⟨(R (R Z1072 u69 69) u81 81),Z2589,(R Z4857 u124 124),(R Z5654 u100 100)⟩,⟨Z1447,(R (R u56 Z2899 56) u64 64),Z5021,Z5790⟩⟩,⟨⟨(R u66 Z477 66),(R u71 Z2016 71),Z3663,(R Z5253 u100 100)⟩,⟨(R u96 Z801 96),(R Z2319 u61 61),(R (R Z4665 u112 112) u124 124),(R Z5406 u124 124)⟩,⟨(R u7 Z1132 7),(R u56 Z2671 56),(R Z4899 u124 124),(R Z5675 u100 100)⟩,⟨(R u96 Z1581 96),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5063,(R (R Z5821 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z5838 u112 112),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R u128 (R u96 Z1641 96) 128),Z3018,Z5077⟩,⟨(R u66 Z483 66),Z2024,Z3713,Z5262⟩,⟨Z875,(R (R Z2345 u110 110) u125 125),(R Z4749 u124 124),(R (R Z5444 u27 27) u100 100)⟩,⟨(R u7 Z1149 7),Z2680,Z4911,(R (R Z5685 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z7034,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1788,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5136 u100 100) u124 124)⟩,⟨Z577,(R u121 Z2115 121),Z3787,(R (R Z5296 u112 112) u124 124)⟩,⟨(R Z943 u27 27),(R u63 Z2409 63),Z4788,(R (R Z5471 u27 27) u124 124)⟩,⟨(R Z1231 u120 120),(R (R Z2767 u118 118) u125 125),Z4942,(R Z5723 u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7724,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1899,Z3498,(R Z5174 u112 112)⟩,⟨Z652,(R Z2239 u108 108),Z3868,(R Z5354 u100 100)⟩,⟨Z1002,(R u57 Z2515 57),(R Z4824 u124 124),(R Z5522 u100 100)⟩,⟨(R Z1389 u92 92),(R u63 (R u56 Z2827 56) 63),(R Z4997 u100 100),(R Z5761 u112 112)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1971 u110 110) u118 118),Z3582,(R Z5218 u27 27)⟩,⟨(R u71 Z742 71),(R u44 Z2258 44),(R Z4093 u112 112),(R Z5383 u112 112)⟩,⟨Z1081,(R (R Z2612 u118 118) u122 122),(R Z4874 u124 124),(R Z5659 u100 100)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u57 Z2940 57),(R Z5034 u124 124),(R Z5797 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z5845 u112 112) u124 124),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u1 Z1672 1),(R u63 (R u57 Z3030 57) 63),Z5083⟩,⟨(R Z489 u73 73),(R u56 Z2042 56),Z3738,(R Z5270 u112 112)⟩,⟨Z901,(R u62 Z2356 62),(R Z4761 u112 112),(R (R Z5448 u27 27) u100 100)⟩,⟨(R u71 Z1169 71),Z2696,Z4917,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7281,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),Z3353,Z5148⟩,⟨(R (R Z597 u92 92) u108 108),(R u44 Z2151 44),Z3805,(R Z5308 u124 124)⟩,⟨(R (R Z969 u67 67) u81 81),Z2440,(R Z4792 u112 112),(R (R Z5479 u27 27) u124 124)⟩,⟨(R u121 Z1268 121),(R u62 (R u56 Z2774 56) 62),(R Z4950 u124 124),(R Z5730 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7826,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1920 u69 69) u97 97),Z3528,(R Z5188 u124 124)⟩,⟨Z679,(R u44 Z2245 44),Z3876,(R Z5358 u100 100)⟩,⟨(R Z1021 u92 92),(R u121 Z2538 121),(R (R Z4842 u100 100) u112 112),(R Z5544 u112 112)⟩,⟨Z1393,(R u63 Z2836 63),(R Z5005 u112 112),(R Z5770 u112 112)⟩⟩,⟨⟨(R u71 Z370 71),(R u7 Z1981 7),Z3594,(R Z5233 u124 124)⟩,⟨Z758,(R u44 Z2262 44),(R Z4181 u124 124),(R Z5390 u112 112)⟩,⟨Z1102,Z2660,(R Z4883 u112 112),(R Z5666 u100 100)⟩,⟨(R u62 Z1510 62),(R u57 Z2947 57),(R (R Z5040 u112 112) u124 124),(R Z5805 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z5864 u124 124),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1726,(R u44 (R u28 Z3081 28) 44),(R Z5108 u112 112)⟩,⟨Z529,(R u56 Z2050 56),Z3763,(R Z5278 u112 112)⟩,⟨Z905,(R u62 Z2364 62),Z4768,(R Z5454 u27 27)⟩,⟨(R u56 Z1195 56),(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z4925 u100 100),(R (R Z5700 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z269 u2 2),Z7499,(R Z269 u2 2),(R Z269 u2 2)⟩,Z1831,Z3382,(R Z5155 u124 124)⟩,⟨Z609,(R (R Z2186 u108 108) u122 122),Z3827,(R (R Z5325 u27 27) u124 124)⟩,⟨(R u28 Z979 28),(R (R Z2452 u112 112) u127 127),(R Z4797 u124 124),(R (R Z5486 u27 27) u124 124)⟩,⟨(R u28 Z1302 28),(R u62 (R u56 Z2783 56) 62),Z4973,(R (R Z5736 u112 112) u124 124)⟩⟩,⟨⟨⟨Z334,Z7841,Z334,Z334⟩,Z1925,Z3545,Z5199⟩,⟨(R (R Z702 u94 94) u110 110),(R u44 Z2250 44),Z3880,(R Z5366 u112 112)⟩,⟨Z1046,Z2582,(R (R Z4847 u100 100) u124 124),(R (R Z5570 u112 112) u124 124)⟩,⟨(R u28 Z1414 28),(R (R Z2873 u120 120) u127 127),(R Z5014 u112 112),(R Z5781 u124 124)⟩⟩,⟨⟨Z450,(R u71 Z2010 71),Z3620,(R Z5250 u100 100)⟩,⟨(R u96 Z790 96),Z2304,(R Z4481 u100 100),(R Z5399 u112 112)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2666,Z4890,(R Z5672 u100 100)⟩,⟨Z1553,(R u121 Z2961 121),Z5057,(R Z5817 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u66 Z1757 66),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5129 u100 100)⟩,⟨Z546,Z2083,Z3780,(R Z5290 u124 124)⟩,⟨(R Z912 u81 81),Z2401,(R Z4777 u112 112),(R Z5465 u27 27)⟩,⟨(R u96 Z1213 96),(R Z2741 u61 61),(R Z4935 u124 124),Z5713⟩⟩,⟨⟨⟨(R u66 Z290 66),Z7566,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1874,Z3456,(R Z5165 u112 112)⟩,⟨(R (R Z646 u69 69) u73 73),(R u44 Z2194 44),Z3832,Z5334⟩,⟨(R u28 Z988 28),(R Z2478 u64 64),(R (R Z4806 u27 27) u112 112),(R (R (R Z5492 u27 27) u112 112) u124 124)⟩,⟨(R (R Z1339 u94 94) u122 122),(R u62 Z2790 62),(R Z4993 u100 100),Z5753⟩⟩,⟨⟨(R u7 Z340 7),Z1948,Z3566,(R Z5212 u27 27)⟩,⟨(R u7 Z722 7),(R u44 Z2254 44),Z3885,Z5374⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2607 u118 118) u122 122),(R Z4861 u112 112),(R Z5655 u100 100)⟩,⟨(R Z1469 u61 61),(R (R u56 Z2900 56) u64 64),(R Z5022 u112 112),Z5791⟩⟩,⟨⟨Z478,(R u71 Z2018 71),Z3670,(R Z5254 u100 100)⟩,⟨(R Z806 u112 112),(R Z2320 u61 61),(R (R Z4667 u112 112) u124 124),(R Z5410 u124 124)⟩,⟨(R u7 Z1135 7),(R u56 Z2672 56),Z4904,(R Z5676 u100 100)⟩,⟨(R u96 Z1582 96),(R u62 (R u57 Z2966 57) 62),(R Z5066 u112 112),Z5824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z5839 u112 112),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u128 (R u96 Z1652 96) 128),(R u63 (R u57 Z3019 57) 63),Z5078⟩,⟨(R u66 Z484 66),Z2030,Z3718,Z5264⟩,⟨Z877,(R (R Z2346 u110 110) u125 125),(R Z4756 u100 100),(R (R Z5445 u27 27) u100 100)⟩,⟨(R u71 Z1158 71),(R u56 Z2683 56),Z4912,(R (R Z5687 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z7164,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1808,Z3319,(R Z5141 u112 112)⟩,⟨(R Z593 u92 92),(R u121 Z2121 121),Z3789,Z5299⟩,⟨Z948,(R u63 Z2411 63),Z4789,(R Z5473 u27 27)⟩,⟨Z1235,(R (R Z2769 u118 118) u125 125),Z4943,(R Z5725 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7725,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1900,Z3501,(R (R Z5176 u112 112) u124 124)⟩,⟨Z676,Z2241,Z3873,(R Z5355 u100 100)⟩,⟨Z1012,(R u57 Z2516 57),(R Z4838 u100 100),(R Z5523 u100 100)⟩,⟨(R Z1390 u92 92),(R u63 (R u56 Z2830 56) 63),(R (R Z5000 u100 100) u124 124),(R Z5766 u124 124)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1974 u110 110) u118 118),Z3583,(R (R Z5220 u27 27) u124 124)⟩,⟨(R u71 Z745 71),(R u44 Z2259 44),(R Z4095 u112 112),Z5384⟩,⟨Z1087,Z2613,(R Z4876 u112 112),(R (R Z5661 u100 100) u124 124)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u57 Z2941 57),(R Z5036 u112 112),(R Z5798 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z5848 u112 112) u124 124),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1712,(R u121 Z3058 121),(R Z5086 u124 124)⟩,⟨(R Z514 u27 27),(R u56 Z2044 56),Z3739,Z5273⟩,⟨(R u66 Z902 66),(R u62 Z2358 62),Z4762,(R (R Z5449 u27 27) u100 100)⟩,⟨(R u71 Z1171 71),(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4919 u124 124),(R Z5693 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7387,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1816 u67 67) u100 100),Z3355,Z5149⟩,⟨(R (R Z598 u92 92) u108 108),Z2161,Z3806,(R (R Z5315 u27 27) u100 100)⟩,⟨Z970,(R (R Z2448 u112 112) u127 127),Z4793,(R (R Z5481 u27 27) u112 112)⟩,⟨(R u121 Z1274 121),(R u62 Z2777 62),(R (R Z4954 u27 27) u100 100),(R Z5732 u112 112)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7830,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1922 u69 69) u97 97),Z3530,Z5194⟩,⟨Z680,(R u44 Z2247 44),Z3877,(R Z5359 u100 100)⟩,⟨(R Z1022 u92 92),(R u121 Z2544 121),(R Z4843 u100 100),(R Z5549 u124 124)⟩,⟨(R u28 Z1408 28),Z2863,Z5006,(R (R Z5772 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R u7 Z1986 7),Z3596,(R Z5247 u100 100)⟩,⟨Z762,Z2295,(R Z4183 u124 124),(R Z5395 u124 124)⟩,⟨Z1103,Z2661,(R Z4884 u112 112),(R Z5667 u100 100)⟩,⟨(R u62 Z1518 62),(R u121 Z2955 121),(R Z5045 u124 124),Z5807⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z6281,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1729,(R u44 (R u28 Z3091 28) 44),(R Z5113 u124 124)⟩,⟨Z538,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3775,Z5281⟩,⟨(R u66 Z906 66),(R u62 Z2365 62),(R Z4769 u27 27),(R (R Z5457 u27 27) u112 112)⟩,⟨(R u56 Z1198 56),Z2719,Z4927,(R (R Z5703 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z7520,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1841,Z3385,(R Z5158 u112 112)⟩,⟨Z628,(R (R Z2187 u110 110) u122 122),Z3828,(R Z5328 u100 100)⟩,⟨(R u28 Z981 28),(R u44 Z2455 44),(R (R Z4801 u27 27) u100 100),(R (R Z5488 u27 27) u112 112)⟩,⟨Z1313,(R u62 (R u56 Z2786 56) 62),(R Z4977 u124 124),(R Z5741 u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7846,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1937,Z3547,(R Z5201 u112 112)⟩,⟨(R (R Z703 u94 94) u110 110),(R u44 Z2251 44),Z3881,Z5367⟩,⟨Z1058,Z2585,Z4851,(R Z5575 u124 124)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R Z2875 u120 120) u127 127),Z5015,(R Z5784 u124 124)⟩⟩,⟨⟨Z456,(R u71 Z2012 71),Z3651,(R (R Z5251 u100 100) u112 112)⟩,⟨(R u96 Z796 96),(R Z2316 u61 61),(R Z4581 u124 124),(R (R Z5401 u112 112) u124 124)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u56 Z2667 56),(R Z4892 u124 124),(R (R Z5673 u100 100) u112 112)⟩,⟨(R (R Z1574 u27 27) u32 32),(R u121 Z2962 121),Z5059,(R Z5818 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u66 Z1758 66),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5131 u100 100) u112 112)⟩,⟨(R u44 Z561 44),(R u57 Z2089 57),Z3783,(R Z5292 u112 112)⟩,⟨Z917,Z2402,Z4780,(R (R Z5466 u27 27) u112 112)⟩,⟨(R u96 Z1219 96),(R Z2743 u61 61),Z4938,(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z7586,(R u66 Z291 66),(R u66 Z291 66)⟩,Z1879,Z3458,(R Z5170 u124 124)⟩,⟨(R (R Z647 u69 69) u73 73),Z2215,Z3854,(R Z5338 u124 124)⟩,⟨Z993,Z2507,(R Z4807 u27 27),(R Z5495 u27 27)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u62 Z2792 62),(R Z4994 u100 100),(R Z5754 u112 112)⟩⟩,⟨⟨(R u7 Z341 7),Z1949,Z3568,(R Z5214 u27 27)⟩,⟨(R u7 Z725 7),(R u44 Z2255 44),Z3977,(R Z5375 u112 112)⟩,⟨Z1076,(R (R Z2608 u118 118) u122 122),(R Z4866 u124 124),(R (R Z5656 u100 100) u112 112)⟩,⟨(R Z1472 u61 61),(R (R u56 Z2902 56) u64 64),(R Z5027 u124 124),Z5792⟩⟩,⟨⟨Z479,(R u71 Z2019 71),Z3675,(R (R Z5256 u100 100) u124 124)⟩,⟨(R u1 Z817 1),Z2336,Z4734,(R Z5413 u124 124)⟩,⟨(R u7 Z1137 7),(R u56 Z2677 56),Z4905,(R (R Z5678 u100 100) u124 124)⟩,⟨(R u96 Z1584 96),(R u62 (R u57 Z2970 57) 62),(R Z5071 u124 124),(R Z5826 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z5841 u112 112) u124 124),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u57 Z3020 57),(R Z5081 u112 112)⟩,⟨Z485,(R u56 Z2036 56),Z3733,(R Z5266 u124 124)⟩,⟨Z879,(R u62 Z2351 62),Z4758,(R (R Z5446 u27 27) u100 100)⟩,⟨(R u71 Z1161 71),(R u56 Z2684 56),(R Z4914 u112 112),(R (R Z5688 u100 100) u112 112)⟩⟩,⟨⟨⟨Z184,Z7170,Z184,Z184⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z3327,Z5142⟩,⟨(R (R Z595 u92 92) u108 108),(R u44 Z2147 44),Z3801,(R Z5301 u124 124)⟩,⟨Z952,(R u63 Z2413 63),Z4790,(R (R Z5474 u27 27) u112 112)⟩,⟨(R u57 Z1242 57),(R (R Z2770 u118 118) u125 125),(R Z4945 u112 112),Z5727⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7788,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1905,Z3509,(R Z5181 u124 124)⟩,⟨Z677,(R u44 Z2243 44),Z3874,(R (R Z5356 u100 100) u112 112)⟩,⟨(R Z1017 u92 92),(R u57 Z2518 57),(R Z4839 u100 100),(R (R Z5525 u100 100) u112 112)⟩,⟨(R Z1391 u92 92),(R u63 (R u56 Z2833 56) 63),Z5002,(R Z5768 u112 112)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1975 u110 110) u118 118),Z3585,(R Z5223 u100 100)⟩,⟨(R u71 Z746 71),(R u44 Z2260 44),(R Z4141 u100 100),Z5386⟩,⟨Z1098,Z2634,Z4879,(R Z5663 u100 100)⟩,⟨(R u62 Z1507 62),(R u57 Z2945 57),(R Z5037 u112 112),(R (R Z5800 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5855 u124 124),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1723,(R u121 Z3059 121),(R (R Z5090 u27 27) u100 100)⟩,⟨(R Z517 u27 27),(R u56 Z2047 56),Z3756,(R Z5275 u124 124)⟩,⟨Z903,(R u62 Z2360 62),Z4763,(R (R Z5450 u27 27) u100 100)⟩,⟨Z1182,(R (R Z2714 u120 120) u124 124),Z4921,(R Z5694 u100 100)⟩⟩,⟨⟨⟨Z247,Z7396,Z247,Z247⟩,Z1822,Z3373,(R Z5150 u112 112)⟩,⟨Z599,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3823,(R (R Z5320 u27 27) u112 112)⟩,⟨(R u28 Z972 28),(R (R Z2450 u112 112) u127 127),Z4794,(R Z5482 u27 27)⟩,⟨(R u28 Z1299 28),(R u62 Z2780 62),(R (R Z4959 u27 27) u112 112),(R Z5733 u112 112)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7832,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1923 u69 69) u97 97),Z3531,(R Z5196 u100 100)⟩,⟨Z683,(R u44 Z2248 44),Z3878,(R (R Z5361 u100 100) u124 124)⟩,⟨Z1023,Z2560,(R Z4844 u100 100),(R Z5557 u124 124)⟩,⟨(R u28 Z1409 28),Z2864,(R Z5010 u124 124),Z5775⟩⟩,⟨⟨Z440,(R u7 Z1990 7),Z3611,(R Z5248 u100 100)⟩,⟨(R Z779 u32 32),Z2297,(R (R Z4361 u27 27) u124 124),(R Z5397 u112 112)⟩,⟨Z1105,Z2663,(R Z4885 u112 112),(R Z5668 u100 100)⟩,⟨(R u62 Z1519 62),(R u121 Z2956 121),(R Z5049 u124 124),(R Z5809 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z6681,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1755,(R u62 Z3191 62),(R Z5127 u100 100)⟩,⟨(R (R Z541 u67 67) u73 73),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3776,(R Z5283 u124 124)⟩,⟨(R u66 Z909 66),(R u62 Z2367 62),(R Z4772 u100 100),(R (R Z5462 u27 27) u124 124)⟩,⟨(R Z1203 u32 32),Z2735,(R Z4930 u112 112),Z5709⟩⟩,⟨⟨⟨Z287,Z7559,Z287,Z287⟩,Z1871,Z3388,Z5159⟩,⟨Z629,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3829,Z5329⟩,⟨Z982,(R u44 Z2459 44),(R Z4803 u27 27),(R (R Z5489 u27 27) u112 112)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u62 (R u56 Z2787 56) 62),(R Z4991 u100 100),(R Z5745 u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7848,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1942,Z3548,(R Z5206 u124 124)⟩,⟨(R (R Z704 u94 94) u110 110),(R u44 Z2252 44),Z3882,(R Z5371 u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2586,(R Z4852 u112 112),(R Z5653 u100 100)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R Z2876 u120 120) u127 127),(R Z5019 u124 124),(R Z5789 u112 112)⟩⟩,⟨⟨Z459,(R u71 Z2013 71),Z3654,(R Z5252 u100 100)⟩,⟨(R u96 Z798 96),(R Z2318 u61 61),(R Z4583 u124 124),Z5404⟩,⟨(R (R Z1128 u94 94) u118 118),Z2668,(R Z4896 u124 124),(R Z5674 u100 100)⟩,⟨(R u96 Z1580 96),(R u121 Z2963 121),(R Z5061 u100 100),(R Z5819 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1765,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5132 u100 100)⟩,⟨(R u44 (R u28 Z565 28) 44),(R u57 Z2095 57),Z3784,(R Z5293 u112 112)⟩,⟨(R Z938 u27 27),(R u63 Z2404 63),(R Z4782 u124 124),(R Z5467 u27 27)⟩,⟨(R u96 Z1222 96),(R Z2744 u61 61),(R Z4940 u100 100),Z5717⟩⟩,⟨⟨⟨(R u66 Z292 66),Z7624,(R u66 Z292 66),(R u66 Z292 66)⟩,Z1893,Z3469,(R Z5172 u112 112)⟩,⟨(R Z649 u69 69),(R Z2236 u108 108),Z3861,(R Z5352 u100 100)⟩,⟨Z997,(R u57 Z2509 57),(R Z4809 u27 27),(R (R Z5497 u27 27) u124 124)⟩,⟨Z1384,Z2825,(R (R Z4995 u100 100) u112 112),Z5755⟩⟩,⟨⟨(R u7 Z342 7),Z1950,Z3570,(R (R Z5215 u27 27) u112 112)⟩,⟨(R u71 Z733 71),(R u44 Z2256 44),Z3979,Z5378⟩,⟨Z1077,(R Z2610 u122 122),Z4868,(R Z5657 u100 100)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R u56 Z2904 56) u64 64),(R Z5029 u112 112),(R Z5794 u124 124)⟩⟩,⟨⟨(R u66 Z481 66),(R u71 Z2021 71),Z3677,Z5258⟩,⟨(R u1 Z823 1),(R (R Z2342 u110 110) u125 125),Z4735,(R (R Z5419 u27 27) u100 100)⟩,⟨(R u7 Z1141 7),(R u56 Z2678 56),Z4907,(R (R Z5680 u100 100) u112 112)⟩,⟨(R u96 Z1585 96),(R u62 (R u57 Z2971 57) 62),Z5074,(R Z5830 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15923 ok15923)
