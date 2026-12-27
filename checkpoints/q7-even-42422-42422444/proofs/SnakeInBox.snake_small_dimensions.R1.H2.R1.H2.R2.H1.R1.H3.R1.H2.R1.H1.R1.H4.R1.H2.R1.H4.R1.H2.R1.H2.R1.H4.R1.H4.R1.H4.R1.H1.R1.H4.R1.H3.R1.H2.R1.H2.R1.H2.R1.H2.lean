import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s28083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035927978913873974) (lf 57349) (lf 57349)) (node (lf 12416589991) (lf 136347495825460) (lf 12416589991) (lf 12416589991)) (node (lf 16040730831) (lf 7453340364479616499720) (lf 16040730831) (lf 16040730831)) (node (lf 991329) (lf 1071967769371164704) (lf 991329) (lf 991329))) (node (node (lf 1138699) (lf 1053962168901124186) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 123152819290170) (lf 1450033) (lf 1450033)) (node (lf 15101255893) (lf 7453250294686092181516) (lf 15101255893) (lf 15101255893)) (node (lf 3522861) (lf 936849883871707192) (lf 3522861) (lf 3522861))) (node (node (lf 1812111379) (lf 1008918473160097820) (lf 1812111379) (lf 1812111379)) (node (lf 12819292335) (lf 1008922872280514644) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616135) (lf 7453277320681902964756) (lf 61029942616135) (lf 61029942616135)) (lf 3408215)) (node (node (lf 1279039888305635348) (lf 1117015860944044076) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035945575395639430) (lf 6493920521460625080328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110620845065368920025317422) (lf 7674728322658879438870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9328721948))) (node (node (node (lf 1597573) (lf 119856096297018) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 918834387058524214) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 101553901283135817486237712) (lf 5534689831825006821388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227913) (lf 7453250308979743342630) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017453136398098442) (lf 1117018061242564708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387139475112869908) (lf 1035944469373550664) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 675621310113693716) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522871)) (node (node (lf 5704687637) (lf 126451354222620) (lf 5704687637) (lf 5704687637)) (node (lf 13624713411) (lf 9150611998930776129622) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 8560181044298291658772) (lf 131407143526567) (lf 131407143526567)) (lf 3391845)) (node (node (lf 12819095703) (lf 117653516009524) (lf 12819095703) (lf 12819095703)) (node (lf 12101532530700077006856) (lf 7010438362724686807048) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129454063665) (lf 855768595756744730) (lf 62129454063665) (lf 62129454063665)) (lf 136347495137291))) (node (node (node (lf 1409392645) (lf 126452897726536) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 8412724203990356328502) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 5682272791614206427148) (lf 14430150867) (lf 14430150867)) (node (lf 3293463) (lf 8560081977201117233194) (lf 3293463) (lf 3293463))) (node (node (lf 1302673) (lf 123151745122332) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 1053965465221333064) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338081) (lf 6272586620770541846548) (lf 6510338081) (lf 6510338081)) (lf 3342661)) (node (node (lf 963857191810515078) (lf 1035927976698888236) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55530505150469) (lf 8486529217773582450784) (lf 55530505150469) (lf 55530505150469)) (node (lf 66528037642343) (lf 765694402843901974) (lf 66528037642343) (lf 66528037642343)) (lf 3260783)) (node (node (lf 15235063971) (lf 1008918473160097844) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 792708304429383688) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 8560054946807259938842) (lf 2023543) (lf 2023543)) (lf 136347495268363))) (node (node (node (lf 7231862348606289805445) (lf 116557293158484) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 119852807815226) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 7305604284502109274124) (lf 14295916693) (lf 14295916693)) (node (lf 3277089) (lf 7453340386469849055280) (lf 3277089) (lf 3277089))) (node (node (lf 3288473613) (lf 1026920777309929500) (lf 3288473613) (lf 3288473613)) (node (lf 8120639543) (lf 9150566957436944203852) (lf 8120639543) (lf 8120639543)) (node (lf 1876069) (lf 891794094777696276) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 1261038684136980488) (lf 981901273039798316) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 1026937276964839556) (lf 1117021358502314090) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545429098538) (lf 8560036930209727168534) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3449251)) (node (node (lf 56628540137507) (lf 1008926169741606964) (lf 56628540137507) (lf 56628540137507)) (node (lf 114362968260748) (lf 7674593206973476683784) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577650871) (lf 936842186350477344) (lf 16577650871) (lf 16577650871)) (lf 9329049652)))) (node (node (node (node (lf 548869) (lf 100063074762763) (lf 548869) (lf 548869)) (node (lf 15637880999) (lf 100063074795574) (lf 15637880999) (lf 15637880999)) (node (lf 1712209) (lf 8560172030501967134728) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 6789167521225479897124) (lf 3195139) (lf 3195139))) (node (node (lf 614411) (lf 1026943869403299936) (lf 614411) (lf 614411)) (node (lf 1369155862660497424) (lf 126451354222650) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15034138836) (lf 8560081960708442816524) (lf 15034138836) (lf 15034138836)) (node (lf 3309873) (lf 7674755366246876266558) (lf 3309873) (lf 3309873))) (node (node (lf 10403094675) (lf 116555749425180) (lf 10403094675) (lf 10403094675)) (node (lf 12819292335) (lf 1035944470044786772) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 7453313349478921994260) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 2214846491) (lf 1117021358502264876) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 7305577260705321746440) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411994831) (lf 7674737329858134196246) (lf 131407411994831) (lf 131407411994831)) (lf 117657073008668))) (node (node (node (lf 1204363) (lf 9329049658) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230536) (lf 8486457137089800208438) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 123709085556881) (lf 6124985642184786214924) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 7231952430489609371686) (lf 3195149) (lf 3195149))) (node (node (lf 112159850864778) (lf 1117019160754192486) (lf 112159850864778) (lf 112159850864778)) (node (lf 1499191) (lf 1008923970718318664) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 6493929535256949604372) (lf 120410617757850) (lf 120410617757850)) (lf 3473723)) (node (node (lf 14228299922) (lf 136347495825436) (lf 14228299922) (lf 14228299922)) (node (lf 14161600707) (lf 1117010363386036310) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 8781559987581718446100) (lf 131407143297191) (lf 131407143297191)) (lf 3539301)) (node (node (lf 6509830173) (lf 7516667956) (lf 6509830173) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 7674521149379438624776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1044919782924877850) (lf 974899) (lf 974899)) (lf 3892674571))) (node (node (node (lf 4630683653) (lf 136348770959432) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8486529194683838267446) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 6272568601973985820684) (lf 14698602707) (lf 14698602707)) (node (lf 3195163) (lf 7674674290458467172394) (lf 3195163) (lf 3195163))) (node (node (lf 1433739) (lf 136347495268380) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 125351842578504) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 2214780949) (lf 123151745237036) (lf 2214780949) (lf 2214780949)) (node (lf 97926681115941660810297348) (lf 1035951067114553440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 891795194289324054) (lf 62129454227529) (lf 62129454227529)) (lf 3457393)) (node (node (lf 12013887651) (lf 963886874261880884) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 909801896485847048) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 7674674281662374150170) (lf 7986798679) (lf 7986798679)) (lf 9328721972))) (node (node (node (lf 319495) (lf 981902375571374166) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 7516782650) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 828739301008474124) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162407) (lf 7453340390867895566392) (lf 3162407) (lf 3162407))) (node (node (lf 5435957257) (lf 123151745237020) (lf 5435957257) (lf 5435957257)) (node (lf 2039993) (lf 1035940071998275660) (lf 2039993) (lf 2039993)) (node (lf 1603338648727339076) (lf 1044916484389994516) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 981902372551442476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 47834058006599) (lf 6051162634893771505672) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 8560054944608236683286) (lf 131407411962059) (lf 131407411962059)) (lf 3187075)) (node (node (lf 10847144912192639614982) (lf 1117012562409111604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 6789167505832317108232) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264484920) (lf 909828284765110304) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 100059450884107)))) (node (node (node (node (lf 548875) (lf 1116992772475125814) (lf 548875) (lf 548875)) (node (lf 15637815461) (lf 1008906378532159542) (lf 15637815461) (lf 15637815461)) (node (lf 62128917192783) (lf 8560181037701221892104) (lf 62128917192783) (lf 62128917192783)) (node (lf 3318163) (lf 7453277329477995986980) (lf 3318163) (lf 3318163))) (node (node (lf 1663115) (lf 123154362925152) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 954875276826345544) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 7453313345080875483148) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 7674755370644922777670) (lf 3424565) (lf 3424565))) (node (node (lf 12013723795) (lf 1035947767908483100) (lf 12013723795) (lf 12013723795)) (node (lf 12819308721) (lf 1117009263874408532) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777123) (lf 7453340371076686266388) (lf 131407277777123) (lf 131407277777123)) (lf 3539291)) (node (node (lf 2080595991) (lf 963870381587218484) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 8559955857719852957704) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 8560199059796312801302) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 123151744991243))) (node (node (node (lf 1597587) (lf 116557292929096) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 8412679167994082541622) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159329751184) (lf 7010429357724455305228) (lf 123159329751184) (lf 123159329751184)) (node (lf 3162383) (lf 828753597209968678) (lf 3162383) (lf 3162383))) (node (node (lf 647185) (lf 136348502524016) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 117655261069384) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 7305586274501646270484) (lf 52232909938767) (lf 52232909938767)) (lf 3211583)) (node (node (lf 1237015) (lf 125351036878892) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 9150593986731289870426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 6051225692985136201750) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506535)) (node (node (lf 1335331) (lf 119852807815220) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 6272586614173472079880) (lf 120410416455883) (lf 120410416455883)) (node (lf 1666396739890462770) (lf 6272640667264605274138) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117657073008684))) (node (node (node (lf 11074084997) (lf 112159515082828) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 1035927977370370102) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 7305586270103599759372) (lf 14698569875) (lf 14698569875)) (node (lf 3391773) (lf 7674755355251759988778) (lf 3391773) (lf 3391773))) (node (node (lf 1695879) (lf 117653515960348) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 128650377510984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 8559982885914686996500) (lf 15504023779) (lf 15504023779)) (lf 3408201)) (node (node (lf 3825475607) (lf 119852807815212) (lf 3825475607) (lf 3825475607)) (node (lf 125908377247941) (lf 1117015860944175200) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044872) (lf 1044917583901622294) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3424627)) (node (node (lf 55528894341157) (lf 1035944469373550644) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 6272631650169745866760) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130791) (lf 7674755346455666966554) (lf 16712130791) (lf 16712130791)) (lf 117653515960331))) (node (node (node (lf 1368199) (lf 1026938371845161046) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 116555749425210) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 936825693675978764) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309863) (lf 8560172056890246201400) (lf 3309863) (lf 3309863))) (node (node (lf 9731940489) (lf 116553870278684) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629402) (lf 1117004865827897420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474425541) (lf 7674584206371291693076) (lf 128108474425541) (lf 128108474425541)) (lf 3342673)) (node (node (lf 86871821664394) (lf 1117010363385823276) (lf 86871821664394) (lf 86871821664394)) (node (lf 98530627489893313900199942) (lf 7453115184498247565320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139978) (lf 7305739397988488773654) (lf 130857656139978) (lf 130857656139978)) (lf 9060286475)) (node (node (lf 15503581351) (lf 123152819290164) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 7453277314084833198088) (lf 5302214727) (lf 5302214727)) (node (lf 136905708339384) (lf 909831583300042784) (lf 136905708339384) (lf 136905708339384)) (lf 954863182198259723)))) (node (node (node (node (lf 1106053) (lf 116557561364538) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 1116992771199664182) (lf 12416589961) (lf 12416589961)) (node (lf 62128917192777) (lf 8781559980984648679432) (lf 62128917192777) (lf 62128917192777)) (node (lf 3514795) (lf 7453313358275015016484) (lf 3514795) (lf 3514795))) (node (node (lf 42334217805837) (lf 1035953267681312868) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 963886874261880904) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 7453376395475658784780) (lf 50033349713947) (lf 50033349713947)) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 123152819290140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 9150566962934502342742) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 7674728321559367811092) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 6375596055) (lf 100063074762804) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 6124994647185017716744) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584210993) (lf 747682203089240090) (lf 7584210993) (lf 7584210993)) (lf 126450682527755))) (node (node (node (lf 872488965) (lf 117657073008712) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 8265123229802647207990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 7674512144379207122956) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 7453376409769309945894) (lf 3293455) (lf 3293455))) (node (node (lf 647215) (lf 100059182366748) (lf 647215) (lf 647215)) (node (lf 93696104730988573316399126) (lf 119854284357704) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12913148743045081579550) (lf 8559964871516177481748) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)) (node (node (lf 5838921751) (lf 918834384642424876) (lf 5838921751) (lf 5838921751)) (node (lf 46734412161093) (lf 1035947768579670106) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 7453178242589612261398) (lf 1908841) (lf 1908841)) (lf 3441003)) (node (node (lf 6644129827) (lf 7516782644) (lf 6644129827) (lf 6644129827)) (node (lf 129207314800843) (lf 7674539163777948139528) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 6494019610548032061466) (lf 1859795) (lf 1859795)) (lf 125353386082348))) (node (node (node (lf 13221601413) (lf 1008922873824018516) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 1116992771199991862) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647124) (lf 6125012663782550487052) (lf 186922681647124) (lf 186922681647124)) (node (lf 3522845) (lf 7231952435987167510576) (lf 3522845) (lf 3522845))) (node (node (lf 7600842271574581133446) (lf 7516618780) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 9150539935839179931724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 792714901499150356) (lf 15772475619) (lf 15772475619)) (lf 3195211)) (node (node (lf 3825377289) (lf 963882476215304236) (lf 3825377289) (lf 3825377289)) (node (lf 1026937276964839618) (lf 1117018059967430756) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136355080093924) (lf 8560027923010472411158) (lf 136355080093924) (lf 136355080093924)) (lf 3252619)) (node (node (lf 15369281699) (lf 1008923970718318644) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 8560027915313891016712) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023639) (lf 828753594659684384) (lf 2023639) (lf 2023639)) (lf 126452897726516))) (node (node (node (lf 4899020805) (lf 1117010364392734806) (lf 4899020805) (lf 4899020805)) (node (lf 16040452267) (lf 1117010363385823290) (lf 16040452267) (lf 16040452267)) (node (lf 14430036119) (lf 6789149493632830849036) (lf 14430036119) (lf 14430036119)) (node (lf 3244331) (lf 8560181064089500958776) (lf 3244331) (lf 3244331))) (node (node (lf 14026940553) (lf 125351037042716) (lf 14026940553) (lf 14026940553)) (node (lf 11732412989545260630046) (lf 981901274516242516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 127558718603428) (lf 7674593213570546450452) (lf 127558718603428) (lf 127558718603428)) (lf 3473749)) (node (node (lf 18143888236565) (lf 1117012562409111596) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007486173379) (lf 666607513789169672) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 8560117995003019984918) (lf 1957999) (lf 1957999)) (lf 9328558108)) (node (node (lf 11879637157) (lf 126451354222644) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 7453313342881852227592) (lf 7449731143) (lf 7449731143)) (node (lf 2015422) (lf 1044943972181000224) (lf 2015422) (lf 2015422)) (lf 981884783653765174))))) (node (node (node (node (node (lf 90117) (lf 1053942377423388726) (lf 90117) (lf 90117)) (node (lf 11879637129) (lf 954863182198292534) (lf 11879637129) (lf 11879637129)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (node (lf 925793) (lf 1044949469739221024) (lf 925793) (lf 925793))) (node (node (lf 106507) (lf 119856096477274) (lf 106507) (lf 106507)) (node (lf 1369121227842879504) (lf 1117015860944044090) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711868629) (lf 8560054939110678544396) (lf 16711868629) (lf 16711868629)) (node (lf 3178801) (lf 8560226100085774745656) (lf 3178801) (lf 3178801))) (node (node (lf 5570207763) (lf 112157702848540) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 9150593983432754987092) (lf 1564855) (lf 1564855)) (node (lf 61029942616103) (lf 7674638249566820237332) (lf 61029942616103) (lf 61029942616103)) (lf 3424599)) (node (node (lf 1279038238836817932) (lf 125351842578476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035945575865442438) (lf 6789068426640514777096) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503521126143398363182) (lf 882787996645490710) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 116553869918219))) (node (node (node (lf 1204359) (lf 123154631229498) (lf 1204359) (lf 1204359)) (node (lf 1044936280432230564) (lf 9150503894947532996662) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 101553901350691461298487312) (lf 5682263784414951669772) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293449) (lf 6789194543922755797030) (lf 3293449) (lf 3293449))) (node (node (lf 79174300680324) (lf 126451354222603) (lf 79174300680324) (lf 79174300680324)) (node (lf 11363446580124630417428) (lf 1053958868151468104) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698561738) (lf 6051207677487115059220) (lf 14698561738) (lf 14698561738)) (lf 3359035)) (node (node (lf 46732801187861) (lf 1117019159478976540) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161584323) (lf 1035945569556414550) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 7674755343157132083220) (lf 127008828350631) (lf 127008828350631)) (lf 3424613)) (node (node (lf 104464276209814) (lf 123151745237044) (lf 104464276209814) (lf 104464276209814)) (node (lf 1663051) (lf 7231799291609604079624) (lf 1663051) (lf 1663051)) (node (lf 13577312605488242360368) (lf 891797393312579610) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 136348770959388))) (node (node (node (lf 2483134469) (lf 9060614216) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 8486511180285328752694) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 675616912067182604) (lf 14698586323) (lf 14698586323)) (node (lf 3326231) (lf 7231952432688632627242) (lf 3326231) (lf 3326231))) (node (node (lf 1433745) (lf 125351036813340) (lf 1433745) (lf 1433745)) (node (lf 135802102669463) (lf 123152819290184) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510223393) (lf 6493947549655459119124) (lf 6510223393) (lf 6510223393)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 100063074762796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042021381) (lf 8634103170363527299168) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454243913) (lf 792716001010778134) (lf 62129454243913) (lf 62129454243913)) (lf 3285391)) (node (node (lf 11476983971) (lf 1026932871938015284) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 828737101985218568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 8781415875692177211418) (lf 8121147495) (lf 8121147495)) (lf 136348770959404))) (node (node (node (lf 1105927) (lf 116557561593940) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 123151745351738) (lf 4228243499) (lf 4228243499)) (node (lf 14295802005) (lf 7453178237092054122508) (lf 14295802005) (lf 14295802005)) (node (lf 3178789) (lf 7453376415266868084784) (lf 3178789) (lf 3178789))) (node (node (lf 5435957261) (lf 1035927976698888220) (lf 5435957261) (lf 5435957261)) (node (lf 8120639541) (lf 8412724216084984234060) (lf 8120639541) (lf 8120639541)) (node (lf 57731139264581) (lf 909808493555613716) (lf 57731139264581) (lf 57731139264581)) (lf 3440973)) (node (node (lf 1269787) (lf 1008922871206674476) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 5460866824533992112136) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 6494019608349008805910) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473785)) (node (node (lf 56628540203047) (lf 1035947767908483124) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 8560036922513145774088) (lf 112713499443340) (lf 112713499443340)) (node (lf 2039929) (lf 909823886718533664) (lf 2039929) (lf 2039929)) (lf 136348502523956)))) (node (node (node (node (lf 548871) (lf 100064887177270) (lf 548871) (lf 548871)) (node (lf 15637733513) (lf 1116992771199549494) (lf 15637733513) (lf 15637733513)) (node (lf 44535523156041) (lf 7453376393276635529224) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227907) (lf 7453250307880231714852) (lf 3227907) (lf 3227907))) (node (node (lf 1155211) (lf 1026943867054456843) (lf 1155211) (lf 1155211)) (node (lf 1450159) (lf 1117019159478976570) (lf 1450159) (lf 1450159)) (node (lf 16644751572) (lf 7010591487311040937996) (lf 16644751572) (lf 16644751572)) (node (lf 3326257) (lf 909831584642318398) (lf 3326257) (lf 3326257))) (node (node (lf 12013707411) (lf 1117009263874179100) (lf 12013707411) (lf 12013707411)) (node (lf 12819292319) (lf 9150621005030519259220) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118798918) (lf 7674674278363839266836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 2214846487) (lf 136347495825452) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 7453151213295266594824) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 8560181045397803286550) (lf 16040943823) (lf 16040943823)) (lf 119852807454731))) (node (node (node (lf 1335435) (lf 136347495383051) (lf 1335435) (lf 1335435)) (node (lf 1044936280432214152) (lf 954863184077553718) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 123159329751244) (lf 6272559594774731063308) (lf 123159329751244) (lf 123159329751244)) (node (lf 3244301) (lf 7305739406784581795878) (lf 3244301) (lf 3244301))) (node (node (lf 112159649513604) (lf 128652189499498) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638441930791) (lf 1026938369496236104) (lf 34638441930791) (lf 34638441930791)) (node (lf 120410617757850) (lf 6789077440436839301140) (lf 120410617757850) (lf 120410617757850)) (lf 3506491)) (node (node (lf 116558232961156) (lf 112155286732844) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235342531) (lf 8412724223781565628506) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 8560226080294565445652) (lf 135805189808295) (lf 135805189808295)) (lf 3408231)) (node (node (lf 53328528777233) (lf 136347495383092) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291179273090748661770) (lf 675614717204676616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 6789140494130157486106) (lf 811091) (lf 811091)) (lf 116557292929068))) (node (node (node (lf 4630814725) (lf 963882479503720524) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 8634103147273783115830) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 6493929530858903093260) (lf 14430134467) (lf 14430134467)) (node (lf 3277083) (lf 7453340383171314171946) (lf 3277083) (lf 3277083))) (node (node (lf 1695883) (lf 100059182432284) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 1117018059967332424) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 7453178241490100633620) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 1543675913) (lf 7516667948) (lf 1543675913) (lf 1543675913)) (node (lf 117111747289283) (lf 9150621011627589025888) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738633) (lf 909809593067241494) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)) (node (node (lf 15235113123) (lf 981901273039798324) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 936823494652723208) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 828747000140202010) (lf 7986798647) (lf 7986798647)) (lf 116553870114827))) (node (node (node (lf 581639) (lf 981902375839809622) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 136347495497786) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 855760899175350284) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 7305793459875714990136) (lf 3211559) (lf 3211559))) (node (node (lf 3288604689) (lf 7516667932) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339044) (lf 6272631656766815633428) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 1008923970718318636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630151028807) (lf 6272523563778688778248) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 7453277321781414592534) (lf 131407411962027) (lf 131407411962027)) (lf 3219847)) (node (node (lf 10847144912193109417990) (lf 1026943867054456884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 7453250292487068925960) (lf 5436465223) (lf 5436465223)) (node (lf 16712130793) (lf 936849882931986464) (lf 16712130793) (lf 16712130793)) (lf 100064886734902)))) (node (node (node (node (lf 286739) (lf 4832313355) (lf 286739) (lf 286739)) (node (lf 12416491657) (lf 1026920777310076982) (lf 12416491657) (lf 12416491657)) (node (lf 53331750395977) (lf 8781541966586139164680) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326211) (lf 8560081973902582349860) (lf 3326211) (lf 3326211))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 963882476215304264) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905995) (lf 7674674273965792755724) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473717) (lf 909835982688829510) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 119854284357660) (lf 14161207443) (lf 14161207443)) (node (lf 1515697) (lf 8265123247394833252438) (lf 1515697) (lf 1515697)) (node (lf 128108608643239) (lf 855765299369590804) (lf 128108608643239) (lf 128108608643239)) (lf 3162463)) (node (node (lf 4228112411) (lf 1008906378532012084) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874309) (lf 5682272789415183171592) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211049) (lf 8781559988681230073878) (lf 7584211049) (lf 7584211049)) (lf 123154631229468))) (node (node (node (lf 1597603) (lf 116553870278667) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 8486466144289054965814) (lf 32438613270563) (lf 32438613270563)) (node (lf 123159329734800) (lf 7231790286609372577804) (lf 123159329734800) (lf 123159329734800)) (node (lf 3211535) (lf 8560118003799113007142) (lf 3211535) (lf 3211535))) (node (node (lf 385035) (lf 136347495825419) (lf 385035) (lf 385035)) (node (lf 93696104730989123407855654) (lf 1117010363385823304) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 105784551419033653416149022) (lf 7453160227091591118868) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244351)) (node (node (lf 3691175955) (lf 7516618796) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 8486529214475047567450) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 6272586621870053474326) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309929)) (node (node (lf 2617548835) (lf 123151745351732) (lf 2617548835) (lf 2617548835)) (node (lf 129206509478091) (lf 6789095448238279049224) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 6789149501329412243482) (lf 2023651) (lf 2023651)) (lf 119856096297004))) (node (node (node (lf 13221568645) (lf 1117004865827602443) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 9150620988537844842550) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8043744303020015894674) (lf 7453160222693544607756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3440925) (lf 909820589526040618) (lf 3440925) (lf 3440925))) (node (node (lf 1433759) (lf 123151745187868) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 1117021358502264904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772459235) (lf 738671705165398036) (lf 15772459235) (lf 15772459235)) (lf 3457353)) (node (node (lf 3825393673) (lf 123151745351724) (lf 3825393673) (lf 3825393673)) (node (lf 117111747289221) (lf 1035953266137808996) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257893) (lf 6272631657866327261206) (lf 15638257893) (lf 15638257893)) (lf 3473779)) (node (node (lf 55528357404677) (lf 116555749425204) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495237412451287052) (lf 6493992579054663139336) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130775) (lf 909811793433018394) (lf 16712130775) (lf 16712130775)) (lf 119852807651339))) (node (node (node (lf 1630343) (lf 1035945571099918422) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1117009263874179130) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248573974) (lf 6789140486433576091660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326247) (lf 8781532985775163473976) (lf 3326247) (lf 3326247))) (node (node (lf 11879456909) (lf 117653516124188) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814563866) (lf 9150548947436481200212) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108474425509) (lf 6494001592850987663380) (lf 128108474425509) (lf 128108474425509)) (lf 3375445)) (node (node (lf 119857371897994) (lf 1008926169741606956) (lf 119857371897994) (lf 119857371897994)) (node (lf 98531217785703672605851654) (lf 8559919828922833928200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139946) (lf 7453313350578433622038) (lf 130857656139946) (lf 130857656139946)) (lf 119856096296967)) (node (node (lf 15503646887) (lf 1117015860944044084) (lf 15503646887) (lf 15503646887)) (node (lf 6375989323) (lf 7010591485112017682440) (lf 6375989323) (lf 6375989323)) (node (lf 16577847487) (lf 909834881834975264) (lf 16577847487) (lf 16577847487)) (lf 954863185889493046)))) (node (node (node (node (lf 1138821) (lf 117653516009483) (lf 1138821) (lf 1138821)) (node (lf 15637881009) (lf 7822338321638029361206) (lf 15637881009) (lf 15637881009)) (node (lf 62127843385361) (lf 936823495592640520) (lf 62127843385361) (lf 62127843385361)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567))) (node (node (lf 80999653353768227677749252) (lf 125353386180708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100067571941522) (lf 981901273039798344) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558297154224275530) (lf 909804096851623948) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408183)) (node (node (lf 1220629) (lf 1117015860944044060) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 8412724221582542372950) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 7453376399873705295892) (lf 135805324288199) (lf 135805324288199)) (lf 3342687)) (node (node (lf 6375858207) (lf 1116992771199516724) (lf 6375858207) (lf 6375858207)) (node (lf 12101532530700077023300) (lf 6272568599774962565128) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129856716849) (lf 765696601867157530) (lf 62129856716849) (lf 62129856716849)) (lf 128652189450268))) (node (node (node (lf 1409359877) (lf 119856096297032) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8412697182392592056374) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 666609716973174796) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 909818390502785062) (lf 3326223) (lf 3326223))) (node (node (lf 81605370723245044590002182) (lf 112155286667292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 1117012562409111624) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 8781325800401094754324) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 954863182198259756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 9150621008329054142554) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 693636812295585814) (lf 62129454243941) (lf 62129454243941)) (lf 3457387)) (node (node (lf 11208532131) (lf 136347495497780) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 693629115714191368) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 6789167515727921758234) (lf 1859763) (lf 1859763)) (lf 7516553227))) (node (node (node (lf 11074183301) (lf 1035944471588290644) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 112155286896698) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 6272586616372495335436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178785) (lf 7305739412282139934768) (lf 3178785) (lf 3178785))) (node (node (lf 1187857) (lf 136347495333916) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 963882477960216652) (lf 1515577) (lf 1515577)) (node (lf 15772442819) (lf 828743699054985236) (lf 15772442819) (lf 15772442819)) (lf 3244363)) (node (node (lf 3825475593) (lf 1008918473160097836) (lf 3825475593) (lf 3825475593)) (node (lf 954875284410613892) (lf 1053968764158951526) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 6789149499130388987926) (lf 1925227) (lf 1925227)) (lf 3375481)) (node (node (lf 15369281669) (lf 1026938369496236084) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 6789149491433807593480) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023607) (lf 909818389160312864) (lf 2023607) (lf 2023607)) (lf 126450682724363))) (node (node (node (lf 4899086345) (lf 1008926172627337306) (lf 4899086345) (lf 4899086345)) (node (lf 12819226791) (lf 1117012562409111610) (lf 12819226791) (lf 12819226791)) (node (lf 16577650839) (lf 7231871351402665394188) (lf 16577650839) (lf 16577650839)) (node (lf 3260715) (lf 8781541992974418231352) (lf 3260715) (lf 3260715))) (node (node (lf 14027202705) (lf 126450682888220) (lf 14027202705) (lf 14027202705)) (node (lf 1432179320012783646) (lf 9150566961834990714964) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 125909249589412) (lf 6494019607249497178132) (lf 125909249589412) (lf 125909249589412)) (lf 3490133)) (node (node (lf 18143888236557) (lf 1026943867054456876) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 6051198663690790535176) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 7453340372176197894166) (lf 62129856929895) (lf 62129856929895)) (lf 100064886702108)) (node (node (lf 12416508069) (lf 1117019159478976564) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 7674674271766769500168) (lf 7449862223) (lf 7449862223)) (node (lf 1949886) (lf 936859778536783904) (lf 1949886) (lf 1949886)) (lf 1008906381149601846))))) (node (node (node (node (node (lf 155653) (lf 1053942377691824182) (lf 155653) (lf 155653)) (node (lf 15637815463) (lf 1008906378532044854) (lf 15637815463) (lf 15637815463)) (node (lf 16040714443) (lf 7453367386077380771848) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 6789149506826970382372) (lf 3162371) (lf 3162371))) (node (node (lf 221195) (lf 1117012562409111559) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 125351842578490) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711950551) (lf 6789194529629104635916) (lf 16711950551) (lf 16711950551)) (node (lf 3211569) (lf 8781587028970692018232) (lf 3211569) (lf 3211569))) (node (node (lf 1812127763) (lf 1117004865827602460) (lf 1812127763) (lf 1812127763)) (node (lf 1564847) (lf 1026937270790029396) (lf 1564847) (lf 1564847)) (node (lf 57731273252903) (lf 7231952420594004721684) (lf 57731273252903) (lf 57731273252903)) (lf 3473751)) (node (node (lf 1279039888305586188) (lf 126451354222636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8486466157489704943750) (lf 7010429355525432049672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503516619794991923246) (lf 8560172038198548529174) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116557561364508))) (node (node (node (lf 1335431) (lf 126450682773515) (lf 1335431) (lf 1335431)) (node (lf 1044931881714614408) (lf 8265096208204882935862) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 101553901350691461298454544) (lf 666609712812425228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326217) (lf 7453277330577507614758) (lf 3326217) (lf 3326217))) (node (node (lf 918813498284261508) (lf 1117019160485757030) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387137825643986964) (lf 116555749425224) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698561690) (lf 6124994653782087483412) (lf 14698561690) (lf 14698561690)) (lf 3391803)) (node (node (lf 10000416900) (lf 128650377510940) (lf 10000416900) (lf 10000416900)) (node (lf 15235326147) (lf 9150621006130030886998) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 909808494898135060) (lf 135805726941383) (lf 135805726941383)) (lf 3457381)) (node (node (lf 2214846493) (lf 125351036928052) (lf 2214846493) (lf 2214846493)) (node (lf 50033081294923) (lf 7305586267904576503816) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 909811792090497050) (lf 974947) (lf 974947)) (lf 9328558124))) (node (node (node (lf 4630618117) (lf 9329049672) (lf 4630618117) (lf 4630618117)) (node (lf 128654538793098) (lf 1008906379606097974) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916739) (lf 6051207673089068548108) (lf 14295916739) (lf 14295916739)) (node (lf 3408153) (lf 7305739408983605051434) (lf 3408153) (lf 3408153))) (node (node (lf 1695889) (lf 126450682658844) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 1117015860944044104) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843408) (lf 6789095454835348815892) (lf 1843408) (lf 1843408)) (lf 3211591)) (node (node (lf 963870386419851398) (lf 1116992771199516716) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926090784102505085681668) (lf 1026943867859796064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 828744798566613014) (lf 66527500755017) (lf 66527500755017)) (lf 3309935)) (node (node (lf 12013854883) (lf 112157702848564) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 882780298318970888) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 7453277323980437848090) (lf 8121147479) (lf 8121147479)) (lf 9328607284))) (node (node (node (lf 73735) (lf 1117009263874179083) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 125351037042746) (lf 7449468971) (lf 7449468971)) (node (lf 117112082825364) (lf 7674539165976971395084) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195173) (lf 909823888060923952) (lf 3195173) (lf 3195173))) (node (node (lf 2214731785) (lf 100063074762780) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 1008918474234003532) (lf 16711622839) (lf 16711622839)) (node (lf 55531981545509) (lf 936830091722489876) (lf 55531981545509) (lf 55531981545509)) (lf 3457357)) (node (node (lf 32437539397651) (lf 116555749425196) (lf 32437539397651) (lf 32437539397651)) (node (lf 47833655337027) (lf 5534653800828964536328) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630361895557480490) (lf 6789167513528898502678) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506553)) (node (node (lf 10846928735012479320070) (lf 1053962166686400564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362968211596) (lf 8781397851398063046664) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147497) (lf 882806686598234144) (lf 8121147497) (lf 8121147497)) (lf 136347495333899)))) (node (node (node (node (lf 155659) (lf 1116992772206690358) (lf 155659) (lf 155659)) (node (lf 12416589989) (lf 918834384642572342) (lf 12416589989) (lf 12416589989)) (node (lf 62127843434573) (lf 7674737322161552801800) (lf 62127843434573) (lf 62127843434573)) (node (lf 3252619) (lf 8560054952304818077732) (lf 3252619) (lf 3252619))) (node (node (lf 1269899) (lf 1035951068658057312) (lf 1269899) (lf 1269899)) (node (lf 1450129) (lf 1117021358502264890) (lf 1450129) (lf 1450129)) (node (lf 16644833494) (lf 7231952416195958210572) (lf 16644833494) (lf 16644833494)) (node (lf 3375413) (lf 8560199081786545356862) (lf 3375413) (lf 3375413))) (node (node (lf 14161191059) (lf 117655261069340) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 1053958868554301524) (lf 1564857) (lf 1564857)) (node (lf 108203214782563847118798886) (lf 8560117993903508357140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987)) (node (node (lf 4228128799) (lf 100060390408244) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874311) (lf 7674512142180183867400) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 7674755344256643710998) (lf 16040943791) (lf 16040943791)) (lf 119856096296988))) (node (node (node (lf 1597579) (lf 136348770959418) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 6493920523659648335884) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293453) (lf 7453313359374526644262) (lf 3293453) (lf 3293453))) (node (node (lf 253969) (lf 1117021358502264843) (lf 253969) (lf 253969)) (node (lf 34638441930775) (lf 1035945568885194824) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 7010438369321756573716) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 116558232961156) (lf 116553870114860) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 8486511200076538052698) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1044916484390502420) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424615)) (node (node (lf 6509830161) (lf 112155286896692) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385855918090) (lf 8559964864919107715080) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 7453223280784909303834) (lf 811059) (lf 811059)) (lf 116557561364524))) (node (node (node (lf 9463472261) (lf 963882479772155980) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1026920778115612726) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 6789077436038792790028) (lf 14430134419) (lf 14430134419)) (node (lf 3293467) (lf 7453367404769078444074) (lf 3293467) (lf 3293467))) (node (node (lf 1302663) (lf 4832264220) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 126451354222664) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778806339) (lf 7674539170375017906196) (lf 6778806339) (lf 6778806339)) (lf 3342663)) (node (node (lf 3825393685) (lf 136347495383084) (lf 3825393685) (lf 3825393685)) (node (lf 125907840311491) (lf 1053965465624068192) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 936831191234117654) (lf 66528037642313) (lf 66528037642313)) (lf 3359091)) (node (node (lf 1351717) (lf 1008922871206674484) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 74773099184136) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 7453340374375221149722) (lf 7986667575) (lf 7986667575)) (lf 116557561364532))) (node (node (node (lf 1122439) (lf 1008923973335646294) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 1117004865827602490) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 891789696731185164) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227943) (lf 7453367412465659838520) (lf 3227943) (lf 3227943))) (node (node (lf 5436088337) (lf 136347495383068) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 1053954470507790412) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603336999258325028) (lf 6493992585651732906004) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244369)) (node (node (lf 85232590957989897477251082) (lf 1026938369496236076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687899719) (lf 6493884492663606050824) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 8560081966206000955414) (lf 131407411765419) (lf 131407411765419)) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 1035951066443415604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 765686709752250376) (lf 6376005711) (lf 6376005711)) (node (lf 16712130745) (lf 101161378447392) (lf 16712130745) (lf 16712130745)) (lf 100064618414134)))) (node (node (node (node (lf 548899) (lf 9328721978) (lf 548899) (lf 548899)) (node (lf 15637880997) (lf 1035927976699035702) (lf 15637880997) (lf 15637880997)) (node (lf 62127843418185) (lf 7674755336560062316552) (lf 62127843418185) (lf 62127843418185)) (node (lf 3350935) (lf 7231952429390097743908) (lf 3350935) (lf 3350935))) (node (node (lf 24740957921293) (lf 1117015860944044043) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873587) (lf 112157702848584) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 8560117989505461846028) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506485) (lf 936859779476357194) (lf 3506485) (lf 3506485))) (node (node (lf 12013756563) (lf 1117012562409111580) (lf 12013756563) (lf 12013756563)) (node (lf 12752191664) (lf 8412697199984778100822) (lf 12752191664) (lf 12752191664)) (node (lf 135805726957799) (lf 8560145015501272629268) (lf 135805726957799) (lf 135805726957799)) (lf 3244383)) (node (node (lf 6375596059) (lf 1026920777309929524) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 675614713043927048) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 8560226081394077073430) (lf 62129856913489) (lf 62129856913489)) (lf 125351036682251))) (node (node (node (lf 7158066364012550996100) (lf 117653516124167) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 963870383332311094) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 8781478932684030279718) (lf 3244303) (lf 3244303))) (node (node (lf 385055) (lf 136348770959472) (lf 385055) (lf 385055)) (node (lf 93696104730989123407855638) (lf 1026940568519524424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12913153249393756454942) (lf 7674521155976508391444) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 3691241495) (lf 136347495333932) (lf 3691241495) (lf 3691241495)) (node (lf 55530505150531) (lf 1026940569324912730) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266164902) (lf 6789095455934860443670) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359083)) (node (node (lf 2885984291) (lf 125351037042740) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 7305604282303086018568) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 7453232287984164061210) (lf 2023635) (lf 2023635)) (lf 123151745122315))) (node (node (node (lf 10000375941) (lf 963886877818667092) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 1053942375879884854) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 8559964867118130970636) (lf 1744981) (lf 1744981)) (node (lf 3473693) (lf 8560199070791429079082) (lf 3473693) (lf 3473693))) (node (node (lf 1695903) (lf 125351036878876) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 136347495825480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 747678904554356756) (lf 15369789635) (lf 15369789635)) (lf 3490121)) (node (node (lf 2214764553) (lf 7516782636) (lf 2214764553) (lf 2214764553)) (node (lf 125907840311429) (lf 9150621013826612281444) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016103) (lf 6493992586751244533782) (lf 16712016103) (lf 16712016103)) (lf 3506547)) (node (node (lf 10773132750418740527108) (lf 1117009263874179124) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495239061920055308) (lf 6789140484234552836104) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712130743) (lf 8560199061995336056858) (lf 16712130743) (lf 16712130743)) (lf 119856096297012))) (node (node (node (lf 1122313) (lf 1035945568885194763) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1008923970718318650) (lf 11745452199) (lf 11745452199)) (node (lf 14430134471) (lf 7453223273088327909388) (lf 14430134471) (lf 14430134471)) (node (lf 3162411) (lf 7453376419664914595896) (lf 3162411) (lf 3162411))) (node (node (lf 14026940557) (lf 119852807815196) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 8412697198885266473044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474179749) (lf 6789149498030877360148) (lf 128108474179749) (lf 128108474179749)) (lf 3391829)) (node (node (lf 119857170497674) (lf 1035947767908483116) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217821735768226848774) (lf 5534689829625983565832) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857655943338) (lf 7674674279463350894614) (lf 130857655943338) (lf 130857655943338)) (lf 9328492572)) (node (node (lf 127005875298467) (lf 125351842578484) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 7231952413996934955016) (lf 7449731147) (lf 7449731147)) (node (lf 2015470) (lf 909835981346619424) (lf 2015470) (lf 2015470)) (lf 963870384875814966)))) (node (node (node (node (lf 1204357) (lf 117657073008698) (lf 1204357) (lf 1204357)) (node (lf 15637815433) (lf 8412634131997808754742) (lf 15637815433) (lf 15637815433)) (node (lf 62128917192721) (lf 8560226073697495678984) (lf 62128917192721) (lf 62128917192721)) (node (lf 3178761) (lf 7453340379872779288612) (lf 3178761) (lf 3178761))) (node (node (lf 81000833945388945089052676) (lf 125351842578443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 1008922871206674504) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558297154224275482) (lf 8560199054298754662412) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424567)) (node (node (lf 3557007381) (lf 125351842578460) (lf 3557007381) (lf 3557007381)) (node (lf 5033746499) (lf 9150593984532266614870) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 7674737328758622568468) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)) (node (node (lf 10671579287) (lf 4832313396) (lf 10671579287) (lf 10671579287)) (node (lf 12101532526851584983048) (lf 6493929528659879837704) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584161873) (lf 792718200034033690) (lf 7584161873) (lf 7584161873)) (lf 7516422155))) (node (node (node (lf 2483101701) (lf 123154362794056) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 981884781841825846) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839151171) (lf 8559955859918876213260) (lf 5839151171) (lf 5839151171)) (node (lf 3227927) (lf 6789194546121779052586) (lf 3227927) (lf 3227927))) (node (node (lf 1187979) (lf 116553870049308) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 1026943867054456904) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338129) (lf 6051225691885624573972) (lf 6510338129) (lf 6510338129)) (lf 3195205)) (node (node (lf 118209782145171) (lf 1008906378532012076) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 9150639022727563657306) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 738672804677025814) (lf 66527500755045) (lf 66527500755045)) (lf 3539307)) (node (node (lf 11476967587) (lf 954875276826345524) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 738665108095631368) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 7010528444612839030810) (lf 1728691) (lf 1728691)) (lf 9329049644))) (node (node (node (lf 13221666949) (lf 1035944469373550603) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 116553870278714) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 6789095450437302304780) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211553) (lf 7453313364872084783152) (lf 3211553) (lf 3211553))) (node (node (lf 1140957193) (lf 954863182198259740) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 9150548943038434689100) (lf 3825655861) (lf 3825655861)) (node (lf 15772442787) (lf 855765297221861396) (lf 15772442787) (lf 15772442787)) (lf 3260747)) (node (node (lf 1261038684136980500) (lf 112157702848556) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 1026932878448541828) (lf 9150639029324633423974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 7305658333195195957270) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 125355399856260) (lf 117655261069364) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 7305658325498614562824) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 936839987327189024) (lf 16577781975) (lf 16577781975)) (lf 7516618759))) (node (node (node (lf 9740205138888510980100) (lf 1026940571136852058) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 1026943867054456890) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 7453232280287582666764) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309867) (lf 7674755362948341383224) (lf 3309867) (lf 3309867))) (node (node (lf 1204243) (lf 7516782620) (lf 1204243) (lf 1204243)) (node (lf 1432179319744348190) (lf 8412724220483030745172) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 127558718357668) (lf 6789167512429386874900) (lf 127558718357668) (lf 127558718357668)) (lf 3539285)) (node (node (lf 15944730714125) (lf 1035951066443415596) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 6124985639985762959368) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856897071) (lf 855766398881218582) (lf 62129856897071) (lf 62129856897071)) (lf 3892543499)) (node (node (lf 11208532105) (lf 128650377510964) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 828737104535552008) (lf 14027448523) (lf 14027448523)) (node (lf 16510730430) (lf 111056983244832) (lf 16510730430) (lf 16510730430)) (lf 1008906381418037302))))) (node (node (node (node (node (lf 286725) (lf 100064618741814) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 1026920777309962294) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 7674728314962298044424) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 7453232293481722200100) (lf 3187075) (lf 3187075))) (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 1117018059967332410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711950549) (lf 7453277316283856453644) (lf 16711950549) (lf 16711950549)) (node (lf 3244337) (lf 7453376422963449479230) (lf 3244337) (lf 3244337))) (node (node (lf 10134659219) (lf 1026937269984591900) (lf 10134659219) (lf 10134659219)) (node (lf 1564831) (lf 9150611997831264501844) (lf 1564831) (lf 1564831)) (node (lf 56631493189671) (lf 7305739396888977145876) (lf 56631493189671) (lf 56631493189671)) (lf 3490135)) (node (node (lf 1302559) (lf 1117019159478976556) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 7231790284410349322248) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943847) (lf 7453376400973216923670) (lf 16040943847) (lf 16040943847)) (lf 117653515763723))) (node (node (node (lf 1597575) (lf 7516667915) (lf 1597575) (lf 1597575)) (node (lf 1044936279761125512) (lf 8412670160794827784246) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 123709085573325) (lf 6051198665889813790732) (lf 123709085573325) (lf 123709085573325)) (node (lf 3178765) (lf 7010591501604692099110) (lf 3178765) (lf 3178765))) (node (node (lf 918813498284261508) (lf 1117019159478976523) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387139475112755220) (lf 1117009263874179144) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698496154) (lf 6272568606372032331796) (lf 14698496154) (lf 14698496154)) (lf 3440955)) (node (node (lf 116558232961156) (lf 1117021358502264860) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 9150639020528540401750) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 8560199058696801173524) (lf 135805726941351) (lf 135805726941351)) (lf 3506533)) (node (node (lf 2214830097) (lf 126450682773556) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 7453160220494521352200) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 936833390257373210) (lf 974931) (lf 974931)) (lf 100064886702124))) (node (node (node (lf 2483200005) (lf 136348502523976) (lf 2483200005) (lf 2483200005)) (node (lf 128654337392778) (lf 9150593966940080570422) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916691) (lf 6124994649384040972300) (lf 14295916691) (lf 14295916691)) (node (lf 3490073) (lf 7453313361573549899818) (lf 3490073) (lf 3490073))) (node (node (lf 1302667) (lf 7516553244) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 1035953265466703944) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 7010456383720266088468) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 4832313388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681079912863791333380) (lf 9150612004428334268512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 882787994900365334) (lf 66528037642341) (lf 66528037642341)) (lf 3342703)) (node (node (lf 15235080355) (lf 1117004865827602484) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 891787497707929608) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 7453313352777456877594) (lf 8121147447) (lf 8121147447)) (lf 9060286516))) (node (node (node (lf 188423) (lf 1117009265149542484) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 126450682888250) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 765688905285763084) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 8560199074089963962416) (lf 3227941) (lf 3227941))) (node (node (lf 3288473609) (lf 1116992771199516700) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 9150593979034708475980) (lf 16711622839) (lf 16711622839)) (node (lf 57731139018789) (lf 81370168950804) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 50031738724379) (lf 1117009263874179116) (lf 50031738724379) (lf 50031738724379)) (node (lf 56629748359235) (lf 630578716770140168) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355938164155175485482) (lf 7453250300183650320406) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539321)) (node (node (lf 10847144907794593103878) (lf 119854284357684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 6494019600652427411464) (lf 1695823) (lf 1695823)) (node (lf 8121032761) (lf 891813885987192864) (lf 8121032761) (lf 8121032761)) (lf 136348770959412)))) (node (node (node (node (lf 286731) (lf 1116992771199516683) (lf 286731) (lf 286731)) (node (lf 11879620745) (lf 954863182198407222) (lf 11879620745) (lf 11879620745)) (node (lf 62127843434569) (lf 891787499318853640) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293443) (lf 6789194542823244169252) (lf 3293443) (lf 3293443))) (node (node (lf 1400971) (lf 1035951066443415563) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 136347495825466) (lf 1466419) (lf 1466419)) (node (lf 16644833492) (lf 7305739392490930634764) (lf 16644833492) (lf 16644833492)) (node (lf 3391797) (lf 8781560010671462629438) (lf 3391797) (lf 3391797))) (node (node (lf 10403111059) (lf 1117010363385823260) (lf 10403111059) (lf 10403111059)) (node (lf 1564849) (lf 9150639019429028773972) (lf 1564849) (lf 1564849)) (node (lf 108203214755541699262988326) (lf 7305766418486741418004) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490139)) (node (node (lf 6375612447) (lf 954863182198259764) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 666607517949919240) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 909809594409762838) (lf 16040911055) (lf 16040911055)) (lf 123154362794012))) (node (node (node (lf 1335443) (lf 116553870278663) (lf 1335443) (lf 1335443)) (node (lf 25841543503907) (lf 8043744286519220420662) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912791199888) (lf 6789068428839538032652) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326221) (lf 7674674288259443916838) (lf 3326221) (lf 3326221))) (node (node (lf 385041) (lf 1117021359777448042) (lf 385041) (lf 385041)) (node (lf 31339772698647) (lf 1053959967663112264) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690001999) (lf 7231799298206673846292) (lf 53332690001999) (lf 53332690001999)) (lf 3162431)) (node (node (lf 14228299908) (lf 123151745187884) (lf 14228299908) (lf 14228299908)) (node (lf 15235375299) (lf 1008926170815397978) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 693636808134836246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457383)) (node (node (lf 10625756950164884652048) (lf 116553870278708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 693629111553441800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 8560027925209495666714) (lf 679987) (lf 679987)) (lf 117656804573228))) (node (node (node (lf 10000343173) (lf 981896878281670732) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 9150611981338590085174) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 7231799293808627335180) (lf 14698569923) (lf 14698569923)) (node (lf 3375389) (lf 7453376411968333201450) (lf 3375389) (lf 3375389))) (node (node (lf 1433735) (lf 116553870114844) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 1117019159478976584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 693635712783958036) (lf 7181492323) (lf 7181492323)) (lf 3375433)) (node (node (lf 2214780937) (lf 116553870278700) (lf 2214780937) (lf 2214780937)) (node (lf 125908377182403) (lf 9150639026026098540640) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282160193960349040712) (lf 82469680578582) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391859)) (node (node (lf 55528357404707) (lf 1026937269984591924) (lf 55528357404707) (lf 55528357404707)) (node (lf 1495239061920104516) (lf 1044909887320227848) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2040055) (lf 7453376403172240179226) (lf 2040055) (lf 2040055)) (lf 117656804573236))) (node (node (node (lf 1237127) (lf 1008923973604081750) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 981901273039798330) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 909804095509102604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260711) (lf 7674728341350577111096) (lf 3260711) (lf 3260711))) (node (node (lf 5436219409) (lf 112155286896668) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629418) (lf 9150639015030982262860) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727093284) (lf 7453223277486374420500) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3260753)) (node (node (lf 85232590957989897410068490) (lf 117655261069356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 47834057990211) (lf 6789032397843495747592) (lf 47834057990211) (lf 47834057990211)) (node (lf 129207851638955) (lf 7231952421693516349462) (lf 129207851638955) (lf 129207851638955)) (lf 3383707)) (node (node (lf 15503515811) (lf 1053965465221333044) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 6789194527430081380360) (lf 7449747535) (lf 7449747535)) (node (lf 16712016057) (lf 1044936275599491104) (lf 16712016057) (lf 16712016057)) (lf 954863185621057590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870163979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 100063074910262) (lf 15637717129) (lf 15637717129)) (node (lf 62128917192781) (lf 909801897828368392) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 7305739405685070168100) (lf 3482023) (lf 3482023))) (node (node (lf 24740957888517) (lf 1117015862219309152) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282388643) (lf 1117004865827602504) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 7453340366678639755276) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 14161240211) (lf 1026943867054456860) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 981902374027870294) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 7305793440084505690132) (lf 131407277777095) (lf 131407277777095)) (lf 3277151)) (node (node (lf 4228112407) (lf 1035927976698888244) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 6051207670890045292552) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913457) (lf 738675003700281370) (lf 62129856913457) (lf 62129856913457)) (lf 125353654517788))) (node (node (node (lf 1089541) (lf 117656804573256) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 9150548930943806783542) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 7453340380972290916390) (lf 3260687) (lf 3260687))) (node (node (lf 647199) (lf 3490021404) (lf 647199) (lf 647199)) (node (lf 93696104703966975552176150) (lf 1035947767908483144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12913153249393488019486) (lf 675621314274443284) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309887)) (node (node (lf 5838725143) (lf 100060390408236) (lf 5838725143) (lf 5838725143)) (node (lf 55531042021443) (lf 9150612001129799385178) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 7305604289999667413014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851)) (node (node (lf 2886000675) (lf 126450682888244) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 7453178234893030866952) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023603) (lf 747682206847385626) (lf 2023603) (lf 2023603)) (lf 123154631229484))) (node (node (node (lf 11074117765) (lf 981901276328181844) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9150639002936354357302) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 693631310576697356) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490077) (lf 8781559999676346351658) (lf 3490077) (lf 3490077))) (node (node (lf 1695919) (lf 126450682724380) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 954875278705459276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 765693303332274196) (lf 15369789603) (lf 15369789603)) (lf 3162443)) (node (node (lf 3825475605) (lf 136347495497772) (lf 3825475605) (lf 3825475605)) (node (lf 125908377182341) (lf 1053967664647323748) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016101) (lf 7453223278585886048278) (lf 16712016101) (lf 16712016101)) (lf 3539315)) (node (node (lf 10773348923200854310916) (lf 981902372551442484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724082885) (lf 7453223270889304653832) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 909817289648668704) (lf 2023655) (lf 2023655)) (lf 123154362794036))) (node (node (node (lf 1140924421) (lf 117656804786262) (lf 1140924421) (lf 1140924421)) (node (lf 12819226795) (lf 117655261069370) (lf 12819226795) (lf 12819226795)) (node (lf 14430134423) (lf 8560027917512914272268) (lf 14430134423) (lf 14430134423)) (node (lf 3195179) (lf 7674737348549831868472) (lf 3195179) (lf 3195179))) (node (node (lf 11879456905) (lf 123151745351708) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 8486484175180238897236) (lf 1564735) (lf 1564735)) (node (lf 127558718603460) (lf 7453232284685629177876) (lf 127558718603460) (lf 127558718603460)) (lf 3424597)) (node (node (lf 981871590588432522) (lf 119854284357676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 5682263782215928414216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207784521898) (lf 828744801116946454) (lf 129207784521898) (lf 129207784521898)) (lf 3489890315)) (node (node (lf 8486322024707295297670) (lf 1117018059967332404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 7305739390291907379208) (lf 6375989319) (lf 6375989319)) (node (lf 16510730430) (lf 936857579513495584) (lf 16510730430) (lf 16510730430)) (lf 963870381587218443)))) (node (node (node (node (lf 1335429) (lf 119852807700491) (lf 1335429) (lf 1335429)) (node (lf 15637880969) (lf 8633995060882726027318) (lf 15637880969) (lf 15637880969)) (node (lf 101553310987325458780586000) (lf 8781695088973470040072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 6789167522324991524902) (lf 3211529) (lf 3211529))) (node (node (lf 81000834017446539126980612) (lf 1117018059967332363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869924) (lf 1026937269984591944) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224209946) (lf 5682272796012252938260) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506487)) (node (node (lf 5704491029) (lf 1117018059967332380) (lf 5704491029) (lf 5704491029)) (node (lf 13356277955) (lf 1026938370301657174) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 891794096388620308) (lf 131407143526599) (lf 131407143526599)) (lf 3375461)) (node (node (lf 12819095707) (lf 116553870164020) (lf 12819095707) (lf 12819095707)) (node (lf 12101532530700077023240) (lf 6789077433839769534472) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7584161841) (lf 828746997589868570) (lf 7584161841) (lf 7584161841)) (lf 9329049628))) (node (node (node (lf 4630585349) (lf 125353386082376) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 9150566945342316298294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151123) (lf 8781316788803793485836) (lf 5839151123) (lf 5839151123)) (node (lf 3277079) (lf 7453277332776530870314) (lf 3277079) (lf 3277079))) (node (node (lf 1187975) (lf 117653515894812) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 1035951066443415624) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332689952801) (lf 6125012668180596998164) (lf 53332689952801) (lf 53332689952801)) (lf 3227973)) (node (node (lf 819742003734659206) (lf 1026920777309929516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042086981) (lf 1117012562409291866) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 747680004065984534) (lf 57731273498697) (lf 57731273498697)) (lf 3162479)) (node (node (lf 12013838499) (lf 963882476215304244) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 747672307484590088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135255098540210) (lf 7453250302382673575962) (lf 135255098540210) (lf 135255098540210)) (lf 136348502523948))) (node (node (node (lf 13221798021) (lf 1053958868151468043) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 117653516124218) (lf 7449485359) (lf 7449485359)) (node (lf 14295916741) (lf 7010456379322219577356) (lf 14295916741) (lf 14295916741)) (node (lf 3244321) (lf 7674674293757002055728) (lf 3244321) (lf 3244321))) (node (node (lf 2214731789) (lf 1008906378532012060) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136309) (lf 981896876469731404) (lf 66524279136309) (lf 66524279136309)) (node (lf 8634112179769926238370) (lf 882786895388737556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342667)) (node (node (lf 1261038683465875464) (lf 1117004865827602476) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1026937276495052932) (lf 1117019159479058534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545429098570) (lf 7453232285785140805654) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424633)) (node (node (lf 1368103) (lf 1117010363385823284) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 7453232278088559411208) (lf 114362968260804) (lf 114362968260804)) (node (lf 16577781943) (lf 909820588183601184) (lf 16577781943) (lf 16577781943)) (lf 7516618763))) (node (node (node (lf 79174032212100) (lf 1035947767908483083) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 1035951066443415610) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 6789167508031340363788) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3457325) (lf 909828286107435064) (lf 3457325) (lf 3457325))) (node (node (lf 1543675923) (lf 136347495497756) (lf 1543675923) (lf 1543675923)) (node (lf 11732412989545260630046) (lf 8486511196778003169364) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 18143888187405) (lf 123152819290156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 6272559592575707807752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833839) (lf 7305793441184017317910) (lf 61030076833839) (lf 61030076833839)) (lf 9328607260)) (node (node (lf 15637733541) (lf 1117021358502264884) (lf 15637733541) (lf 15637733541)) (node (lf 14027448519) (lf 8560117987306438590472) (lf 14027448519) (lf 14027448519)) (node (lf 991345) (lf 1044946171204288544) (lf 991345) (lf 991345)) (lf 1026920779659116598))))))
set_option maxRecDepth 524288 in
private def p28083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119c7278ea71ca13c8612e8087036e3cc469c8c5305d608fc33c86770eb21dac333866d0d0a3c847d74f4f813600140b44f21849603840db80690426355c0218f21050a075c29d821f1b213cc615881b7010e01a412e8f4f18c6092c7984f4f856206dc043806904ba0bac7a74fc584ba38846da8d5f18fa021c0c982eb020a092c11e867d0e3219340b4817b1bb53ebe034825d1f5e3be27dccfb918023f0e6bd814f1be13f0627a835c825b00cc01881dd1daa04b233ac67504753ede0428fb69f733ee45ef8fbf1abd3cce043808b047e06d47998e0685ff3db409d86410d6e0bfa7b6c4b11eda0bfa7dfc14f1bb53ee61338fb9056234e46b38fbd810a064c17581b7047e19dc3b586b105f53ee67dc8bb71a72053c6d24fbb8cee1dac35882fe870b01cc1c24fb984ce01a40428fb905d606dc7a7c23f1e9e19e27dccd671f6a2faa7dbc16f0c97192c11f4fb5829e377a7afc5b30bf1192e7af864a8d6f1c6435b4fb384ce01a47d94f679ece19c27d9c19305d63be417f866d0eb21aca7d8c5b50bf13ebe7d78d5f055a38b27d7c2b1055635ca36fc6b90dbd3b1e77c82351d8d3eb604180e1049e010c04d41e78eb21dac333866d0d0a075c0f38fab8a760a127aac0171eaa19c27a0cf41047d3a960478ea49f53014c7554fa7849e038477b4fa580d2079a31bc63701753e8e07d8fa187fe0362794cf29013d3e4e0398f929f3f1b0c30e461580ca022430a8f829f3b142c3a7872a9f3712f42124f7b863a3dea78acf1501753e661308ef89f2f03ec7ca46d98ed61b627cac08f04da03627c9c47902813e2e03280bb0c621da430e807d000e3bf2363c4bd096918d605d86310c6a1da43ac861d0d8e3e2c1b843c381220f0a7c8c07104de03627c7c395083d3e360328f8b801201f27c4c4671e2d3e1e01c809e9f070fa4032831d1f053e160328f83871e0dca7c0c6210eb21a1c1444f7f81ce0fdc2828f7688431ba4210463b8c7602ea7bec0bb0c621da430e807c9ef715741d74f718182031c7b84f79897e3ad27bbc3910c1b01943064f758c6202ea77ecefd03cd3db67b680ba8e9f1db43a785b09ee7016c0924f7187ba02927b7c4bf08493c5678a81ea9edb18dc35ac7430d693c1e00b80bb1e0e18227b5c7190cf91afe3ac86be9ed3041c7a246cd8d721b327b3c7190c993d967798f4c9e533ca405d4f638c6602ea784c2eb01763c240b44eb58176109475a86309ec3023407e8174893b10ec256849c8473021c11c46a58eda1a927afc7430cf53d7637886b90c5d3d6e04d8f598cfa1c643164f57811603cc79946118c221bc27aac7190c1d3bbe77781ae8e171db4385475f8ec21d7a7a9c63901751bd63b686f49ea30a4c1504ec585260bc233ac6751d8a0a0a798cf311df13d3e3ac866d1df13d36149829e9e97100406c4f49853a07527a3c0f11e213d1603781a1057e04fa79bc2931e6d3d0e11d8f4181763c1c33b4f3f8ed219d279ec0bb1e2a3be279dc7590cd93ce63ac86209e2f019c05d8f1702753cde14f81c705e11a8e3b786a29e6b19dc78d82848c531dac3144f018b623c0438f4f3380ae028a798c23b0cd63cbe3b586769e2b3c543364f2d80d23c82795c18902f602ec04e8f298c621da43134f118116013405146158d9a184605d86150c75181e33486710c0e184430e86cb1e213c9e31a80ba8c1b02ec31886350c0e183430e86c71e233c4403e4f258eb21b1a791c6710e321b2a790c1b703cd3c7e18e846b06ed3c4e78980ba9e3b026c14186291e371dac3424f1981220ff406c463d8eb218f278bc63d1e2b1d6431a4f138c720a1c344c6110d113c4600483729e1f1d0c3254ec79d8e0a0a781cf030cd13c363b486688c931dac32446c38ed21b0a785c0bb1e131924783c76b0c653bbe05d8eef0cb505ce04681729e0b041c09f463f8c7e1d0c3374f038ed21872780c76f0e993bee0478efa9dff184433847378eda1cda77ec6710176184431c4efb84ee09120bbc08d02ed3be60db81e482ef043c0bb4ef7850602ec3418eef8ed218c23a4c4630255185e30b87488d4302340bb461b8c361a820e3ceef0d4507160e281c70b7d3bd60b381809de71d74347c76d0d1d11b62e4836d08d93bc60df80348d331dbc34c4eef8ede1a32776c43908b13bae09c82b48ea31d442d84ee98ca61bde3b086f68c8f045c08a85be8c331864323470f8e1e1c7435547098ede1c22773c6f30dff1dbc37f4ee585423b8e34a86190df61162770c2a11dbf194c348c7610d213b7621d849c9db700bc01884de9db3173409c846e9daf09dc1204ed586a20f7a219c3b707bd10ae21580c508653b4e21b84569da30074018835a9d9f06f41204ecd82160492758c3271d613b2e0488403064e0f0a764c2851d8f19a4762c7690d051abe3b486ae9d8701cc1bf85dd06f93b063648ebf8e8618fa0e0c0cb01a200d20dfc1bf038216fa75ec07308060df275dc5ef091d3ae6036807e8e271da43894eb7883e1b0c75ac7690dd13ace2e785d70ab13ac6048840307793aa604883211d513abe039831f06fd3ab603683ff06fd3aae03680f900fd3aa61eb83fd07793a9e1ff837c9d4b09e41224ea383860902750c3a70ac51c863b687209d3f0e9c2504e9d838609d40fb449b895a10ec24d4e9b88263a5a74cc41508322b9a74bc36d0735) (q (ReplayFast.packedGroup 6 0x1a477e476180d23c523acc0df1e551d5e0278eb88eab096c7bf461587e21852303c06b0c0d192e131864a8ea703a47c7475187da3dba3a6c25d05111d2e0448f7a8e8f0fcc78f474580e63e8a3a1c3eb1f0901f6032807c83cb01a40f2409f8106027a11dc087047505ae042816a82df02140b7437380d60dca04dc08301350eae04483aa86e301ac1b8437780d60dda1bac06b06e905b6042816c83d301a40f441ed80d207b20f5c06903d504ee033813a875302241d443ad81120eb204ec0830139028604180a0847f021c11f43af81120eba11ec08704791cfe3b087508e5b1d8439647038ec21c0a34ec7610d391c8e3b087228dc31db437046518eda1942305c7590c15199e3ac86668e3b1da47ba46058ed2181236bc7690e7d1aee3b486d68d5b1aec35646978d761a5a340c6bb0d01196635d86588e0f1c7438346fb8e3a1bea373c71d0dcd1b5638e86d48caf1c7432b473b8e961cea397c74b0e5d1b963a586e48da71d2c36947258e961c92309c76f0c251cd63b787348d731ae43a3471b8d721c6a378c6b90de11b0635c86c08e331c643a247338e321cca38bc7430e2d19863a186608c131dac30446bd8ed61af2332c76b0cc916c63ab85b08cfb1d542d846778ea616c2309c74d0b61005e30980168c17182c00b46098c12005a302c605002d19a6175819304c60be2326c0691f3105a60c481688c7301647b84633811e3b5a310c05b1d9910360478ece881701cc75343bd81220ef2055c08b01550efe04883be878302441e041f780e207da120c08f0481090e0478242848b023c1224383811e3a8a123c08f048d0dfe039837e827f01bc09f414580de05120a3c06f028d029604580a48147022c05140a9811602a20a1c06f02850506037814082e302340b84175811a05d21c0c07307010df6039838286df01cc1be4331864e3af205dc0711d39029e13f8f4a800b0dbc0028e371cc23734725825b010a06dc6f880eb014e3c1464b40a79cc237c46e681891c96021431c8c0102aa344408380eb00de050c74580a704920cc470e40a7836e096c034823b0cee1dac31980bb00ff0fdc23c8e86800b0dbc03f80a7081637145f88e251c7e321c042819304ce0bac0db80dd047e19f438c864d1bc605ec0b480051a0209341988e10881709742058db518c636fc6d28083049606dc334440b84ba0214206840b17d632046ef80e7007205ec0aa8f1d19fe093c705833180b6041c037813f0286031c23c847708f604ac0df846303ba00d426a8330881701a40c9808504ba01bc17581b71eb608fc09f81430cf219dc33e80c101aa1d643b587190c4218cc3168faf01ce02ec2058f211f71102e0738069010a3ee401c824b02f601f47c383c5081610bc6fd4fb999360fdc23c8c989f5f09745e48faf16e13c861258004881b021412e8e2117be376c63e82eb01ce05ec01c824b081918c61fb80bb1dfa18c431987690ed61874304807d06ce005a782c24b0ce919b60378f04814f01fc1b780a71b8a2fc47128e3f010a064c175806504ce06dc11f86770cfa1dac38c86330c9a378c07280bb02d23404083806f028639941fb84791cc505a6042810102f205a2053c07f06de19b46df8e2117d602140c980691bbe05540538cfe8e93136c01a40a7820e015412e806f027e050c06080a7007e1d247264ef9842a3952053c0e7011611e47278e5307ee02ec3188769014e187403e838f071639441ee8e4c8cff1a4c338c74b0cfd19b603f836f0cda19c45db8da502aa332c0838055024919c612e8fbc8cdb021c12e806f17be36d46ed80e703260bac0aa8cf7020e04fc0a180c11c7619b43b586771e6519b6032863301760fdc23c8e388c83134c2bb407f86de01fc6e28e251c7e0214175806904ce06dc11f86790eb219b431c8c871bc6037c0bd8005049a38441098ef90556397203fc36f04ba19043388dbf010a377c0758639190205ec790807f06293c8601b80511c16093c78e407f80de3c84083813f018201fa790cc8119fe01046ef8dbf02f603ac0428f1d049e1ace1098e0a8d0b19b43ac86b305f9079e034867903ce19da338c25d010e06dc31c867118c636941258669847619dc3b586850cd119c60db808704ba0bac11f8f210ce13ebe070824b02f60012338c6790eb219b4034825d0ce23be412582ab19213d6e07e81070c963d3e7a7817b02f230da7a7cc6f02fa338a790c1b71e42092c1248f31842631d2790c25d010e0bac11f86770ed61a143348c6f01c200140be8f21009e338a002c08705d608fc33e87190c5a192c002809a8cd309743344f2198de05f46718f1b820e0492338c6770ed61a1433c87590cda01a412e8ef9055637a4334c0eb0505192e043819305d6192c0b4464184ba38846da808703260bac6ed80eb0c7231f4125817b047a19f438c862d0c9a3d3a31cc06f01e2013403f460f9e3619da206cf5b04790dbe7dc836f1c6e39846e68e4b1af6096c04281b71be203ac7a38c97049605ec11d867d0e3218b404d80431c3a084c0a88e6886df0dbc6e28e251c7e35ac042819305d6099c0db82b11f7608fa1b7c25d1e8e3f147908dbf1ace32040428193020a0ac41b78e0b1bbe05441098e4686df0384034806d0366093c02181e50ce219a438c87690c72183c31686410d0602ec00b809f02760a1418b836f081a) (ReplayFast.packedGroup 6 0x1dbc0aa814f19fe3da46b3476f84b606dc3b780391b211dbe0aa8c371ed2053c62940a181d602846408beb02f6084c3b780431c1530161e6809c8edf096c10f82131caa382c0d9824f013618ac31686671e761a240eb8fab1f49028664e80a10ede395a050cc9d006e06dc075825b02921dbc5b88b8b049605ec022823b180a3dac231862d0256028401883c506b51dbe751817b01d61dba751cf3101d60c9272bcb71174e01047b48b8a993b06dc075825b1b222dc479881b704b6092411d81e719393646075817b1b1b092c72b4d579b4a18c46ef46759b6a3a8c710440f800a3d1c2078bf11bc610860aa814f1a023da46b5440f9e8e00142078beb084233fc7b48fb51acd10860aa8dde881f3d1c0028f8f1b22103c07a8f8f1ef6001433a8f85084134a607a80a28843062407580f5036e0964043808b02aa053c659806f057e06840a284791a4a346c1fb87690a12029c694440f9e8e00147c78d9108423e3c7bd80050cea062406d81b700d23c147b4814f1b1a103c7678d569f033e0403e4f058312036c060806904b2021c7828155029e32cc15f814508f2119c68d83eb071e18d2782c1551a4510867a380051f1e10846c8cbb702aa332c7b4814f1a7110867c78f7b000a19d4210801d00aa3d140aa814f196510860c480eb036e01a42108d911ed2053c6c6840f042a355a207c259010e092401e823b1e0a19e47978f391ec6103c03e4fa38bde122a6c8c18901d601a412c808702aa053c6918cb3057e06840a28f3308ce11e438e863b1a361874366838f00fa00241b844219f463da4210814f1b2110867b4818901d601a412c8087029e36341cc85a1014a0f1421083ed1b1d3e8e7d181551a4d3e8e0c480eb036e09640438155029e32cc15f81a1028a3ccc23c87690a0a346a7c7c6311b493b2612d85030b2e3b247d24f7b9d4636d260cc46b0275108638e842097af00bc0ee46758c623a8c0028c191ef603c407a8c1501d606240db806904b2021c33a8f531ed608ec1248bd69ef7001475186311f0a30625ebcecf17ad3cce69183ed1a493066075818900d209640438c19018203c407a8b8b182a05e40a48ba7057e051423c8c0b182e0fdc25f8eee983306dc12c8f7b011603ac0c4806904b2021c7978f6b1ec63c445c58149174e01bc0d08f33182e0fec60c4f7b847609247888bd700ae028a790c57709a613740ee467587da305a318cea3036e021c33a80e71e4219d40738ea3036e096404380050c62338c7cc8de91f1e03d46fd8f691a9606440348259010e3e8c1248dd71eea3d4c3448f7b05113e8e0db806904b2021c11d8f2f1eea3d8a7ccc087036e18c4671806902a6352c0d08107027e050415484791bfa19346fa81951daf3bfc76b4f8f800a021c12c8ea3036e19d407386311f0a338a7c3c68905113e1602a80a28c6301a4080803b029605646a58de9057e06840a284791bea37f40ca86309eff0c646fa4f7b842a16846ff4f7587da37f27b9cf3900f93dc62038eae9edf13d41144f598c261a3233acea3036e021c7ac8c6f0496038433a4f5b8d9a0dca64ec21f19393d667a38bc89e6b166c1444f3384fe03641f38f53032a305a795c31906e53ca606d8eb89e4331bc12586749e3f06843364f1d84fe3c5620380d89e0b096479a823a9dfb1ba420f4ef9810e19d276bc3f71ea53b36383867c9d47376c0028ecd17be3a8c0aa8cf71ed2053c6af4ecf80aa04bc09280a3015600bc07a8ed503b93b366ed80eb1e8e31f40bd876f84960964043876f000e19d2730c043036a395e04d8f5904750c960438249036a19d2191c325064616fa359c1950e391a162ec85f4853b1a64346412d836a0a7411d81d50cce19e2002c005055204b43428e608d5f05f432546858d0a04b400282a90d5e392c6ef86b3059e391c72b815b17d5395e6408ddf1b7e05ec7668e0b1cae05ec070825b032607ac3378f0d0cc21a0c0d786030e99395e27f82171caa140c2828e571c9e101c70e46b39902377c6df817b1d9a382c3598beb029e05546b38c9719fd1ace6408ddf1b7e05ec3598ecd84b63b1e0708043049e1dba6bdc0511d71325e0838f728d5f04b40db825b0d0a001415486af18c6092c11d86790eab3cec32646af836e096c357823f04760bac1258c968d0b04b400282a91cc23d1c09680051af636fc7258beb010a064c6ef815519fe0aa40a78d6700aa392c12d808b02b6391c729868503ca06cc7058ecd1c9e1d5477c4e1d88f20df26bdc12d04b63d1c03480050552021c0db8ec7180237346f880e7029e06240aa864d1af634443358eff1e5e3d4c11d82491c3a01540458e8b07ee3a1c766815b1cd13b36083806f05860aec09584610b7e06fc19580349d8f06dc12d82a90c9a19ac3378f2f0d6a08fc1758da5031a0bf275ec68503c9192e080864a9cc339846e28e3f1d4f098c17581b7047e1abe33c82d79e760792167c2cf0b6e0b5a17ccf2306e508f634186af05f904b600282a91b6a38dc7108e2505d6098c0c9812d18fa092c7dd823c825b36d471b81931c42098c17580050552022c7a38bdf1f7e357c0378ddb05f205543588cf71e5e0154083823f036206d401a8e071e6602ac07a812c9d47056c71642ff83360bfa74ec0691d8d19d612c8674825b0084096476f81063c723b6c0831f4d1dae0418f288ed3))) (q (q (ReplayFast.packedGroup 6 0x3d4c77f8c010c990bb623c81431e62102a0d1c15b1b8e0554665814f1a723da46e6818d020e374c1308069010e0fb425f8f530c6e3bfc38b864d0552050c23384b680ff103c5ef826100d2021c002863900fe36d433d81071ed2068409f81411cfe37a41548479031e1dba03fc00517be103c176863904c201a40438d9100fe03540d1810705fe056c3168e691d16314c7a98eff0c9a3cb4154814308f23a1c282821b1d19314e1fd83f71d1e3a1c23c814306fa102c16182bb0a3e31f2316c2ed0c7201fc0d181071b2218b4600c2a902861d2623d85f885ff364413081b700d237c46fe82eb1e520fdc11f8df50cf23cec32682a91cc901fe6c8826100d2021c17f8107027e05041548f3d0c5a01fc745462d84c206dc1758d0085ff364407d8261036e01a47e182eb1e5208fc1f38f6b0c5a0bfc0a78d8f07f60fdc6c98d8704e61d14045842f18a60f1401c817b01390bfe1758261036e01a40438d4b05fe37f226ec4dd0e910bb6130806905da36d46008187034235cc0438dfb1ad637a47938f39041a086c6eb8dff007a0e6403e4c0185da36d431c826100d2021c33d81071ed2050473f8de91cfa119c0c78c008cf736d46b9867a9b6b09840ad8f989ae7053c1888d728cf70c446f442ed8c7209840db8069010e364433d8131020e36d47448df11d16056c1f684bf1ea618dc77f8f6b0e2e08fc176864d1e5a0aa42e582b502861a6c233847909663a1c24a85070e9d36d60db80691e523a9c154814308f236d41f683f71d2136d674a83eb1d2519ee31c81a30cf533be28f85250b7d19ee6c8826100d2021c33d8107027e050415484671d4e3a246f88e8b18030fb425f86af9df218da33dcfc31b22098433d463998ea34246da80fb0c72068415f8f45028a00a42ec80a70be918e66848261036e01a467782eb047e19e479c8dd501a6086c600815500761abc6ff8c6f0c7201f2600c1b704c233bc175823f0cf23cec6c880691e520f9c63a8c011e5a11e427f837c9bab36446778f2907ce03ec63a806f1baa05543578c6f011637f406c83fb04e638026eacd9119de3ca41f38c750cea30026dac069036e34241888d9119de3ca479981551ad73dd46fd4d099a1205640aa8de89a13338c0ad8d0899df34440aa8df098eb31d46a58155196531d60a5814f19c530066888d251a36064c1fb8f28881f2f7c13081b700d2021c0028cef176e2f240c4864b18022fe45f88151081e2e9a600cbb7180209840c4867b836e0bac11f867b0d6a098417d4c0186223002325cbc91716399c0ab8c750c9533be00280f717be1d5c6774d5f84c206dc6b541e782f6079a677ccef1b4a332c0ab8dd499df083c07b826104323c447a78cf703ce33bc6eb81571c3133de61b8c9102ae31ba17fc10505620bfc7db4c7586222fe25f8c2611ce92f7e0028db517e22f7c0328ddb02b603940aa814f1c5a33dc6af81071ed238dc71d8c7507ce0fdc71c847902860dbc798c2bb0586381e1958c7d865216fa63acddb03123ca400981b518fa381c7ab8c749e131b341b84c7d810e098c7844bf1800a03dc5f88ddb01be3c4463e4bf1800a03dc3ab8bf09e53021c13182eb1e812fc6002820f1c0e33dc0238db5036a2fc463e824d02fa026c31582190cce3d247164f059e063e9277cc717096d18e60458397072237cc6fa86390e893b5e1ff837e825b31bc6f4812d1bad3b3e0278f289d47338c06f8c368c9730043258b8a9ceb06dc6008d6b17f1399e5c581791791399623c81429cc7101c1bf4e618eae33fa72ec3ed0e39395e014813e9c7f180c45a4e25863e11e42054e1180de068406c4c978bb217e263acf4f18ea314c0bd8d4a98eb325c63a817b1bad378e2c585f49bab08646e34dc589a613da6d6c01b1d7136460c981891be135ae1758193055634067dd823e990f0aac7d94bf1809a03dc75c442186320dc2096c041025902862338140800b001405084211b8a39746438bf102b6378a643ce5d190e036c6f181570eae3402643ce251c7e06dc04282611cba3d1c6438de30312055c0a8817b1a0235ac0f38107034238440a08e65042e11e47338e630a0a0fdc3b44d5787fe3872053c1a100de029a33ac479028200c41b7412d849a04b2210c0a1000a19d42108e471aae2fac0ad8dde9b1b0c8c1af4d579c8e36fc042825b00d2377c075818902ae054467f8d67020e06840a0813f08f20aa47298e4f07ee3d4c3b08eff0a0a079472a81b3042e382a64ec01d1d71326e7d2801506e5326616582c50b7d18c67918374884319d40db84210496038477c4421814210846318dc71f1e056c7a38bb68843021c33a825b00d20284002863101d606242108c9102a2055c6298c370342041c09f8141055211e464d864d1dae3262210c631031203ac043867504b601a405080051e8e10840aa815b029e34246b981a1020e04fc0a082a908f239fc3b7c64d1dae39d2210c18901d6021c12d806917f205440ab8ba71716103e0d08107027e05041548479182e193476b8c0a8143001420780a11c7e378c3b7842117e11dbe6438e2504c237146f1817b01be079c1098e1083cf093473040a1881e001433a825b1aae02846df8c63036e1dbc6658f691a72079c0a78bb683cf03ac6df81b704b6318c125823b042636b402181e7043e37523b7c0eb02fe01046c640a18142) (ReplayFast.packedGroup 6 0x59c64f81390f62180424087b69ceb02440468435087212a43d94e3b86be0f8a66ecc6719ba0bac73a4d9d89d6365e39286929a630ba47258e7e98af0a4408e82a090430a4415047d58052006c09247c585d239fc72b87d50fd6171c16d80910052006c04787c5052204943bf811d05421a3434a86ff0df618044118c5710323a244108481103a04e421d846f194e32cc24b8f3298af024422c8dd30872207409688208fab0ba473f87d51e211de6048808f011a1de4320879b046a34cc66081491b351de63bc801b005602340ee879703a232f46cb81491a611f56014801b024a395c045808d18ce315c0b38e950faa059c014801b024a319c11a80910116023c0158e3b0c8204740ee887d03a2334c0bd8c2698af3ccc6ce8c410292315a6cec24b049a05fc6ce820d1b2d3cce045808d1846092c1268cc3041a32f262fcc4118b20ac462f4e758116023473a8cdc9e6305fc6974e47899613aa66bc78d110208d4633c08f1c8e319c0bd817d19ad319e723808b011e30ac0bc8c669e2317fc3cf4e3b9c761e6a775c3a70abd3b9e26582350ac13a26048808d1d111f36773811f023a1f32773c77902421e12767cc9f184205ec6504ea78b9a3baa73fc82d1cfe1e8c0b38ea3910e3a56048808d094d3a4e34a86fb1ba53a462e68139023e11bc77384589d1f04847724e8d85423a2e34b86fc9cff39fc3d14e89888612a2743c2351b7939fe3e18e7f011600a400d808f011a04943f3811d184632f41268cc09cff022c014801b011e023410681250fce04746118cc30496330273ace670562327c697817f1881395e0638e569cd314442df4e67811602346cc8cbf02fe3162730c23505ea158471fc73b0d51225e71f88969cab1c942744e53846a059c6e04e478116023c0468c5b1b3605fc660476f87e21dba71dc16711013686048808d089212aa66ec08b011a31ae6d08e3b19ba05f46354da19c8e3682728c08b011a367c62e817f1989393e21883e09c9b171c14a82df05420a7415a4c6582fe05e46324e4b8bfe20a2723ccc702fe317a71dc17902f630c20e4c1c9039616fa302c0690366181271cc3f5063a14241bb4e379ba20f0a710c08907e61c720cdc26703363c9a70cc0e101d62d9a705c19f02e138062528ea89bff101c1be4dfd84da10326fdc54b0a8e2b326fac5410a8a14f45644df3899613b26f8c3c9078e30ca525c4c9099e292a6f4c4070be919e61f5838f0cf20dd2307c49707510a0e29481f684730964141860f047108ee12c81b5049208ea6efc3f90a020dca6edc19d021e051a6e6c4031b99318e04c83d518c6060a6ebc48106b5375626484ea9ba710dc22c4dd188921292097c10902e104a6097801d0251373e13c840c9b9b0c9c1bf436189d21c8c39c435986b200841b04dc781ea02926dfc32106b536d634b829e9b4b0edc0964d938dea1c8427485ab08ad364622184649b1f0d442324d738bc211fa6b5c35109f5357e0e38f5099ff1bdc3534ce389a615c2453c3b70945228e26b803490ff02140448c6f08721c3437b845890eb135c26a803490bb110c25142f385e61c443568085010e33fa3edc27f0b210bce43a82f310fd1e660cf807685e7228c671885d010a020c45385f905e61aac3ed87990cae34e609181829a131a0412a4d0188521312671c8a3114e110c25284a30bf217d40cf827f080a16442b485bf111f04540b8487599c6223c042808918de128442e843b090221d2412c6a30c9d0bce042808705ee0bcc4124cff904a1f6c67bc29305e9338e30188a2999706f41214c818112021c63e48a78b9e17fc4534c7d8996159263ac2e90be131be21c84a098c71b9432a4c5380d21b2c7928eff1e4e30060078fa497e30c7c1b74bdf80b202925b8c6290d891dbe18e83910cf70dcc33ccf9f00f9192e033846b0e8e3b0409d463982fe026a318c4d90ae1013602680a48c5b09cc2008590881f06740878170835b17642fb41a3833a04fa096c449094501fe0718045079a027a03bc17102e6045c2514005800a01dc710807f17d6377c0ad8155029e391c67f8d67020e394c7b48e4b04ce03946df8189010a01a40d18c81007206b472882ed1c9e0fdc38e861d025a01f217fc0d7085d06b672983ed035a3df20d1c1071ca63da4725826701ca36fc0c4808500d20bfc72882ed1c9e0fdc38e861d025a01f401e81a2825b0e4409642ff80aa03cc72980e507da12fc31d86f1035a107c1e280a4835b0e3c1ca83991c9e393472a847908c63e8a0d1c20d1c1504b610d8e5480ff03dc6ef82191c8e055c730407b9eaa3e9203bc00517be01fc06d80b1025a01ec07280e900ee03746d28dfb18de022c0d18d091bd2054c6af8d4b1be2041c13880a71c22068470083ff027e05046fa82a908ce1424318864c834709840db80691f0a369463a8ce303460c446f841a38202021c175823f0cf2182c051801d00b20bb47bf8df2825b01fc06d812d176e369406f8f1118c504b603f80b1015a2f7c002812d03460bfc5e48bf117f206b40a88ba7020e068409f8141182e0aa4233864d1df219ba17fcecf00fd068e06d82191792037c7c28b70825b09840db864b041e086406d8eb9009a3a8c67b80df025901fe5ef826100d2021c207807f1b4a056c0aa814f1b8e332c69c81071ed237346e9818d034637441768dcf07ee)) (q (ReplayFast.packedGroup 6 0x54c6ae807d07d60c6430e86c306e134d6038806d00de34ce5ed8b9902a22efa673c5d505ca17c266ec5cf0be1335e2e78c7498f7048422e4c5b9eb20a7a04ac0951ba9310646a8c4118b6319e5c1815116e9316e037806d02ae313e0a48b9e988301bc46a806d172a2de40a68bc2920f008c00c812691ab23540ad814f02aa32aa46ac8d519b6054c65048d5829605646a248ab80de01b45ba807116fa033c0668023004a0c341208171170a2dfc5bb82b11f6504ee0f6863f0275225e5d48149171922060a5814f19cd21f6037806d17562f340a48b8e90f717542f848578b9e215c2f78c7490df053c0aa8cb490d73a2c7a8485781a202fc218806f00da215c6ba8bfb029e37aa42bc06f00da215c5d481511795215e0ad81531a992156039807110a31344299484f8aae0d7a426c0d1017e10c2167c07100de0c0c167483b8242374a41cc25b0ed1181e3038fa4904706747c9481d836620661348fa49017107c7b986ec8ffb07041bf45898b12136429647f986420ef23f9c5db0bed1fae24b816e8f7b0644082813a8f6f019c0cc8f528f630cbc2df412d876204b23d6c4050ad20cbc1df47a78e6a1a322d4c5c30b8a171c2d485a50bfe1e9c39e86ad0f621eb23d9c16305e11ec664b868505ee1e045288a090b0e0bbc52a823512851e9e3d387ad8f0228d23d3c6850f5a1e043d388e48f5b325c18186850af2294451e8587025a29541d1855e8f4f15e43c08a511412161c0b38a551cc2250a3cdc68d0d2e184c3b384e30bd11e5e3cb811d0242241a3cbc8d5023e273a3c9c5d70be90a8e19e845d0df21bf4392869709da16b4151478d867a1e2626584e88f0b169c2d48ee48f03176c18185f88eff11242518dcd08fd1dee26986410ef3373c2b84775876e0f8a1b0c4cb06c2157a3b9c57b099e157a2cfc059015512be5ed8e29071638aa064c4cb09d602566da8728800b001404a8e4b1059025e782807c812b001404a88230c0620a204ac7eb1cae022c014801b011a12143bf881d090e20640938096800b395c3bd80050192121404a87b10eea022c014801b011a121c09387ad012f047c09c8ece812b1e942428e57012a1e2404b879b046a02f4014801b011e121c0938eb90272329c6b281591735025e2428789017a024401680290036023c3208797090e1e1409387811d720d7c09c833d195e2e8c0ac8d6e812b1e9404b8e57012a059c014801b090e049c3b940958f4a121472b8095095e08d42cf84871a62395c04580290036049c74a886b10ae213c04c811f027230822cfc091011a129c440409585ee025c04a44af890a0a5417786a70dee3a54435848710ae08ce08f8dd281931dec3de87a51cae3a8c3e188b50f460324047802b011a059c11988af046a36ec69982af055a36c46de81f7095e370428c82051b8616646dc44af811e023411a859f061e36e2119c7c30122006c047802b011a1904450857709b2212445485590a7e1f9c0ee81d11b5d00163de8005112d020617b85f6800b001404087a5012e1dec72b82331d12120c2578788846708cc3c986030f3d08ce04087a5012e1dec72b80cb017a00a400d8233024e1dcc0b3887b10ae20ec0d4811f110610c420c8ce4895f02343fe886a84671e9404b8e57011600b400d8da10f62215441c87a7109a026419c835b189e32341578c7a800b024404684a701021dec3d28e57012200b4014801b011e08cc002887b0f1a21ac44084830c82215c093883b06be21f40d4811f067a337a002c0970122023404780050052006c24b84af024e1dcc3bc87748ee702340458c411cce39441578f31193d12be05e801b011a120c43787891d7206a44288d9f055e3662119c08f011a156c11984af09061ec44378789046a059c0d48d9a895f025c05e802900360234257877502ce049c75c87b710a20abc73344af846a00a400d808f024e319c3c987f9097a13046f042338052006c3d9886b0906049c66b4097819200ac0fb87f30ba217c204ac0290036049466e408188ce032c74a877b0f4a395c05e802d003602341b78eb9101604e442880810f2612b43c64081832a02440458081011e059c0b287b30ee621ec25781a91a82310c6a58d49046208cc04a8097063a3c1a428cd351a5e056c5c9480b827235dc6a7815b17551ff60b38dcb1a760abc6db47f9819602f421847f3819200ac2aa81f68f4f032c05e80910116393a3bdc77b0ffa180c405477b8f7a20443d28e570ff2121c3f9877b02ce1e9c05e80290036023442881271d72047c5bb8153193d1fe674a87f88f7b1ef42ff880a90a30244045801b011e02346dd8c5d046a09344028f211b551ef63d287bd10a23c447448e3b0bfe316c048808b0036023c04688830fc222ac0b382df1e4231741268daa98b717fc047808d18b538ee2ff808f011a08d462dc7e105be36ec0b3888290a31ef478887a51cae3a5442885ff011e023469888831156059c11a82e11b7521462ff80c90122022c047802b011a2144441809902ce316c620823503ee22ac2c385749a6302440478641011600b400d8e3a98b315e42fd4c4198ba31041578c588cfb19f43eac6fb08ad1f1666d8cc502f630ba3dec5ff0f791ede3ba808d0f6e06a46cf47a59cae0ba473f87c51a621e9c3d2829505b61f543d68e751d1d1f5674487b30f4a02343ba87d5023a) (ReplayFast.packedGroup 6 0x21e45e3806d178a01b41c48bcf0f56086c5e047ab80da01bc5ca846b07122f3c10a8da31b421eaa5c3cdb916f7020c12d80e10c7521e635787c700da2f0a357c87909761f1c03c888100e601b40c786af17ee2fd41fb838717f62dec5c38da316dd2e1e31780d1017e01b403180230106037c022863b04ce10bc5f983c5013a05ec7058bb296f701b40398bf700de2e7c23583f71b711abe3e3807300da1abc6cc8b88920f01cc03885dd0a651abe44080790f8e1aba455c06f00da2e8c1c38ba88f730e34636434380da0d0c5c646af80de01b43dc86af1b322dd23dcc06d07121ee2357c06d0d5e08546cc8b908d5f11ac26283f70976006448388ab0436371c1ec8d9900da2e045c580eb01121aba483c06d172230245ec84fd120e12043d587cf03a221c2455c8ab043601b46cc8b80915701b46d087ab0f7336645c347ab8f5e370424084fb0f560cf43dc48798f8e01c40368023003204945be47c78f8e21e4039806f1b3222460a78cb090f301cc0118019024a338220dc48f08361232430c24f013d212e3b18db68f8f0e2c03c806f1b3232bc0a78cde8837118420d407980de009c00c8cdb1aca01e41ad84630f8e212c1c888911971212e013801906b6118c45547c799b617bc013801900f20d6c23188811aca034405f806f0f8e212c1c7842f196a11ac43c85ff10ed212e3e38019004e01e4036835b08c63594440806f16ea11ac42580d1017e01b42178877082a2e323e3c019004e01e41ad845f00e601bc20dc5d908fd01e66c1807883c301bc036818f03322e5203cc8811aca336c20d81e10f8e01e443083911123053c674486188d6066425d83f700e201b40318b8d16fa2e441eb850517161d1c77c86c880f322046b28cdb083607843e3846b09760fdc0368079171a22441ee8b6316f2037c357407999b622046b2841b0f8e11ac0cc83f700e2086c430889b07ba0f6c67c8d031a46022418e80789137053c6124861878a1f1c0cc821b042a218406e8039029e01c40318cd506d6334a430c14f19b11f1e03683c500de2dd465a839107ba32e46108ca1031e1f1c10d8ca88f8f01bc0368b7501ba00e41c88cb900e23294031836b0a6b085465141e188363594440806f03c211ac4268cb483c3106c4408d6507ee336c038806f0f8e0e4429a884d196a33e40cc886118720f6c691831d0436340c044807984b6039c0318f2700f23c9462083770026078478b4861909a0f1443080dd007201c467c806306d6226a29ac0d1017e14d23e3c06d109a2e3220dc8811aca0fdc66d806f00da0e3c1c68b75172211ac3e38351083612ec75d441b80da224469a806f16ea06641e28063083618440778d328c231844211441b88361aba448c08301122d8c1ed8b8a8d5f01b469a806f16ea066403186ae8f8f35941c78cdb071a01b45c88d350bde22040378b7508d606640388b7d07ee009c00c835f0f8e224420d855909fe08546298b7b06ee06cc00887689123224424088768f8f336c6b2838d00da0e3c5c885ef08321f1a6e1c1b303c93706039806f0b7216cc23f4d659b0635926dec0cd00461a826ddc6fd0d2e0a9a66dc1e3120e118c66d806f195601b40a78b829b731c6c25b4db78b5217a26dac1b70ed136c60e882a71b5f365c2774dab84c23cb21b5c25b0366093c1b54da3817e0064051436b8ed6027c1b5862b1e763e926d0c0cf00da00941208da116d209245b54da18496093c5e84d9b8b0e17da440c8811b33008c00c81249b07118c4834893912617fc4484d6580e601b45c4806f1962053c67048819aca01bc4408cb69acb01b45c74d3580da01c45be825b1a67086c5c04d178bd2184c3ad4c6d8712301a630c4d109f122662a2854b1131310612d80631ea63bfc69d81e48a6b10c469545318a6a16cc298489b842a33c2430c21b1a052166008837690af215c6d1817d18d9215e0bf817918c1213e039806f1a92052c67048418882363a41fc41902661f1a41bc1b3107120c60e884ee8f8f1804458467b802a001c33d477180e601bc0368bad071a2e9220ec07300da2f3c1c68bc688231324274413399ae17bc1678132868701cc1a1838f072a345a1a1c07300da2e241c38b8683c701bc0368c408267335c2f7885700e601bc09981e306860e3c1ca841102b2054c65884631afd1046039806f1ae239ac0a584631a0d0d0e099848319ae17bc03787ed106e04e46bb83378fda0b743e341e399ae17bc038806f00da34cc099848319ae17bc037806d03c61fb441b813911362e7a0f1c1330906335c42b81e3083221dc403813900de01b45d541e380e601bc03687fb10da04e45d2836d0aaa2232099ccd70bde01bc0368027003234d42ab884f06be04cc3fd883d10b20d0c4444133804e006442b855706be17bc037806d00c6155443087710fda20c441f884103c60784421841d0822226c5cf8bf5026a04cc19b489b80de01b41578baa90c31064037806d10c2201c44d8343867a2fd41578ba2866f0d0c19b8f06909f215c66b85570bde009c00c835f109e352e41e8603108534ee09a81331e0d213e039838f072a39ac0138019109e054c0378d829a6b335c2f7885700e201bc01180190912119c69a8d3b1a9605640a9812b1949352e03880270032213c7144d3b80e201bc69d8d5b029e376269dc03f072a03a4039807100de)))) (q (q (ReplayFast.packedGroup 6 0x3a2c22b4b65865e0f0a483c45b11571bec39348a584f217ea0bbc19d02ed22660e684fa91031d7434786f5054216bc22c487d889a16fa43cc44d027a35ca43bccf7038e3d32439c36d0a151cfe39f87390ac921c619e8ed290d30b7c41048619b7611720e1c1c304ea090a42dc5cf0bf121563af8652909f14ec04a480b81d2202a426c05f1f8120fe0c98f2881ff101407f404781d6011a411c0ef1e69066e034819a8cf303a433c464b8332192a30ac0e90c29206602188608fd706543f547f38a7a37ea3ecc0e318091efe21b8e908c73010431c475181da1d423a6c0eb0e991d2e1f8874a8e8f01ac3a3413587d204d23d7c041173d1eae08788228f1f14ec6ea428384fa0a0a0d1c10f03451dc613b840c870709d41c1476580ae07723acc50907b11cf6042808719ed1abe0e882548cf7155c66b466799020744684873c8cc7022404385990ac518ae30187de8ba315542e88c748c130c0c3f946078e3a00441b8460589a613e22f6c0f5015111be20282790ada16421ecc67b0c0d0dae2a485430a9a2d521b3cb0b067e2baa1b2c53b0a92151c5674347959637d456341e18366099c0f2404d81e201320eac4430949058618f840a826b0c6c1e383a88207145c73140ff8ada38da025c04b0726139c1a340cf821e3d12066c4db076a15c203dc25d01de168475a407980b2028a031c0531d7100ee2848818804b00ec03d883f01a202fc0128333071610c44554025807601bc036807b107e01e406880cf017e01c40318025019a2e645ca8161174603fc5d4842d11020f141eb8b65174e01041f8831d173e189c35d83a9075612442ad8dbd17261d641308243173503fe036807b00de03fc6d18b6481ff01e40bf878e819b01bc08d838f109a03fa023c17f109d00ee03d8bb3107e01e4023810300de00ec066818d031e0c346be40cd80de03340118d4f032a05c4697403b87220e2c01d806f00e2018c0aa8d471a7e35446a7888104360fdc6218d430106037412d8f630c52199410a8d3d0366093c427811d03a9040e037806d00f6368c6048b6500de01b403d883f17662eac0f083f7172a12ec03c804101be05fc081813517590b5e24b8ba6826b01b403d806f00e22e6441f850507ee2ecc09a8b97106e0c4c5ce413580da01ec0378071173220fc1fb8bb300c608345ce825b1ddd040e036806f00e22e64031821b173a096c7b18629109e08545cb404780f604d441f80a500de01b45d4838d17661dc42f7807904362e740388b99042a2e5c0d98161008e03bc1f58063004e00646d18b65049e1efc08187af1bae12041e2835f10c21384315866703ad0586067806f00da009404382411735040e12d836d06ca171441c8fa50bd219ac3ad87650c121bfc30c810302c2063c2374135907e01ec037807902360e3c07fc86f1a99029603788ab07160e3c6c0407b80f2052c052807901fe2ecc41f811b00e201b40a482d7026a0d9c5e28bf3177e370418c804907122f041b5825b18121abc03d436785ae122c232844310f203440368027179a2fcc2358bc110d236f45d7849717920ef41ec836716cd04d616b813509190b5e03685ef06d60e245e24135823604d41a1848e826b01b42f7884d0f55029603c814917660b5c052883f026a01e220ec43908ad04d608d80d1017e01c4036806302962efc5e5888104362d9c5e080411c320d9c21683c502690d9e0368071177e018c25d887d03320fdc2358b8685af02945d9883f00f2046c06880bf00e201b416b814b06d610741b385ed177e2f2c28288a511320d44216848110e611ac43e45ed804e00642f6835d0bae21522f6c4ff0296046c038806d00c62efc5e5888107ae2d9c5e4887d06260fc43a3819917821b345bd441d804e00641af841d09a2215448385ed09151076038806d06d610742828bbe883b216c09087d886cf17b42438483026611ac1b3887106d6152443b436b80da2f3a1b3c0d1017e01c4036835110aa10b44398c1d0a0a2f8216bc14900f1029603c814905ae20fc5d98079071e02fc036801916ce02941c7806d083a0d9c0238c4086cf01b41c78b6707b62f2418e808900e22efc20e85ef04362f0412d80ef07d603fc031836709ea2ef40d986091a7619ac0f24367811201b40388bbf04362f0412d807b80da01c45df80630ab213fc10a807b17790b5e03c883f176601041c7806d05ae0f1420e821b17820e3c20e806d00e22efc071806302690b5e0138079107e2ecc02080ff00320d742708083071e01c40368bbf083a13d410d8bbd178206cc12d824f03ae198c786860506ce3e9209ac215177a06cc12d886106d618ac09a82d680f706cc03d4c41842a2ef2604c083010e033c03680251b4609045b54bf380da2f141c4821b179d2f663e7836d0fb12ece03c811b03c5220600c83dd1b8d213e127809a907f01e441f811b109e220241fc07902aa22023c7c78f097e20fa5cfc17f01be0272440c06d00e601e40378ba502922f1a3e3c4f70f7316e423246af842a13ea20dc50504b603ac62983770022005441c43438882119203cc0d10d5e02fc21887c700f201cc036834317ee2fd41c38bfa868701e43e383430f7217bc039806f0d5e106a43cc07300da2f145e58387178d1ee6039806d0f56300c606839318211eae3dc8c09070e3072357c7c700f22204039806d0d5e) (q (ReplayFast.packedGroup 6 0x3f8e201832707093f8662983731f9f00447bec0150ed135762688d5c9eb70fec2c24f21876e12a2728c107028536260d081449b07048c410495d92ba257a6b9c29105be32024aec5ff12b9358608f845c9abb154c27c4cab80ca3df2025c3c70095306605d852b0be92e66047827501b1224e1f8831d06e10406080818902d522361228241039615c2444c199183121ee0aa814f195121b626985728da31bd4368483d85ee17e23fdc0e700f91f5e2b683be8cef047465540179eb6005a052c0a5112517560a58149179d11a6149861285cf0a4479082b6814b0b9c038806d0046006441e8025014a11a44368483029a054c0958b7c814b0b9c039807100de01b45cc8d5d072202946b04469907a0094173813300e601c4036846b02a62f72173c13300e601c403787d710f61fec2ea82e719ce0b5429c85550aae16f4147888d111220f46b984c910da17241b684690cee1cbc728850a90f71f5c1578fce8faf034405f807300de01b43eb883d086200940528d89174a0e540ac8d7f1b0632c2052c0d1017e10c441e8555111a155c0138019014a0db41af848310d91f5e3eb887b1f9f009441e487b85b60b7443d87fa85b301cc038806f0bbe3f3c2dd82d89fb709e474ec1c90485011e02080469047097c411481981c2206231cc0df0c7108de11b8e9c9e47142471c8f2303d5287e0288ef09007200c262412780ba3b4409348058b9e17d413f885a90073f6c7f08a1f0852109c40288031fb2216a7f0cfe114aa3f8c1e2842f0bfe030c52b8fe58ba216427f1c4011fc3310c7ed4fdf82463d427eecef51dbe3d427edca570bfe2952774c439023e11647748ef49fb30c1c18280d88117022c04883e29daf373476b83de9faf16d42db81189fab13541a784f6973b05540a48b9c9fa7149c2df4fd18872116a7e7c5df0a65094611a8250989f23545e18c4f17051e9e3d385609f8f1a5c3b385e89c7b0d3c704c44508c931fe71e8e09049e31fa7d3c0911f8d37d67d38df49f9b08d4177442d818210b27e5c19d02811f6602287d89f9306f41234fc7864200d2517c439086e28ba7e2c87d12690cb619683bc85a30b5416881a10281390e7218be90716391224ac6a50e9e12541784fc385aa3f0608985be90fb26ac11a89fe8bc3178443e467d852619f27ddc2971f753efe15d85be9f7b11ec23b85be9f770a6401a4fb9882a3a5a7dac29b0b7d3ece02e812a8217042c08685be9f5f0a4c1488a04907f06dc41f4fab889e0efa7d3c5dd0a5d36be6d7829e9f4707444a14f9f8bfe27f27ccc98703a227ea405c3c710153e3e18f83809f0b28042a489ba9eff132c2af4223845235ec1114f7b8a7e2d7a423c025108d3dd621c8437162d3dae1488ee09e930cfc7a44f5985ee325a439c57b10e5108e7ae84229eaf262c0e88a009eab14fc2e88b389e23132c0e882911e213d3e780878e9e930cf454b4af3887210ec5794f418852109c06c4df385c60b844ca4bcd83a22f346f94f358c0624ca3cdc5c70f350d2e1a584649e67180c5ac4f319eba107a796c6bb0c4d2e1e5c38eee8f370a4416f86130cfa1e6c3ad829f09ce17a262dc29105be316a794c29105ba3202790c29d05413c5631b871709650a8e09082a29e23184c38f8e469e0f182c1fa86db07513c1636a87269ddf132c2b04ee584aa19fc1534ee183a20322322c68f0c893b6620287b107853b3e0398f1488a700cc2294ebb83a232ba6b2c7270daa0e8224ec43b095a359424e4eb5915613ba3c4c33f0f11218609088609d4704846024e91886e19f2216c0d508593a3608981428897112c5d94d4f9a9e126a73fc5f10ba6122273ac6f70839399e17b885a9caf10ec2568ed89ca315e46214c8182423202727c3391da5392e6ea89f29b9f18046e74e3b8eba17a270cc6e50df1382e00f803306b537ee2e385c3145137d61b785309bc310146214dd58c0628026e7c5ff13e1372e267857b0ac1371e2e385c5132137062a6854313f526de2a689b69b7b26cc2a689f09b7711045d94b9f973e0f8a6dcc3e301ea10c26d1c847101a0b740124da186420efa6ccc5330a5e3606203836e9afb155c66e4d658e1a1c0c76c4d4f8e061c326a3c11d10d1350e0d481809a7f026469a4d3d8b5a0a9269dc05501e6028a684c29105ba0a7a391c6910e460a9468484ec9a6b0a4408e82dd1dc2060a699c4d703b213e2697c5dd0b7d3426199811b08c933e615587390e5a14323eac44300be016c23247898f121f543934cdf8242116266dc33f1b25336639986ca99ab048c5e48df2978b2f143934cd38baa0b941684cb58522172c30948a38b86265a1aac4fd09f20d544514caf85220a7a652cd97054d32862ef82d483e7177c0f94c819d1a20ea636c53f0f19310e2e785f49883015c0554c0985220b7c14f47b1865a1ec2602c2a1178a1a521e9c09907a52fce14882a497c316d42524bcd9b2e0a925e4c7270e521a5c37d8bc9054907ce0f98532979316bc22d4bc58df61172159c2f70d320aca5e0c3fd077d2efe19f8ed2977b0c9c20183be904b209439e4bb38bb216fa5d7c3fd08612ea67a882a10522281a5d3c5470a9626e25d1c5470a9623f25cfc3c307fa0f925cbc2df14992e1e39c87230f112dee08481248e1f1c3c17a4b0396f6180c2ff8b0296f72c043008b1096cf00c4010812a88af) (ReplayFast.packedGroup 6 0xf52454c43b196907ce0f982e585ca001242bc50518250b9629c8ce7115222d42a1884883e70014172853909a207ca161c85705852da65b58bd116d209245b64bd1849609345e94bcd817a36b2450cc2709ce30ca3d2c46306bd0b9629c82e519ba2282172c8a105ca1e92450c8a1116a15244244b6b96d62f441278be691eb175c26c88f4977700cc018829a8f730d443dc8d6a976f0ec42514091811e02443204bb58c0217fc5224bb1836607a25d5c5ad053d2e8678084e8972700547d24b8f954a17fc5534b8b824623fa5c4c60315892e16485812111b52e061498b7f846a0bd25bec4d90b0e15ca5bbc4ab081e11fa5bac10b006902062bc808091eb161c29648918b0e310a43dc5d70b0e14ba439c54310e5213625f81ae8edb019407382590c6d1d6612e8ec6850f1d64143817d1b3d0436084810d09491d660bf82868cbf14147f0465d87f21d6206ec0dd00f9196e13c82428c170ffc1be43a59fb217e21b4c33b09d10b5e2d7847085870b0c61a42cb84063fc2161cce102f63322143cc6902f23172118c17f02fa36a204dc463013508be017863282d300bc092410582160492080c1c90481026e22f810502ae037c7f78287097605241658481010613140b0809b17562e94627818f00d60fdc0d7865d0cb61924389871d02022e4c0b4879917420974189887a82d3063c1808ea882032eac0b181011c020b5a04dc481098a058422f810502ae037c7f78287008212ec16580831f9638041178189035e197432d86490c5204040b4809d01360b0c1b4806b0e3a08c45fc849717f90da6607849718150b0e1d28c1707ee302a118c25704620b0c5f6849717d50b0e120802f03920b0c0a1422f81be3fbc2408fcb020a0b2c0208287010612ec5dd8bb5176e063c035831d035e197c32e865b0c52388404d82571946182c0d8822f04822ec2180c49109690b2e0aa8105898a12040828189031e2dfc7e58cce820b037c7f78287020a0b2c01c84bb035e3dcc32f42cb89022e3c22f816111e62e242358b751f962ddc0ea8e01170a23d2082c0df1fde120414384bb020a3f2c22f82cb16fe06bc180865b16ea2e3c38983f708d612da180c2cb072201ac7e580df010606bc32d8369029e32dc1fb8bcd06021c721b4c39100d63f2c0b080df01060da43b6871d060211ac4268c671a250c066568c6719710b2e7e5816111210416240816101be3fbc14384bb060206240d7865b0e2604140ea8d1f1d52346c1f98c6a820b037c14384bb1fde12041808189035e196c3898105097607545c78ea907ee31ac5c54105820a037c14384bb1fde12041808189035e196c389865d0c920754754814f16fa0b2c0d08b81028203f40b54b7d831232dc65983f718d5041606f828709763fbc2408301031206bc32e8649194e2df4654810502d612447548b8099532dd41c88cb8994f037c14384bb1fde12041808189035e197432481d516fa3aa45c0816b194703f43c0814297032e041c88b8f170b125c5c54b819a5a125c6934b7d80d6037c14384bb031206bc32d8fef010607547548b7d171e344c69283f118ce1c725bec06b01be06240d7865b01060fdc38e8ca3170a09741338b81040a2df2651cea901be06240d7865b0e26319c6888c6b892e12d2633c25d04ce098c633821b19e60e0c67d4c67862a08140ad8cf48603058406f808309762ddc664806507223344667818f07ee06bc32d871d193e0b2c663826704c632fc1c18cc0859701bc0d08d8902820afc16382c505960c04014801d00623f0c7a084f106b92dfe0c7818b196d1db67e5816101be053c3b6484d9a5a11ac690476d833e01946588391197205cc25183d706423684187884d1952328c3b68ef716fd2f360cf8fcb00ca037c041814f196e05cc24884a309660f5c6d08717061e18dc654825916ff097c653856d19750a1e23184811fde0a1c0bd817f061a319a143c463050e05fc0bd8fef0902319a29ac3d71ff10a1e189848109763fbc2628bcd090e118c0b08c6b1f9605fc29a8cc31122063406f808300d634545ba8b8f17222e041fb846b04ba1c7465e868307062dfc12589710a9a0a1a68ac3911a1f053c65c4cc3970a343c1c88d148a6b12047e5816108c612ec1048535170a053c6564535912221ec29a83f7171e053c65b453584ba01ac0c680df010632f43b68534997b01ac0c686370e2e053c5c78b7d08d60ac42598f1709223d82448c891171131ae0bd817f0126333c5bb8c6b1992063c1fb8065072233447f9821b19861db410a8cbc9fe7097410d8cc2979b118c262817f02f63fbc199848108be121c7fb835107ae128c5e68a6b12ae26ec56a8acb1fe6319c14981d1061a213c2fc85d7159d2f362ff8ab112aa29a44dc8ac915723fcc2e28f51052607445e6843b0d1a21dc5688613045a131c2bb4ff79fee17fc54a809912a93fe606080d5085d36861fe8da09fef255c04c8a969feb05c47f6c01d1fd9331614a82f098cf3fcc6338fcb19893fce16d815b18ce3f2c5bb4b9d82ae319a43dc87b173a2e0264fcc9f029e2dda633c8d518cd3fc616382c106293fbe03180f9098908e60da824904710c966168c27064a30aa7f6c03106b93fae47285ff11cd3fa60a48151185d3bde043825904923bda623cc4705563132360c6c10c5d3f2e0878fca9fcf05140a180c11939))) (q (q (ReplayFast.packedGroup 6 0xfcc61b856d0485355e61d83f31b9a30da03dcc2500f62d8c10382031fd230840d0831480f7061c0a7809702b603946108c3f185e06840ce820903f608046188c23187630f46138c2d04ba021401e8e0900f630e46ab8c3507220fdc6554d578a52355a03dc06507320fb403d4e099876035406084bb1c11389606a80c1086138760758c249c1312fc2188c389be3097c6f84e01897608f62f1848c812f30941428097187a056c617823d17270824614423d81aa0a1404b8c3d029e30840ad8c2f0bde377c61a80e5030e01940d08c3104d6067461180850c6e1c5c7a987191e4e3cec7928c3b047a3d6c2ad8b9308ce38025c9cb9306ed380661d8c23030e0354246848b0976075425a8497186e0f0c1908e089bbf11e45f8836f09161a0e1948464847b13fc2848e1d1869025e11e8c291b5a09a40c38c2501ca389404b423d80ca01d40c3823d1bbe30840ce8c23184a0214072815b0e3a30bc3418e009c4b0e441cb8399186a30cc7128c38851311ac1ba423d847a067c6128c23187602140a78e8916c508f60c38c3104d63aa41058203040e309461e8c2d185e165c07582ad047a0a22754c89b16c53a261fd820b040630f4616825f0b2e03ac7c387b69d0f0ab4734c201185d38061008c2d1be3165c1444ddf96c609ac6edcc311b6b06846d6cc251b53053c6104da184d20f9c2c14d9f880e0e1262ec0c7015e095c07d8f910e8a10041fe8c35187e30dc280820316c607e462e8c268b3b07e461340e987d600f41cc8c170c4a1bc40748c3b0b3a3e6a6aacc2f1a5f056c6124d2d82a62d8a693c5950b3630f4692c2051859153e61983190a9d1b5e101820b185a1b5c61e4d23871a304a68fc151184934566168d11843a30f2679c2ad184a062c6798c290366099c75e4cf385ee0b6c10183148f7b081c6174679872e07b61bf831f186504ee06385050a0630d478e8c3e801f065c03382b1001a3c9c78b8f3b002607b2006c00d001e04ea31fc087036e20e230fc1ed0c7e1ef2293cc3f050b0fec61d41b5810e14a461a806b0a3230f406d80c50182030c05e81b516c603e465e8c39184a30b41f585a104b209246538f12836b06d40e68529186a146461e84ff01b6031401e839100fa1dbc30e861f0c4630dc79f85270cca1a246168259049208ec0eb82850ab622842d0832118720f5c1df452781f630e429383eb07de30d42948c3e8a4f309407d8c3901b6030401e84ff010e33cc61a867908ce34441318265186230fc29085271a2a308468dc46b1875345616381471a2704447e04d1180ca053c38e8c21031206346118c31058e376a679cc2501b601940438529187e0994653871c99db03ec670cc3919b30fb461d4ccf9e0601f2664c14f198f04fc6104c5b88ce11ac62d487984f600bc08a88790b7e17842ee81f690f300c4017827b0a4207dc731887899870fb47bc4cc1862230ba65fc55b048532f603680f701b132ee0c6825d0e3932de04382631e4d32ce2c881ff0ab60c92656c25b04c230b47cb8c2a858330bc1608c2098d731ac6518c3a98d703b403583e9011208746168c4518d632a67938ca7831e30ea635c3e91e4a224c23380ed00d602246228c3b031e12fc235863718421c5c7e58c6b1845311612d8c449947309425f818f01120e3461e821d185a03b41f5806b042e082c6138c290366096c41c863706da3be264fc25b07d601ac07780c5080a30ec61b8089184a063c25f871d0dd2327c1c380631865327e1f5841f00c637c2633c03d182d317601e876e98b7051c6104c4f87ee30ea5bccb790a121b2c77f881c989708746164c45841630a260bc0e900f9304e07785a10849153e2808c3311420e246ef8cd90a9d1b6e18e874b0db63c946ef8389072230cc7d48b62981f08742984c0b810e36d2028c0511d552fe600a803a97db1b5c61e865d17d7085c5b1465d81de09a41c7865c90c70f5c6d045818b2e140c12d8863010e003c6158fa504ee19cc12286b90ab61602431c25b0ed220dc0db8c270ee230aa04bc503012e218a5f3c18f1849025e001800f012d1b5e411850104be166c1f586830dae160a5e9cc2d04be166c1f580ef071e2f4c61e8be70d96188c7c68dde97cf140438c858297a7097c077838f0cba30a42cd81ff184e00f47c04b9d973a30925e8c19518752e760c481a318452e5601d8c3496f3142418c83f906ed24b66af8ec48f8b14547344287850e1f1246ac8d5049a092462548d5988a092c6aa48bd88fa16fa457c8af117a048445b48af823a047c49648839106348c1e58c3891070f341e38c3690c709a47c5482d932624f40e88a40905303e43ab414d91aa313c5ce8b79029a2e523fec4cf1dd51f262208d2e8f87059c730479f8b8e316a0f9cee30549031e06387c2819710e408f8458818f032c2ff80c681170d4404540c783e6032c3fe87c90d1a1a54351865710520a4c7448883018e02f4014801b011a04943cf81671dea0bc417b8c9702823ae464f47c985c61f223fec2e310c6048474a88830872116437e86970f933d4441447c381961f842a687c883e704743cf40cb819607cc0168029003600ac2e887fc85cb09341258cec81971f0c0f982e505ee032c0168c9706dd0b963d1808f000a20b4172808d0c123a541818587110e22bc0b38e8696db16dc2dd852c96d705f412a48b58132) (ReplayFast.packedGroup 6 0x30fc1fc84ff010a003c0a285dd0b7e144c61e839117a218320dac257036a099461f802f198607842c381f6850730e4135c0f91d5107861328c3f19860784616825d18620b1c15e889b1841078600781f9040608146138b63187a078462e8c3884cb097c6168265036a330c12b802f04d607dc10288f484d7097c616826b1862330c16382bd184233cc6174265836a330c1328c370506178461f4283806200bc14185290ad20a642ce45e18052095c011800f04ca30dc20180d904be0a3461642659986099414c85e118620b1c15e8c21185e21e461f825f185a33ce1018d2c90f300c42948d9f089a21e408c45e1853206d4661803104d6098c61f8c2b0a5215ac2cec5e11b3d0bb6011802901f23e82132c3a3036a330c12b802f03ee0a0c31841b5998606d461f8265038630aa0daccc304ae03f401781b50802101c2028c39186a30ec61b859d03ee0aa465182ed184211ac4448ec111250bb60178cc304ae16740fb8113059a0b1c6188fdb05d9328e1c78ca316c516762c781b59986095c0118029005e003c06c8243185609646168591036a1672290c5211fa5330e6148267186209841178c2a995b09a461f800f080232b207fc5f50b6615c2067c3ed001e033c15f8f4518460514088844d08ce11e423d8c350b7e0e3c07f8c37092e224c3648c878e2e12e207fcf450062003c15f8145019e03fc61687b7187e09a41008c288f6f10142b48e3681ff097c12c8c3f01fe30aa35cc18f198506c628182691f4a19cc35c8da0805700bc0078cc709fe00ac0f78c288057187c015800f0362021c0448c2b186e09b420186bf997a3aa20d8c26907de220c0d887688c3f062c61242fb84d211ac284861e83ff309c0ff8c3c83c3003c1028c3d018e07841468f9085db098c61541e1880e03a461a4187840a30f2059c407001e09cc65e80c71a21025e12d80eb031606cc7d2866f1dfe1c5c61d83ed0f6e12fc6058089185630dc2b683311d96119c24884b280f709cc7a5404b843a080c2984013810e0924789400f9876025c5b1804b002630e444181e1186a01ec614818701aa03041f68d7b1d72309c010805306fe30cc27f8393001e20dc68a40978096004c61c81e1186a03541ca8399186630f47578517012e30fa025c013187233641768b6303c230d40098c39184a30ec25f888305f6003c03d8c29030e03540608d7b1d72309c0108053036620dc1b78c330ed230b4134821d187e30f435f804a801f004c61c888303c230d403d8c2901aa022404280b3186e308c193819d033e3084618800f08ce0dba176cc2505da0214611819d1b510bb60098c3911060bec03d8c29030e0bb47c5488381da309217dc4ff05f6321c5b146bf83c230d4193807b1852099c1308c311856067c07f404b802630e403d8c2900d2061c0698c3711060c6c20f86ed0dd61ba435f86d90e3a012c1d58261184e156c6658c2a990f078461a80d50182075c1bf42fb89fe078461a818701aa321c1bf8dcd063e30dc619808905f5321e03d82ed18510bee01f8caa83c3004c61c82fb1842309407683eb033a308c042818700f630a403481a11862099c38e86e9187612fc0f08b63071e107c1e286370e2e035425a8491092e30dc65587f9007e30ca0f0c07b185201a40098c3905f6308461280ed07d606746118085030e068461882671e4e3cec79280c103c23ae415480531fce30cc2338665870e108217dcd1b05f5078603d8c29018235ec0f042fb802630e461280ed07d601ec6148069030e053c5b182fb1862067c61180850cca321c7938f2506ea0e3429a4c8780f630a412d8c2d184a22860a78b630432226e68f8c2e8ccb30940a78b6300f630a42828535987a10b610f8fe885f7004c61c8c2507d603b40a78b6300f630a4133800f0a0a30f410b8c2719e60bea0ebc0211d71004e0eb8c2d00262d8c612842d184208647f4442d80f630a40d08c31033a308c0098b6303ae30b406080d3043230bc75c8c87003e090461541d781aa03047fc807b1852096c2168c3d00262d8c0698fa91d7235ec45084fd003e008401b8c27036614d47d2866b0cca075c1248c2b04860f8c2b6856f187e37d42cb8b528a6b13fc2828ead186910b60098b63184a01ec614821d185a096c075801316c6085c6138c2500f630a410f8fe9184206840ce842d1862308c61d8f3b010a066c0d7c3f7035e30d20f0c1e1184d10b603d8c29034230c410f8c2f0556370a17dc21f185d004e0098dda835f0fec1f98c3f186e0c9c08140139136308461280e5033a308c0428c3b00f630a41338013187a01a40c380d50182056c61784310bde12ec6ef8c3507ee18dc33086b50e2e06bc17d81670969004e009839781ca3092009c42d00f630a40c38013186a14141c88fe105db099c6ed401380f630a461d842d030e0e5c61b8089012e30fc6da8c3103363cec0098c2108f230946c0815b00620bb4617401384ce0ac43b081e509fe004c7c48dfe872f0c9c03d8c290a7203540698dcd06623b0c27f8535186600fc1cb807d0c3a3c346d58c2b1aae3b2c2248e9c9aaf13642b6852e885b03540608c3b07e630dc216839718660f5e1eb842e885b0a1461f80b118760fdc61a8d570c3a0fcc61b832700fa00dc01f8c3306620f5c6eb842c9aaf3c3405c807b1852355c27f8dab1f4a30ac0d880d31876)) (q (ReplayFast.packedGroup 6 0x33bc61a852b1ece3e920cac0a7032a30b4136826f185630a40ff866b057a13fc6d542bd83fe19ac0538195185a09bc614826d185606dc5ca80a7032a30b4138857901ae00c40d6838483ff043c61180a7032a30b41388c3104da30ac175826f185206dc07380d7036a03f40188f2f0c9208fc0b7855b0aba07b624883c3186d06560f68c35032a30a405380d7006207c423c838483db065461481ed16c601940878c23014e09ec618827518560bac70e80e7010a06d41fc8f530d12387411c8df103fd07b60878c23014e0654614827b186209d461582eb1c3a08e40fe8c26832b387461d83fb032901460288c38832b039c034810f184602140da8f271e4a3d4c77f800f032a30d4284803b0ec20054154837708ce05120cac0a701ae003c33a4189807e07b2073c10f01632f4461140a7984a02c461f8285021e308c0c48195016230fc0148023001e029c06c80db01ce30a40348085036a00bc15e4195875a30d40ca8c3709fe11e47f143ad832a30dc0588c3f0052008c00780a701b2036c0738c2900d2043c6118085022606d4018850907f230940c48f530e321674166c55b0b0906560588c3f0052008c00780a701b2036c0738c2900d2043c6118085036a00bc1fa8195186a14246128189057b3d4c6058719185632fc2c24195814e00c41b780b1187e0fd40148023001e029c06c80db01ce30a4034810f184602140da84671876065424b8c870c6d02c60148023001e029c06c80db016230c40738c2900d2043c6118085022604440da8031005e17cc2df8c3b032a05ac61b83f3092e18dc31d87170dbe12e423382bd048630ac60584ff0b210af62ad84d9075e367c18e8c3482d715a42ce40a781ce30a41d6816b185606dc1f380b100d2043c6118085022604c40da80fd014e30d42018407187612ac61b8c3f032a125c2ae8f530c761da41668fb71dfe1b7c281864d057a30f42ab89e51c9a2cf2053c0a71872039c61483ad02d630ac1f38069021e308c04281b50a4630fc2028c3b186e065424b86370e2e1b1a291c3e7021e308c0da8522814f0eb40b58c2b07ce03140588c3101ce30a40878c23036a00a41ff80a7186a30fc291cc3b0a12065460543ad81ce043c0898883035630e41fe84ab075a11f61cb8b62875b308c4418c3907fa30dc61d849707fe30fc61280eb185a303c6128c29110630e41ff8c350a12069c488416b821e308c5e883e701ce30a4034810f184602140da801d1ea63c9c31d8eff1e4a1b7c0b58c3f08fa100c1fe8c35187214245fc80c50e860eb223ec10f184602140da83e701ce30a4034863b0dbe05ac01782cd04850eb675c8b62859b30dc1f38085036a01a431d86df0ab6338c15e849718750af61f38031003a0ebc1d6831b078a0d74619416b87ce00bc2038405186a30ec61b8497063a0af2058c0e7185201a40878c23010a06d407e802f032602c40d582cd1e1e11f41f38407080a18ec61a8c3b186e1b7c24b87eb063a0bac0b583ae88fb0b3478780b10356043c61180e71852044c088802f08fa13fc6778c350a56148c615452b832606d407e8031036e0bac6058dab02de0fc43358491186e3cbc1e1855b047d148e2c3824288fb02c40d5810f184602140da819301ce30a403480310222044c291863b0dbe0b3478780fd005e30ec2958c37092e1fac1758c2b048615ac2ad85bf075e0c7461a847d1b3d14ae611852b0b3b12941e1452b80d2156c2b6883f1855148e61d83f707e630d461b85139b3e1edc45e42cd8062044408980b1021e308c0c98085036a039c6148069035618dc61d83f7186a33bc73141ab804600a400780db110603642008c388163043c611819301ce30a40da80fd004600a4017800f187e0b3406d888301b230e41ff83fd186a30ec61b8509092e02c43a086dd1eb61d2c0b5c55b048630aa058c883187230ec1fe8c37092e02c4787871702d612d40d58c24859b30fc0878c230326039c6148069010a06d428982851e4e3c94166846708f230d42848f7d06ed0b360878c23010a06d40c980e7185201a41428f530e3200c461d82cd0a120e0461a42cd836a3d6c2ad82cc8a27003c28985dd0bbe0512166c10f1846064c0738c29036a00bc166451389fe30fc0878c230326039c6148113022206d401785bf09b20b361218c2b027b0a1460540e781ce0b1c16680230052003c09e80db1106036461c84010bf904f609e8c3500d6043c61180e7058e30c40c9811102260b342df82a9010a06d42898c3f0a4630e41f58f530d6e00bc3348c2b0ad6196a291c10f1846039c15482c7186204f461a8513187e008c014800f0802036407d8ff08a2701ac0c98085036a0fe47a986b7032606d417e426587f21b5c5b18bd3071e08143068501187904f607382c70222044c16685bf027a00c42918d9f0bf9039e0898111005e07dc0738c3503c3148c29585be81cf044c088802f03ee148461f84ff021e308c0da826500962d8c0f083f9005e220c0738c39185a0ff41028c37187630f418e849707220dcc36d86c518561b6415eccbf075d0786290804b03c22d8a025cc3f07f201ac1b180850096082c6128c2d187a06240758f530d1237c2132c113022200bc0fb8521187e008c014800f01b209945b186d701f230e2132c0290046003c06c80db0226044401781f7021e308c0da81e18a42) (ReplayFast.packedGroup 6 0x13fc089807b04fe09e46188c2b05561d5465b407b8b2201ec06c411380da01bc5b18153184103f66168e1d001e01c413e8519173232ca073ce1d001e18fc0ad8c2b16c6023c13c806d01b1029e61e821d16c6086c6aa407b812234c424385588053063c710401381f601ea006c00d186a313c61d8013184600a405382a9005e044c614827b03ee045c08a85210f25029e0898c29005209ec0538c210332003461a846b0026308c08b8115036a03f401788890c861b340738f17010e02240088c2b186e0ddc27f81c303ee15bc16485be81cf003461a8e1d035604646168187187d00a60898c29001a30d40118029001e30c4073819101b6220c70e8c39185a01ec1378c3f0232061e2808186832330c40c8800d186a03f40538c2101ce222432186cd0c7a044c614819908d6004c611811500ce06d40178f17196e0044615837704ea13fc0fb85db05a50646073800d186a03f40538c211112190c36681131852066423581b50402064461683711c3a004478b40e7822630a40538c210332003461a846b036a0aa407382ad185a30bc70e820703f606445b18c27007a01f4312819519561b3427f8858832308241038c3d07222d8a089cc25022630b405388a11841044e0538c210332003461a846b02262d8c612841b0a6905be284804b98a63f3c1bb40138096004c61f80a7184200a4007827303561afc0098c3f014e30840c88085001a30d403381b507ce1014200863b186e30ec61c86cd063a11ac65183708097029c610804b185205bc1578c2f05620c34618416f801a30d46278c2d1c3a029c6108191010a003461a81b501fa346c78b4013809630a40538c210322003461a81b50a120fe40f081ed185a38740b782b1002630c20f6c1e1001a30d40258c29014e30841368271185630c40db82b105f630ea0f0c00d186a012c6148509014e30840f08e1d023230b415882af198230c20f0c00d186a0fe40258c290a12029c6108191010a019c0da8f530c763bfc366816f0076005409c837682df003461a83f9014e30840c881b5010a012c61485090ec104660068c35014e308407e80230052003c06d888301b230e41fe8c3b0c9630da025c00d186a029c61080fd004600a4017800f0096046406d88831c3a30e4616826f1f2201ec0fb83fd187e30ec1548205186e30f4280864a823304640538c21032202140068c35036a078461f816f04ea09ec6158c3103fe0ab46178209040e30f45b185011eed05be04280a7184206440da80670096046431b8ebf001a30d407e802f02dd078604280a7184206440da80670096046431b8ebf001a30d407e802f04fa05be0fb82a903c104660068c35014e30840118029001e0f9c1fc83eb187e30e413e826b01b1012e0b180a71842003461a81b502de0464025820916c607ae0a98c2e82df07b461c816f04f6029c61080230052003c20081ea83db058c0b7827b03da13fc0538c21032202140068c3500ce06d41f582650c7630fc3668519187a0e3411fc289187507b600680a71c3a06ac6168205023105be0b78c3d03da387469241ed814e308427f8c3102de30f428c8c3f03da019c0068c3507f206440da80851ea61c640ff8c2b059a070a0ffc0a7184202140c881b500ce3d4c35b866883db029c61082ad041230ba0b7cc3102c6003461a80a71842008c014800f0a72046413e816f07ce0fac0f5c28301b105be053800d02c614e408c827d035613fc6108191010a30d403381b501fa18dc75f816f03c3222461d416f814e30840c88085001a30d40da82ad185e081c7bb8b6282333f5c5b6852d0b720462006c0a718420034754401384e209dc6168c2b1c3a302a006c00d014e30840f580a7184230940c581e102de00341548067036a003c0f682ed1872220c0ff8c290a5207f41018c3f184e30b46938013183230aa0ffc00f02de07840538c21184a062c0f682ed1872220c27f800d055e30bc10c8213043e30b46138c3d106e16040428c3f1846149428f864683db13fc13881f104ee30b46148c2b1c3a18fa0f0c11316c600340538c2103c207ae61882b1055a1ef461441e182262d8c1f380230052003c0f080d904fe149a0f0c0f919c105be018816f06fd06560da80bb1856021c655416f814e308400e80c51d723aa2006c0a7184206d407e8031001a0f9c20183ff187630dc61c81990112220c78b84670702003461d80a718420f9c0cc83ff1872220c0da8403186e02240338f530e323bfc2038c3f09fe05bc61e851d03d630a20b7c5950b05003600e800d1872044c7558b628227029c6d6400d9876220c018837f09fe0dbc2268467014e30840da80fd03320fb478b8085001a308c614811503c1043e03e800703c9039e0538e871841029e0da80fd0062043c08881131846021405380e7032a30fc139827f04f209f46168c31185630a470e82eb00d207fc0b78c351876144c61b87eb07e63c2a0b7c0a7032a30fc13e8c2902de09e461581b7036a09cc6168fa50a0a30f413f8c310c9a0aac617810f18460bac70e82150472309a0b7c0a7032a30fc13e8c2900d2043c611827f186209e461582eb036e09cc6168e1d01ce035c04281b501fa00c43358f3b1e5e1924793823f02de0fc42ad81ec83ff029c0ca8c3f04fa30a413c8c2b036e09cc6168e1d04fe30c406b810f1846044c08881b509fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec004814108ce3c2204bc19718420aa45ce407d80a22d8c006800f184a061c664402b805630b201bc38f182d00ae053805116c6045401580c7001e140c2828c3f186a09cc767402b80a22d8c015806f00e201cc6108397185230d41c88037012e20041578c2f041a309c0d9803d00fa18743618f0d1f4a02e411f4097805601445b18073186a0e440388c2900de0e5c61082a9012e309c10681ea812f2ec401e8cce806f00ac0288b6300de30840f5802b062201445b18539001a003c16c8cc9184900ae04b8c3f018e0144007802b185202b47ca80d9185611f413880871b5630c479d8285033630ea015c0b5012e30fc063805116c6003c7c8802b186a07e4613839701d100ae1f3826f018e0034007874506f20dec61c813b006e07040fa802a827701445b1826f018e003c3a28c39073216544418c170c46189439986f10aa2380421240b580a22d8c05a8115822a30a2074c05116c600f43b78c3707fa03a461c40b5812e30fc0288b63001e09a40568f95185611f46d58f0d0c3a02d461a83f9015d02d60288b630cf201445b1818900f902b613480c700a22d8c00780d707ce02b40578c350e8a30e42ca81b1036e30ac6fe81b3184d02be1c883d8815b014423e4097818e01445b1800f002609cc61c80d91106101c2028c35186e3e0c3658eff0ede00f461381f9185236ac6fe8c2a80a3064461e80c700da003c0288c2d041e08641018c27185e30a404b80af015a220c61c8013187e140c40e866f0d6a02d409d8744816b0144616820f184e080c614800f032230f4063806d012e220c61c8013187e140c40e866f0d6a02b40578219185e02d465e813b84e230c415582fc816b30d40288c2d041e309c1018c29001e064461e80c700da025c4418c39002630fc281881d0ce61b3400683fd186e30ec71c874708ce02ce0a08c20812f0144616820f184e080c61481b301ee064461e80c7184a01b4006800f012e32f41f3813d016a32b41348267187230fc61880b303c204ec61a8c3718760e3418e84bf06e61b2436587171dfe07a41548c5b096d04f60c88c3d018e003c0288c2d012e32f41f3820318523094036813d187e004c0598c39186a30ec1c68505031e3f8209ec191187a031c0078051185a025c65e83e7040630a4034820f184e3094281881d1e7632a461e8c290a0615e404482f3186e100c298409780a230b41018c29032230f4612825704e609c41368c3f186230ac281818d027901460c88c3d018e01b40078e1d012e30e407c819507fe036412b8051187e06ac0fe8c2900d2140c0f68df118761a1c34483fb1e7630047a941ab832230f40288c3f018e01b404b8c3901f2003c0ca83ff01b20a0461381ab1852081c13d83148357064461e859704ae3874612850303663e947648f3b04921a1c615874d04ee30c2028c191187a031c0368097187203e4007819507fe036470e8281001a09f413c827f185230ac6188051184e0c9411c823705520ac46634195812e30e407c8e1d032230f40638c2500da003c61a8195035630fc20080d904fa09e413f8c29185630c404381b7031a313c41c41ab986a025c61c8191187a165c0288fa90a9d014604b8050832b03e40c88c3d018e01b400785050a0230a461f827d1e95062e2008430812f309404b8c29040e062c7f48c208317309404b8c29032230f42d0800d001e065409f82c718621d340d5868b186a1bc41f58d22812f064461e800d001e025c610819503163e4c61a418b84b60fac1c6850518261bb47928f3b1935025e12d8e1d032230f4612818b012e30d41f5838d0cbd025e612818b04b601a40c88c3d0b42387404b8cd91f0e3d4a04bc089186e100c1938c25032230f4063806d001a0cc46e68ec308ea13fc50f8c27012e1e4a0c8c191184210b461241918a7206d423381911872085c03d8c27187e11e47d48c35041630cc5bc8c2883db329c6124191984a329c0c841e1880a09cc65e41b5801a003c0a04191989606440d7cc35035700340078f92832330946358c37001a0644619806d00a63e9c1f5806b1106003c10b8141184e11ec23b8ef7039230aa0cacc25097e30ea0c8c3eb188a003400783870632085c0a0813f184e119c15483710d963bfc6e182cb1851043e1f583871e5500ee61a8c29021e309c0d98191187e00ec79d86871045043e12d806b11060f9c006800f17da30fc2028c371876022418e8ca317ce3f847a9871d1e4e141477f861d1e4a30f41b88c5b0552043c5f5419184b6101461b8c3b1946022444183e7193e2d8c01e8be71955061e0a7815b05810456612815b1cd1044e06d807c82070aa409f40e789a613ea03dcc3d014e30b4073807b041230a410a80f916c6030c6128401001a003c2f781130206045461a411988de022461b41038a2e3abc0818559065613ea08ac11509fe16442ac84d31b52045e0a0813f08ee11ec7df411584b63874006800f029e332461082bf028230c4233818d0095044e0d78c3a80f7039c61e8b93187a029c61680e7043e2d8c12d8c251c3a36a42008431085e01a4006800f00de04fc0a08113057611dc61587c504f201ea073c0a7185e30f407380f91a5e2d8a089c087001a003c09f8c3b055206bc0c78f3c81cf039c61740fd863e040a073c401086210bc6168e1d001e30ec61281af031e03f4614806901ce) (q (ReplayFast.packedGroup 6 0x1bc036802300321f3c5ec8139174a121c0ac812b19610cde6d187e283c7009416d82cf066d009601281e3108e17fc42141e389be0ba401180190256078a26fc025090e352a25cc4910779009e1b687ed0ffe01cc037806d004e00641af87ef067a300c0a98d7e896f132405944ab867a3a4223ec4c90a7613a203ec71f0e521a8c340869700f910b63008ac28837106c48d44258ae215dc13c8100855709dc155441b8c0624a2203c603151d100e54185ff15010ffe09c81df056d0fee6c4885a87f30d443e341bb89ae06ec27c417d87f205f40bd8ce487f3000c0bc8c7087eb2a3c2a48a6a84a31a0412843f18132000a124c24918e50f9e4dd85ff13710f862ff8acc858f07e409182c6805312fc01443d98c022d121ebc3f906e90ebe1f483c9083e3d7404f43ad9c8e0d26392884a83271b1435e834882db064c33482eb0d6219240b6439787de166c212437b88c604a21bcc4050fad01fe1398b7100fd0dde04286b280530fa407680291df90dce7b285e886d701b40278b7485cb0b940014369928a0b7449a43659aea05246f54363810e096479340b3867e2f14059407987c201e41ef4347881213121a2c53f09920da217ec2fd0be10cae0d48ee8864b3f1c7a843118b0e18c217ec2db05f721ac77642ed970a047c08e89d485b32e9c7c242d399d217546a842c185960b02131c26704c6387a166c0bb03ee09f443642cb8f5a128a164ce8b03c10b1e74582a4858311246e885d90bf22ecc15fc19f111d0af63bf840f1ba10aee22486851ba2176442e840f08fe1dfc2c38bbc855716dc2de8e9c83932e8c48e41c38b7616dc2de81c90386196c2974299830e12a2144c60315e10a161fb82888507021c3b6427b8732319a13ac0fb031509ce1f5866484e3136443d40dd80720372136c2991f8509ae2a48f5484cb0c14452425b863e1a0a0b0c33102c20f82121c05b1de108fe7828e9a840b08144f7860313f908e6209823786d20cec6b2421b82c612a2107ce030bde37aa106c2951d4d08261008870840f13446b542059f3e27fc4028c43098a10047f242039c9e0ce437c86d31d2d080672a86f883ff132429f850a83f3048c22e41f589d6365c0f0416f88c605ba0f6c0871e8507ae02e87a482bb057446a8c4883d304e415b41e5835204e405c41e185260a920e0cca50f1d06d62ab8ce6829f37646ad814f17b506ce11081b184f607da0d6c1ad0ae60bdc05841af852a1d3a022c045068a1b0404e41ab9a7a13aa0cdc1d10e421a3c5d584ea832f029c26f8edb003e04920cac4c90b9216c200ac2931b5d003e269801501ce1dd40de8057001d06462eb81898b1e17d204ac53d0129061e251817482df01745b3835e82bb024c46a8d53049e358a09ec093049631fa09dce0706dd04de2eb85f8823339447b48c96822b0ff41de410387e6183a074c2351b95033e2b08e3f05dd033608486a08173047416e815d0c8a2082003c00706d602dc2a5854516a502de1b58b5909c20dac7bd40b5806609041238279019902ce19f84e8816308b417740af8daa0e72056c303192d029e01880210249028608f812111a5025e04b811f0242236204bc909023a274a006c00d191231dc1248c82811f24a408e8a00811b1364269855880fb0a4c0e88b81046a1abc0be82a480f7048c435845c80a315e4436404b8a9613ba00ac3b70aed003e05180c301ea10cc121400d801a39041268e12801b093c1258e0c801303b472e4007868e1fcc1b28ad48007002400380db00a22d8c032800d001e06d4233801501f630e461280030d86012c664815b030e30bc61482bf08f230c461a818d04ce0e3c303404b800e33b400a403b897e12da001cc2500a22d8c006800f199230940018c2900a2061c5b140038c3a001c00a8c2501f630e40da846700a22d8c23c8c3518760fac0c7800302b6099c61780cf186100560da807b0076012c30e8f0d0d8630b40468c2904b606d4233800d001e30ec1fb8371002a040c0f2403b80961874616808d1852096c0da846700a22d8c1c78c39007601f461d404b985a023461481b508ce30ec12d83f717ce000e00380db00a22d8c032804b007630e41c78002811b01445b1800d001e04fc0c38c24800718d4001803680fb0fdc361800701b601445b1806506ee00445f3871c80f711e461a402b807e0e5460b4007801206bc006800f000e02dc0464007801a003c00382a9198e187c0474007811e001c61c805116c600ac70e807d1852096c01d80af00f630fc1ec838b1866025c7918c3707fa0f5a04bc00d001e119c09b80b2811f0034007808d80120284046403b8a1200ea046cc4f000e30e4015807d1852096c70e804b02de00ee282807b187d002661080511d51001e1b1802b00fa30a412d805116c63874007865d00760e3c1f58c3f07b213fc0048c2b011e09e406c806f1842187c08c80651e4e32ac31a8f3b000e04e40f2400980fa30a40288b630056197461f836300760024618827f012e187c6108e11011a02c204bc07d185206dc04383eb00a22d8c1c7802b04b63874032800d001e3c9c31a8f3b08ce079409c80b2801301f461481b7010e0fac0288b63071e00ac12d8e1d00ca003400780091e4e18d479d846703ca0ac4059400987d601445b1838f005601f4614825b001a003c0cb8c21012e07943398f0d0c3a) (ReplayFast.packedGroup 6 0x115a19fc33f04fa2b2447e8a17137204743048ce70a7229a44aa81d103ea132c2648ad10b0e2b3219fc53304fa137422b84e30c12339c29c833f0c06298c4a9811d03a207d426584c9074a2b02299c017090e09f226fc013062909f600b827d15aa23f430085a915860f9c171811d0f02285c43484df0d2e1d9c2f48137000d14b621d8ab889bf120455882f714d2083434d86a5198a058c0b381d5157109f626f80170bfe23fc1f3878114320b7414885330d261a3439286a314d614dc17a822d12ae09f45c0878f0a5a2b4a29bc16302ce075455d45339376047413e82a68a571c7c39a8eee85ff030c17f45238b7e3b6422f83de899b1334290c52107920f1c64645219cda0f3464844cd992639f41e58e6e894f0c0c00282f8889716442fd41898bb206221e7c11b06490e962c38abe86ab3a9477d85fc8683161c752427d868226ea0d8c1f7036209f42fe4347834211fa09dc5331b322eec09d434183a2255a19fc9b30c0626e219bc5ff142d090e07980a880330064121433580323c62009c01900250c4600c887485fb00641d242f980323f62178c0191f4d0bbe00c8f40858300647dd42bd80320d5206cc01901b100d600c80348573136c22541b9894a3eac25341ab866214da0b2c5d90579005e0d58337002e06e455281650a4106e60d58017066e173c178816503722b2447e895505722b4426582e919ba14e429189b885730edc6d28de306222ac41778acd086e26e419984c90b9219f20dcc1ab066e005c0b282f10372337429c82b90c060b02177c3b71b7210ca160c95311ee0b0456084cb0a4626ca160c3b706222afc4d984c90a450ae619b81ab002e13740b2ce9505f9005e19b81ab02ca005a0dcc2e9066d059622482c11885005e2448359066e173c17881ab090a17e43c08d8905ee0ae4419882f153e2a4454c8a0f11e20ba400b82dd135d005e2e68295027235dc6b78ea7066a0d0434d869f0c361a943838531198a0bbc23881af032a05940dc83f7002d0ae62e785f905ee1e04242855d067e2a4c2958a0d086e04e42e688ef0f7e047c6e986f30d321a8c37f861305720bbc23884c9099a36ac1fb82f8867f121419f82e919ba14e4479811f0166132c2648aaf11222ab219fc33f0b9e17e41838bbf0df21b9417d83a3068e0f3a2aecaab142604e421b82950b9a23e408f84590de61a6437f8613057211c428385d1158d14c621a85af0f66129219bc1ab066e157456a8b89109214c22aec5ff066e06ac21688450a6334042828530866f0cdc5c7455197122b521b0c5ff08590cde26f82f10f020cdc54a8ad50b52285c14a83610a6a001c3c980bf026e15e456882f70996033c11a89548a6b336c71d43618f020b8450b433783561e0426f82f10bfe2a5c19b8a19052a0d840038593017e04dc56982f70996033c11a895686c314c43c980bf0af22b4c1b08789074610d425145318f0204aa282c0190bae06441d242f18a0a29745328815035629a41788a5b05b20bf600c85cf10b6340418383a51bc20bee03b84a685e30b6419f848514be3b4c37c872508fa174453342c982460b7c17d41e385ee3b120d5c1e3035629745528a9f135e2a6c4a7852103a20a4c2428a99087623c40b3811d054a1a3434b86a3032a2e041788aa115460bdc28541ab83c606ac5648ab914d225542e789b9052604840e882fd054a14e4346869503ea1a8c37d84c70996132441d8ad1159a2ac42c381ac8357078c0d58535059226c44a882930242074415286930e4a1e3c29842c983c606ac16485348a9f180c4d942c98f0210e4164854f02420b7417d454f919a399c27242c9926e26340e881210592337a29acab5136a048417d82dd0f02284a298c5d1156d13960b380cb19fe3312271c603142113763018abc835729945308947087226740e8812105d2337429c8cdf0df21bf439286970355115e30188f685b3180c531425184a2391a0f1cb8f09ca001c2eb8457157629ac56582d90f0228644ab81d1107a078a22bc4dd0a8e2ae421c82d912aa07443c08a1705be1e7c75d84e308ad139626f850509ca2aec56a843913760a4c4ab81d10a6a14c42fc45358b82175c56784c91e9d14c63c08a1903a20bdc0f1c8ff03c6059c0f081c71989139626f85050bfe2ae44dc84e50f02285a272c4390b8e0b7c3cd85e906e61d742728d928a5b2df4567425184a21ca2295c293135914a60cf817288a700bc22945058a0a29a2293c5b51bc60cb2292c58b0d09148e0e8812303e914863018a9c8a3b39d437145138b16310a285c5d71b3514162ff8a6a89df17fc55244df959613762ff8ac8898302ac2cf805701cd12f60e8884e88630edc3cc84a6866f2a9c7a48aca859f0e8c1e94209803213720f1cb8b154d04ce2c685f68257122c2ec8dd103461dfa068c5d7026e17d417b857905de16b42b040bf8b0e1e4a03fc46b00fd0296083814080e7344c0a04071899e21ca037cbad02b63542036c15302a22f3a013cbc317fa12fc5fd4025823e02ca00cc02505b6034405f807100de006405286010c0610c44588133059e130425e88071a9a0abc6ee4019804a0b6c00c85ff059e0b844034019804a0b6c00c806d090a078c1678cdd0fea121c2e88557004e2002036c02505b60b3c4064023867a132410440198552078c012833705ba00942e8848500e6))) (q (q (ReplayFast.packedGroup 6 0x290a332cdff1885197e6c485f88c9315ec3244237882a08da32ec11f067a2f143c6465b826e112a326c23512cd192e2098af08c930db47ce45e589960cf42f24647882a0ce445a4645867a3ad443843a1882a0e8231ecb610c062d3a31bcbc508f9080e20a8202896f14ec25b43a18672047c1d086d108b918d63dc83511c7a2e7c02b80a3018a03d41e18ed48c6300c40b84623898e2262287c1cd04a9116e2d5845a855f143c15784708c3f175c303c2bf0b7d17f62658ba08bcf0d446c845e5852a2e822c7cedb17651616414838b17fd0e5e08f8121119909be13781f68503171c14040ef81de0e5a01dc3ed007505ae2dc816a8a7b03b429e42bd865e0af215fc5b7057d152e16e8c56869717646f4432f89aa187a173c44506950a0616f82e6827b0a0409e40eb81d632ea004c18f001100ee0c7803a82d70cbc0b5453d831e2132038c5c900e114de2a982228a6739c473c83871d050afe2de82bf094914c619e8a1a8a5b0bbc26242d782720b5c75344ef852a2dfa26eca4d160a35cc58f442d968a14f45a443ff9ca2000a1f0c5ff0a650d8630089f0866f325c3ed8684859717142e38a30853b0a44504407f9bda37ac6348de51bce01fc6a2427d852a39820fec5c71145031e2e180c68393016c01a413b8c02237a063c5c50b8e28ca00cc1c902760064063829d04fa17f40fe82df059615043118ad1152a133c04c84811562315c69a868d02c632d40ea852c85970a7406383e080330a7406385fd03fa005c0e4853906a20fe430384fd0032118408484c70b6607343cf85ff0b1e12942968ab0853b031c2fe854d0a8a031c0e489210f0229445ad860116920b2c57484811646261404c82910c6208d414e8d351672058c0ea42cb8a9a15143c08a510c022d242a58b530a720d441fc86070b0a13f423081250212131c24081cd0f3e2c8c21d84a516710b260918c0484fb23ec2a088fc8393031c0e485fc83b716cc16541c983b6031c0e480c704fa07f416f83e10a8223f4164853115720594558427d8c62150453341fd8f0228542a08a1683b7076c06385fc83b715142a680c703b60b7c490863116120b242988b3902ca2c8a0edc5450a9a1e0452841c995421504552413b8276031c13e8541085904ee06385450a9a14da063c1c90a72031c09d85e3002e088c26881db0bfe0f9c5688955152a23f414885d7032212042778ab114d20cfc55c41db82760d820e4c13b0f020cda09dc0c70a9a076c26e81c909a21e0429c85e50bce07f41ff8205126626a414a82350bae0644240813b0c6a27721ffc1fd05220ffc49288c711d608d42eb8191090204ec486863583be04e415b869b0d4a1cdc06843ff87fe04742eb8191090204ec4b781df02720b9a1ffc3ff0132047469a816303aa175c0c884810276077c173813914ee059c58b44ef837215bc15fc2bf0bf10ffe1488c570bae0644240868d02762b6c34c83fe83fb29544a18999141223941498235023a07f415044dd8a72031c0e4822389a2181a0e4c54d0a961e045ab8a4d13062a140e4863513ea08d462b81fd8d261a3439d86a301a107ee171899883b714e40ed80c709a2181c2a687810c0225fc5228ae5150236f448c80991a6a058c0b381d5165d076e2a58222818f076c27781db0a9a25944e9878114560b7c58684dd121218045808637039a32bc3498671018e2b5c04c8255046a29c2063c1910bae25944e98a2b039a32bc34686a30d2619c41488b0d09a2031c29c861f0c7e165409d8a711f92042c0fd823505ea2dac67e41db83b613743c085e30a720f9c26885ff03f9167e680850483fb285c47e82df0522048c31e8c0483b7153426e86010bce167c46c893313e218dc0ed81fd138a02ac321c0990c1b025c1b7c129000507f60ec8191126608142eb84d1018e14e427b861f1352091c11a863f06de18340fd81fd17d20e44722463f992e340417c459f89ba18dc0e6859f09a214e431ec33309ed18de29c8c6089bb005c2a6854b160a137458f854d0a961e045268d7313e914c67ef81231d25137600b854d0a961e046f98b0513ea2934090829105423a3c3468439192e1a8c59a82f70a622a12111c60109b907c606181f1044518d65cb89f48c632a242a28a688c4715142a08954859716e416585f48c3f0d3427b461b8bc6122a307c86d0c82162c1de460d89a2214418f8d988b1f14e41a18fd51dae163c0cb460786a213da2fec5e10a8226da2f0c9b90a8a27e22d8c4470b29167e17188608b2f271410283a713cd16560ed81d90069164e21384c48b0b00741ab8585003314e47ea80c709ee16e42d980188b1f041c092805b0b0b031c29c84fd09f20d5c188430b8bb60c2c2fc4197888211fa082c197020915d644685748b0736447fa81d48b03110c14c8109095115be22185be8abb013c2324019803211922a7c54b002d14de3008b488a67180448c44e3851a0c521ecc5ff07b10b5608382d484db09b416841f3886e048c0f944dd957a15345a241818302026c0c141ab835618c222bc1671a690e96149833f846a0a7210dc3a304350b6615d848c853b0e9c21d81670e1e128213ec601157d005e19f801704fa0a7447e8533158626e40f2848315610a7600b827d090609f419f8533074a0a7416e854e853b0b64733860313662aa462b829d04190e9613e8017090e) (ReplayFast.packedGroup 6 0x826055868f033614d20fdc0ab0b5224cc2f4875d0eb6120434c813705ee1942012c3570bfe02ec01280970b523f1c112402593ea274c46c8025138902ae17081fa813724744fa854b149900361ab8209001a02ec2f18559002e02ac2408c951bde131404d8ff90c1605142998d7902923432112c535054e07445d4400d9b6e19cc26280bb0bc61564055875d0d1e10047fc842f0bfe1ae407c8535001a0892104c0bb0bc6156405585e31b6e1d7437a812b0bfe025c104822e8d730a34145800501b119ce18685fa8ca3066c2ff89a913ba08344cc44df89c2137a31ec6730c7905ae202816a8a4715bc29142d78b9a0b5a076c0ed0d71008e2a480228b07075409785828c6318c45e0460d97c217d22d2c1671351165e2ff89f48a3b365c41844df8676005a212cbd50716385a20ecbbb0f610ebe2ff809681c7038c1d743e18296352205dc78101750d5e17085ff03f50d2e2ff834a855f17fc4bf42998bfe2712123c1230f0a22042f4422f93a63bb44f342098532025c306820911ca02644a1420985220b7c13282a0820317fc1b08bb505be36dc3ae83e10d1e0b7c2f18d83160502ee2ff810101760c242f1822f055e0a64104824685332b5c510829912050abe50b8aa511fa0a6616f8d8304cb3bcc6db4247848e295451588e5128628f419c83a7083a38641e9424785be36dc3ae868f012e2082117c9d311b227144dc8339041227144f3851d048d082615f81db0daa122a080c101061208241618db6841304041f081010eba1a3c10441018bfe02ec1848d5d020212042d48299045e2bb456d8adf138a2ba4510843b05be133c65a826485332394489890d1242236449282910876133c16f8d1684cb1d6c6db422f890216a41178db704ca0a64380872b05c627e44f389dd13722664267843b06da0aba14cc265090216a41718298845f12042d4875d0e1608bc14c82bb147a28d421d8e9f02ce282215dc68f0a950a664fc89e713ba2664267843b035e26a2117c22f0eb9099610282df1005091e499859707a508be34782050a96200a080c44b088612940b8885d00622f0426240bb89a6039c05d81011c163b44117410181760aec05d80e7069e134c0808dba845f091c14d86d48177186c05d86050aa6178c246844309a6024415f85bf045e17cc13284c505b63fe426f422f90da17ec117829884cb031c18485e90ec61b4c22184a502c61ad4073885d06ae0ccc26080910ada13142048ff91d56004c21280c7061217a43ae868f0ca217fc0c085d50a6902ee05d8246841318042ff8bb50a9627c205dc0e70c0a154c36380bb04ca0b6c10482c38c0217fc5da82df13e1099607386050aa61b1c05d84c106120b0c1048265048200bc0ba83e108c60a1a104c0e706ae0d3c104830f04423aac26242098412338c2c58315051a15c621784c48587154c1ab834f0d8e134c2b8833309820c341048ce30b1a0904017812502ea08f416184c4884b17fc2d242c3818e17a43b186d30eba1b8434784090bfe14d42d282c3116a10922d2c90d12423a5c47e442595d22b6c1b68a94820316f42db84d3084a183c1de80d702010bc62008078848f039c2698e0b1da2091c2c686bf04820bc229ac933118e351c4a1445399ee0bd414a8998804b00942d28534861314e43028018848f21b4671824101ae1fe20e2c453038904ce099824685df0bbc18485f88e9b03541df474b880217ea3a3c75d1b6d1d162ff8ae4835713640d5452b8a56391a3a0c60111811bf62e686fc8e6b29343018a40869718044bf427f9b4a176422486850bf209fc2c8834b080a2dda399c2f518de08b438fc3a30c81187e22181db0c3d1c665a5860316bd1c3e3018a08880f101c54146fd9d9a395a31ac635146e172452946358b96173459245e78bce18d236fc97101322b72144c28915cd1b7629c8dc50031112e06980d5060e112a36dc26508191b5e5268139163d1b562248bb28c9310dc14a86488da304e42c2c36d1ae114ce73c8e710b0a14ca365c8050b211b263bc85768d8f183c1908640801b02ec006458f889a163a362c96715b2026448546c190de225a055cc4104863d1c05480ab044a030c00f81f68267090431981328d7f008400f858d0b1609041de8576833f05cc0cf85f8807b2e7c02a8d2901460f7c0628b64806f00f401b46bd8bb2122a14cc443053212942b68171033e17ea358c2e519d5082635883bc816b082405a80348d6f059c25045739ff21312218c8a708623ec2297c5d709b215cc1c1852e8ae337347b885708bab05740a58b6885a70b4c2ea8b908d6b068c0ea433587ca0f8c71280f9066919365d783e289b709344c443b5961e1934539426f89b602d605a83b4844f08ac137822684f315dc13c85708d033a6434046b38a3215ca13ec16704f91ac62c585fa876b0ed42bb46a19dda2c2a34fc60316611a2e20c8a20824f118c09342d385a60554687467d8cfa2eb219bc68508020cda344cdcd1cc6338a343c4d90f911a0e018835e8d032b5454b8417158917562ea8bac8cfb36541ca8d848cf3180c52c4675866237fc67145038cea2f6a280c50317ba14045f242f181ce0bc432046759c560e3c71745318a62287213cc2790481140e281885680df396c72c838b17dd01b6036806e8ce717fc3008b4c8cdf17fc510466b9316180c4c046698c06)) (q (ReplayFast.packedGroup 6 0x10c47768b3a86cf0f1458582f106ce0a945e4869509da1bec22d42bf857e2cec491878114a627ec4c38a8b02ce16e42ba8b5d0ac62c943c08a5313f60b742af4575857e2cec3c08a5313f6248c4c38a8b02ce15d42774563857e2cec4fd89230f02294c08e854b0d2a1bec24086a0857f27ec49189870f02294c15f85971ba236942b145b99a7e2baa2cbc78114a6261c4fd82bf0aff2c94491854b0d2a1bec1198b0b088610c4252856395d6058c69f42bf93f6248c4c3878114a62d745458235057e15fc59285970bce160416e854b07461a4c346873b0d32158c106857905ee17ea2cbca8b16ba261c11a857f164a1e0452989fb1e522c2a2bfc78114a627ec14889231ba2058c17a85758d4e1a442a542bf930e248c57580990f02294c4fd8291057e076c36a8b2505ba34d4640816303aa2c2a265c481164904ee4c3823513f60a4422184cb1f321c8c3538739027613ba2afc9230abe0ccc1a8807b1615157e49180e7001e073459d8f4d02ce10ec34688770e1208e6116871f094102ce11c815901650f2e3c082dd14590c6e18d83cb02063cb404e455d88c63eca2a7c2a9027217bc2a781d71f1e0e043058031028619f22a7c54f1ca23f9c6fc8d2102aa30422a7c5ef1b15151e4f8853b13d5117e22f835e85cb175417286b082d3007c0b445358afe0eaa1f3ca59039e2932188c31109ed0dd621083751ce6142471443cf8e961312167c5ff03a50ac615882cf06e70b8c3c082dd14310b3e1f382b184ca155c00b426585b633720e9c8fd13720ac429a852f15aa0994297853515aa074c00681cd023a0a9a158c52f15aa074c00681cd0f02285c60486930dca005c29c80191b8a0ccc2698a9512aa0b3c36441d386e6151c2978ad506e62a940e98ac90a721e0418482b100310dce0e98ac90a5e2b541a886dd03a62b2429a852f15aa16a41b985e7079e29a21b9c35101ce073429a852f15aa16a41b98a688563371450b81cd06660ac22a3c5350a5e2b541238aa48a6b14bc56a878105be285a297c5cf09b2005a26ecab103a62aac2ff867b156513662ab8c7488fb04740d48fdc858f08d43d38f5085630a4416342ad988e0ab41588c7888a7047463141dd837a077221fc1d1133510f62a48a1887bb12041ee84651d1a0532087c3cd1d6e043a219c5171bfd0386070836287d30fa41e387528357161c0d5442d803a1a0a0a5cce51796052c6a641d786fa0e0406281d6884b323c5b7838b1919096e12d838085ab341c5c1838b1a0909d613a8c428583029c09282c105a90fde6ff85f48767109470a43b18802310a1d7c7b901750eb61d782ec84db16d41364261805e00740ee41b79c560fdc718406980d206da0f6ceb900c615720dbc1b704c207b21c1c6cb188505f60be8da702fa3194666434b842e13ea194cfe307020ca425143498132000c7a38243064b3104115430b89b20e0c359421b8bbe086a0c2cedf03090bc658581231245078e0b181e285df193421542e580060b941278cfa85cf11dc64c425b814e096a168c11d11910b2e0b38ec4856703141d982f10ae90a6605382e6850326040d488c880f303141d9842700f109b62dc85bd04d909e6483847c83ff0cf40ff423f867608fc1a2407d83a201f20ffc36d0b923b4c37c872f03fe17d202bc0571a510586198816107c508be3408b510c962b52112c3b708661dd413c801f1a51086e650810705a107fe2bc81fe84130c2c2ed82ee83f7178c2ac41ef83de1d920e9c4e1002d073e1ab80c9819213842a7419b8b0e14ba064c0c90336073c2ff8601176a3dac4bf41cf8192373a09dc21b18f9032606485ff04121d1a064c04b0336032424085ff1332371c26583c50fbe24cc4ee87dd135236dc1d68235052a1d740e981cf0e9e1cdc21e843f087615847838c7c8193066c06481fb02760894300824712c5089677086011f5d04ee09d82911dc21d020fdcdcf01930acc02580050336132c2ad8db701921d7439b8d010a0a112c17d83a30762157c17c8c58835f149431f419b833606bc1a581d10c0207ea0d7cdcf03370a640d78481033617fc4a588c7044a25ba0d7c299040a012c21884811b8e36dc3ae86a50e1617fc14089a9133227744f3843b02ce06bc2508453098e08ba14cc2990567066c2ff8965048e231a14cc04b040a10c4064c5ff1b6e274c4f3875d08721bd404b84588097138402540958c021d12025c54f0532012c04a82b3001a073433782910bfe03245764095817e0a64025809505670b7c3374095801a07343378291012a17fc574407d80fa391a14cc2990097153c1ab804a855f016c5eb8124853b0a4c14e404b802e00340e6833b0692012a140c5ff11b109c67288c4c845f0e8c11685768337066c3a34225823a171419240258886076c303400d817600341ec800d0176009430085470f02006429c842d13e225fc52285d704e2161c0e885c705be0a4460481df0bee0acc34641fb8bfe2a042d482c306e500963008025001a0b8c6db875d03360aba012cdcf001b1e0405d800d004a12042a785ff0176006429c85e313ea247452686d7023a0a040ef8271000d009601280bb03f6165c2ff84dc83f7003405d854e804b02ec0068019004a026e2c38684804b178c003400d81760094240800d0bfe37cc1658fc70135003600680250bfe02ac2d481fb1c76) (ReplayFast.packedGroup 6 0x10c01580111c5100ae1f6803f101500467168dd9031e03cc71180f117b603847178043018a030c0088e1f04b2185427f85910c82005a008c0591c5a37640798e2301e22f6c0708e2f002200ac7b781dc80572f6c01b8e0480230c74044806b01c238bc1f68043018a0304061861d0d8603ac7c183711c4e13fc233846b0b22356c2f9856b00e5002e6ec818f01e6388c03580e11c5e0fb402180db001618743128f390d861bc41b1802b083e03bc70f8317078a0de471a400b9bb2063c0798e2300d6038471783ed0086036c005841f182603bc1e28e331c6a011c70f825906c60044792802a808f0de423785150f6100460798e2300d6036c062801106323d8c7148f2f00b2044a015c04301c238bc0798e2301de38d41f680db083e0f143d68dd9031e03c45ed80c501820dc43a1846708d613fc6ad846f1c3e0a0c38b84b509220cb41de85bf0062176c0a3400b9bb203c403580e11c5e0fb402180db0dda1ba4792800b00120ddc008814f1b660dc42338fca801703cc71180c504ba097c12c8e271c6a387c2b6800b077e17cc3d8400b81e22f6c070802b1c5d00060708e2f1c620fb4000800b1c5a0c9c02f8c7901e203cc5ed8e2304be09640238e351c3e1bb41bc8f3900570f6c015405f9c6200040058e2d01c238bc1f680670c5e1bc40238e2301ee376402f8bda80cf38c4000800b1c5a0c9c05e806717b603dc7118dd904be096471a8e1f06f215b41e28ecb10321ebc7028cf5021a06f40e440679bb2017e02f815519e9017e03a80c100cd002e0708e2f07da030400586ed0dd63ce436c862900be388c07980f718f237641e487af19ea019e0a784790149017e0708e2f04ba097c12c8e271c6a387c0338c790792206470281bd01c638a402f809f08b63762071c1350922125c2948db2813f031405e831f006a0dfc761851f0215019e70f80e11c5e03c45ed80671c6609ec3b88e0480cf38d40708e2f01fa00ae0158e288017010c0708e2f01b6107c1e483c718f238a40798e2304be002a000c0e11c5e38c41f68043000231e407880f317b6388c03380ef1826011c71a8e331c5a03f41f48e2880cf2f6c03280e11c5e0fb406d86e906ee053c3d58db2808f010c0708e2f01b6107c1e28eb10086038471780ef182638d471985170f5a1b547f1400181c238bc71883ed0086036c06280830002356c03381990e3a18ec374871b083e0f141e683c91c5238b475884910966119c5f8400180023762005cc131c6a03f47194001810603847178e3107da010c061804708ce027c35d800900ca00040058bdb01ee388c1988e2d0792038c1d5824f0496156c7028ccb1c3d027e02180e11c5e036c06286e9083e0f345f88e28808f38c40c7808301c238bc1f6804301b6011c38e8f150dd2124420f83c50792049a023c04308f220d2021c0e11c5e031402180471c660e641c98bdb1c5203dc078831f17e2388c63c8dd906fe119c23c84751c62168425f818f1ab6019c0e1825f1c6a027c67741c381c238bc1f6808301b6184478a83c507921244093ceb11c59027e12c8e1f0b0e070a023c04301c238bc062804701fa10cc28b846708ae373471880f701e214847118c791bb2027c31387130075011e02180c51c6a011c7148eaf0a3617d2023ce3101c238bc1f780db072a2f6c07b80f11c4631e46ec859b079a027c25f84228087038471785031c5603dc078806b070e0e347118c791bb238a47198083008e189c0218e3504be002471840439c6237640c7804282270c841bc83bf06ba387c2ad84f504763812023c053013e0f141e48e2d0642011c1ad846319e9027e40c82171c09010e0708e2f07d601ac08980431c59011e0f5804709ea3812021c05301e231e40418dd901ee388c06d82171c0a010c12781cb0c4e027c31c83c5024e33d20e5c32101c2036c075871d1c4e096470f83790ada11bc15585150a22154c2918d8c8227014c0788c790106376407b8e2301c238bc1f5806b01b6031406183c9063a085c70280431032093c313876b0d7603ac12c83ab1c4e387c2ad8591055617cc2a987c50646117a070c0f917b6019407a8c790072020c6ec80fb1c46030405e814f02aa0f8c67a80a5020e119c23c8e2b036e38c40c784ed0226187479c86c301d6038421083711c4e387c714831705ce072c02e803489db03e45ed8dd9029e03040aa8cf5014a11e408384eb8aba12ba1bacbdb1bb2053c0aa8cf5014a119c23c83751c55132e0528cf483d70d740f583c508b71ebc67a445797b638bc28183951d5e38a21f1cdd917b6053c0aa866d19e90d9e0e884eb1b2e3d32178c5d115fd04b66d2812d07050af6197859505790afe0188fed1b220ef20c2cd6b091504ee08e854b0352061205bc719124627ec15f8b551f320bc45ae80b71616335419e8ace816f0bc45ae82bf16aa261c3c08a5313f62b3c2408b25016e2cec09d8a8a816f173421d80b71e210bc615f8b551f32261c3c08a5313f60a441788aeb06ce0f8c59d84810afd0f8e4c3892313f61e0452982f115d6026422b8a8a85e32a2c15f8b551f321e0452989fb0522248c178845b1676059c27683e30876132a276c11d1245116e4fd89870f02294c6d2857e87c70a9434686950e12195c250818303020e8c04983e285e30afc5aa8f990f02294c4fd829116160bc415286950df6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad44f44049808e010c13280410f0228dc4cd80490096293c11183690f02288c05f861f1416295c1d28a3e80971e044cd8a0b06d229640cd8a57087a01f2024c2650915011e3c0835680871e041ab804304ca01043c080b70c6a266c51b8047145a08cc37980490526282a024c43703e6184c0e684cf0992295c3028a4e808f099402087810086266c08e8a37016e286412d836d008e34842a18a58808f099405b80430f022864728804714b2150c036404790521312021c26505c20b744dd82dd05c209944ef8139016e1e041b6848b04b6010c0238159011e37046c58fe71821010e3c080b713be0db4245825b1ca2010c6c54047816e277c1b68d2100873704500404180820b7417088da80831e0447382e3119500ee6ac824f1ad9003e02089e7001e274c01d86f70196236201dc9a9008600ec3c08999052a01044f3800f13a601140b388d8808b1c343538732807700ec10289a90082279c3c0899911b2059c02286a709de24ca022c0190ebe36da020c043008202ec49989c5001e23646208642808310c44d4878113320a542e389a9040a003c4e987e1126608d430089f11a0214144fc827f0896133c4ee82fb086e0e8c39f400f9b9e1e040078043017601044f389990b5212040ed80470d6a277442e89b900760cc409c85e90eb61a6437f804505ee3a9c16b828f06da15bc2eb89f8808b04dc4fc836d1ae208546c54041801e003446c848113ba10ec02289f500821c343af8047007636da023c019017e1782020c9c5008208142d28e9e808b1e04025400f801e010e4fa803f8f02073a007c361090227741a8803f001e279c21d80e711b216a436e803b0bd21d7438580418ef626a41d186b6807f010401d803e808316a41a886dd0076010442a85e88083279c2f3811b06a2236414c8b9f012616940c1403f807e27d43c080c8807f24cc1a8800f1b2226a42c08205003236dc11a83a30eba1a9439b856501a2133c4fc403b8f0202aa01cc05516f500de487836d11fd00ae4b18781144a273458185cf05222c041788c750aae2bf40e882dd109d00a60d18e8d094900262098008800300046ec40118f020512005c48109b90006000800b17b600446ad81490eae33d2008c40f00162f6c0008011193a38c467a800100c638a40248db302f235ec7a38eb91c0a31e401080df063638b40148e33043a388c3ac8fad1c4e189c0d0813f02823e4c1738e2b036e05ac035837704be38d2014ce051c52139c014814102860cc406a826d1c5616741c480e711f100a6024846708f238ac0db8319071210841cb81928023002c5ed80010ead002e03a8155029e33d4083800b002211e47328141043603541be401180ea38c40aa8cf5029e041c0728e2b002236cc094845508c6075471484af007e0c6409280a700aa31e40bd831b008a0f3471683c5022a38ba008c07502aa33d40a78107033a05c2005c0751c62063c0aa8cf5029e041c07280650b6e16ec0058c79010600e401582a9058a0a5c2ae8e29006e00ec71581b7005200442078db2802338c40c780e502f60042014c0d304ae01cc79384671e4a1082008ce271c62019401482411c3e098c008403b88f23f2c6d9817b06360cc47164037820e15747148075095e0e5423c8e2f014e102a015c00b18f201d40aa8cf5029e041c7288e6508ce38ac0db84eb005300a418c83710d9a189406e400b80ea05540058cf480230bac0428f6d02d9002e02a8f1b029d000605e80c1000216dc6ec800b18f203c45ed815507c633d402a82c0801738c46ec80e11c5e12fc1f6804301b600dc20f86ef0cc214f40088cf51bb200ac060817b001500de0708e2f079a00dc714401181c238bc7188dd9097e0fb402180db008205fc0088e29006e3cc404e40378056038471780c5078a0f243fc8e2c805700042de84a5000203044474011879a3cc43ec400b819a36ca004c41703a500060708e2f1c62000425f8dd8800338c40008e2b001631e46ec8011010601ac0708e2f07da010c06d80c5031e00dc07680091e4e3d8c374802b1e5e107c5ed83c507920f3407b8e2d1c52388c02985a1022638ca01bc01101c238bc1f68043006e2f6c07b8e2304b2387c01d86ed0dd63c9436c8629008e38b418e83c91126040c1d4846b1b6612440bb8d5a808f038471780c30ada011c40c8ccb1c09011e1e283cd06f20c84714403b8086038471780db083e304c1e283c91c66011c7164037831e038471783ed0086036c062802b0dda1c5420f83c507920f347168e2906021fe2015c07501c238bc0608f25029e055467a8107014a119c13980298aba38a2008c06b01c238bc1f6804301b638d40088e2301ee37645ed802b1c5a0c741e4841f00521bb437580370db214d2015ce350022388c07b8bdb1bb201ac02180e11c5e030401580590ea21ba4389803b029e055423384ca80b300447118dd9031e03dc5ed80e11c5e0fb402180db018a15f40878e29006e1bb438a841f096a0f1424887f8806f010c0608f2507ae0a142338d5b02aa132a015cbdb1bb2063c04180e11c5e0fb402180db0182002479386e91e4a107c0aa83c519ea0dd402e84631b7d0046041806b01c238bc021825f0b3603b46ec400b800238ac0358e310086038471780f31c4637640058e2d0112004471a825f0b3603b2008ce2d01e22f6c0708e2f1c62) (ReplayFast.packedGroup 6 0x180c4cc40f781ee012a0a1c6c1029504d614f80ea82570a7c01c41278a4a176417e411585a224d2089c04d0199043e28e8eba821b155c58d41038032178c07ecdb70eba1a3c15380f78bfe03aa01ec2990079028e24e80a309321bf2079c53109be0ce451340e182b20382078c1cf148e17445218a450a76132401481f5023a237a077c291097903b629f823e812b025414440c7818e18d2075c00f140103962a18fb881c3152411b40dd8246059c41e892c81b304746a140af8606334a01cc78113e203844f689b30a86373c4f982e901ba155c4f584c90072120c015833d09d21c9c37d80a108b900e66e789f301ba26cc4f585eb01c227b4264899313e2150c4ec848906da04e41fb83fb1ae200e4199816f09d232c43938159015d00e601480d91afe0cec4e0803911a62784071c19f02ce34da070cdcf0ba227ca06ccdcf13e617444f68dcf13e603842a389f1040a15ec4f5892f136600a411a80e9170e1ce419e872d005601c406c40e19b9e27cc2ab82e901bb373c66e89f281b3120c4ec40bd817a012a06acbbb0571020677380811f99017e2ff800e8053100c014855700be0ba473f40738bde342a02fca8100e600a40da85d100bd00a620189a314fa2a044a481d10052174453f81c1023a23a2069c02b067a31ea02fc9a314c6120c017c0d314fe281453a805f005d034e53f8a810a86298a039c5ff150500be42d8029140a29d409c8d8914ea33746218a63086635c41b6855514fd00a63c082dd1409009636f890e80270354262801318861a142fa860d0bf616d418384a7094605c40978d01005e01cc319886d057e122a009c4c501aa034c0608d01002602fc03981b88027131406981650652030417d846f01ea03e4680801308121e0401480d9091607540128163025e17cc6c88315066603741698215001a0b9405b893512e225144ab82d106da04e465840dd81ba0384167854d13f224845748453130903862a0854503a5037605b80dd0a8623fc4dd895708a62a5a06ec98b15e224a40478c6281b319ec06980c1098a059468080f90f0200a42c181290256216c186814c81a7131406a87811d2a141425382fd10b616d425184a501b2034c2c6812f10c6119409540d981aa3a5428280dd1d2a03542b980d881bb10c42c84013898a035474a80fb002614142258431085d036e53c81391415035606a84c507fa0bea066c78106d103260f08781141502f63c082dd148d02ae4f489150a9628fa02ac0551289028e6a78e56813f047448d409d9ad602ea046c443094a36443ea8b7a80ef21c4455834480731dd42218d9100723c8203ac5cf0d7901ce318807680d705541f0405f86da153a02cc4d509f5015621f8a4e80971e044cd806b1f8a392c02f804b00b227dc10283690a723acc1aa80410cba015424089df0cbe04e46a0815b1736085c10e8f4702b901ae02f806b016e01b62eb809b061606aa035c05f09fe012c2ac4067846a019a025c05f0aa602dc3c08369140214e44cd89ab009608147e280668097017c2a98781016e392c02c87e7133601ac4ef867502720db4025815902ae2f1c7f38d4880971e0402f805913361f9c2a980b71c9601ac4ef813906da122c33a8041011a26ac025826f08620d446b589e900ca16540b38cb1021234da025c0410f020da402584c101320ffc628406b80821e041b48481035e0bb4094804b09820fc2033c2950b96133c2bd80e919f2033a032ce5100c73a34232405f80ba012416e82e11ba90176024801d04ca0b7417089f2809300743c0804900ba0994523405d8f020b8c4c94053886228fa026c781039e37ca024c2650f020124171867880931e04132801d1b9e266a01dc4130d1500763c083570076120401d8485003a26ac3c08369000a010416d82ed025201540248349009501262428781133601244f48f5909c901262248bb70c7d00763c0803b090a0da40028041023a0b74505804d1e8e012404c8a2314b2017c52782bd003a340475c404d8f0200ec242836900820b6c02e804b00a60264146804d009101763c0803b090a0b745058041023a0da400282db14b2017c5278d3300ba02dc11381cd03c21a4c39d80e9035e295a02ec03b0f02001402e405f83a2078434987250f1e02dc02ec1910c7d01661b989ba80ab0f2c4ea40538f020da402080a900960264024404b8f02271c16e8a2280931204021c2ed06dd00ee023826500920b7449a8049008e099416e804300820b6c01d82ed0252012c1a489c680971f9c2cf403b8092011c13282dd13be04e4021804105b6012c11189f700b2280402e805313761e0416d854903e201546b6803b049610346b4405d9e8e08a40f7822a80b3099402482dd008e277c021822313ee04e43c082db051a280402c8d3b1e8e028c1ee801d06a626ec0a185490cf90166132804905ba011c5008043044627dc029826500920b740238a01051a27dc4ef813900821e044dd854900aa016465c81571aa101663ab806c80ab068c728823119a205ec67440538092011c13282dd13be04e43c089bb0a9231547f38e5116e60564001404b8092011c13282dd13be04e402180410f0226ac14a80530516090c025405384ca012416e80470082010c4ef813913560a5416d804d0f0207c4025404d809a0c92025c9c713be02fc4d58099040a21f4122833f1892)) (q (ReplayFast.packedGroup 6 0x161459640898c062c4a043c78109062c5c51e848713ce2cbc0f289128107020c0e9406d8c021d74347806c810b1e0416f8a3c810717fc2978aba80ef31fc09e824d1c1d01c65f18c110a12307a036c0391f5e04aa02ec29d0269014657a81cf15f60a4c01785d115ee12f44b0404b80262d1a022c1671fa21bdc02240498982010a020c9c711b6026449a403f86f6085427b830d1ebd00ee020803b009200fc44e40498082012401d80511b6e1f7c01d8781061220240e6804b0f75014601d87810082178c02882df01d501460208808809700ec041808704aa19fc60440498eba1a94020803b0bc6209c39e80ea808317fc01dc03b0082121c02487cb005e1e0c08e806d102d012624280490eee1214024802f024201b43be40498092194c34886f70096048c22c85af005e0a82025c2330fa101260428083023e060a020c7a1009622b445987c1008221943f280850106021c69c86550ce21cec331825280831e843e0804b115a010444f80850112020c04387e510562e0435486710dca1cec02482550c461592020c04b115a1f0402087e480971f943d087c1010a020c043882b0e7a1aa435586710dca195c3578d39113e2194024850f01cd010604180870ccd00ee01d804100961f9404187a102761e04407404b80ba0144315802f01120214038849f094216bc2d385ab086a126c04180770f02012c3c340778112021c24185d30d0a1e0442d88170af21fc417b873d092a1aa434d873b056a159c098885f08fe14942c380d506fd01c6042870d0e221c0c32c86ad01b21cf42e882f300e2206c241878280e310ec256846d1025014643f8051023e1dda036cd5f0e7901763e98085103e1cf4355865701b21e2a028c12110fd012e09d87f680830214041803b00821f94415873d0d521aac33886e50cae1e8469c818310ca046c6c887c100930ccc0448083010e1abc44f83d306a2214a020c62b0092014402087810fd10106024804b010a0102028c04b010604ea025c5cf0efa020c043873d0d5219c435784d90f29012602486030f39012604287a90083209406c403b912a1ed401c87910b9e020c043803b005e0474772403b83a21364445402f805e0b74170804b05b635f401782dd05c2012c16d85d1007601044fa89f90992337429c82b10092271407680b313ba120c4e94049805e0b7402082e1009626a42e8803b11b201244ee8483025a274c19589e6809300ec01782dd00820b8402588d90352173c15885d113f21e04233813906da199432f8d488083180c01dc041009200bc16e82e1009600e4243805d0bd600ec15885550aae12143c0807902520df402889db0f2e0db409c865f1961014601782dd05c2012c01c84870076172c1588485099201444d489d313ba0a5425540518076132402e802f05ba0b84025855500721214024807906fa121c2f582b10a721e04028836d0272008c4cf88cf0026197c07189ca80a3272406988d0809300bc16e82e1009600e4243805d00760ac42ab8539090a01244fa89db139e080c4e14049805e0b74170804b0072121c01d82b1090a13240248051139226fc07084b680a3008c06689bc8093274c4ee80771389010601782dd05c2012c01c848700ba00ec2e582b10aae14e424282050026010402880491352274c7ba85e480a326844eb89c9052a10e419e85fc809315ec01785cb05ba0db409c80710e561cc439087370e0e31b47bf847108e6124c4e54041899e172c4d289f513b619244e7403b805e0b74170804b007201742aa848713a2269c46b885b00260bdc27289e2805f012401d8555005e1e045288669005e00ec07b82b1009214e43c08485090e01042ab85551466292432281d1128101062aa8a28807703dc171802f016e010402487810aa6293c29c811300da295c03e8a0a805f0ac402880f70076121c27f8781090602f4387802e817b032427080f700a200ec2438781017a20b407840bd81ee012406480bd023a14e43c084c90c063e8c0fa40c980a200ec24380490f02155c39a403b817a014407b82b1007601242ab80c90092155c24285390f0203945038a31144e17241b68233086e1be437986d30dfe11a423884c71496054c0a8839d07423ba41998a1d044a28ea072c11d009214e43c084c901a6280c0fa81d11275034e19e82011ac100ee02882b1017a04a407b80490a721e042ab803b00562904264833d0402034a01dc489023a00ec0728603141228ac1958a3c807700ec215835901e63462072c4ff0259033619d83451e0a039205ec05101ee02f402487810aae238402485570562032424284870f02004c0668121067a28bc13c40cd8f022372064c4850f02293451a85eb090e07fc51540bd8f02237c30188e480a301043c080f705c6296405e80f705c6051c066878114b2004c51f8a0b02ce03240288ec50b8220f2028c78105c6004c51f8a5905620a4c0b380c917023b1467b8a5705ee08b402881488193059c08e82e30f021a9c35486ab0d221bdc39d8657019203a40c181cd14ae026407380cb14460d4451641498f02004c51f80490a720b6c64b8a3706da10ec7ce84c7062a0a341088185079e15c20a3c4ff0ab2012205ec603017903de0248781028e265c07b898c828f17442a9804d009503de3c08049028e00e407b8557090a26644ca84871322008c4c741478f02) (ReplayFast.packedGroup 6 0x47449682a105ee1a342fc81370f02170405b805d149d00c64fb8b07005b01d406e401b898a006c243812880430744153401b99ae310c20085cf0bf2006c07c84a68037173c62185f90036100407d84a6803700bc2e78c43090e17bc2428433003615542ab88050016004c03782d50f9a22bc010802d044201840268209015500b602b84250496103472140219a521094125824f1c8607741d9401b890e00842e78c43080217e4243855706b20d7c214801b05f100866218401006600b401880210aae15541ac80b5070502ae07a83b1085d0296009800e814317340f4409f91ce1734487405580aa296452781c1133502764ef811d121d021e0528141088e1192041c0d7056501460dd82cc8077150c0054023882a002a007c7810106021c011800f166e014451f89e912f200bc2a4829101de3aec77080b70d1a2cf42eb86a30b0e17dc17b8a7b01622df2007c051010e008c01d8ae101561a4c39d809d0a6e0a6405b8351005e25e451f88870106180c76b8b3114f6003c0748b1900ca2cf409c836d1b8a039c10a8d70813b008c04380ab0d2a1bec4f48915023a00ec5708051110e2bec6e98b190c06003c598403b810e008c028869f0046021c4bc84bb0046021c48a809900a227a451f8291110a020c20a809d15f6120458c85cd005e02ac08e81390d261a3434a80b90dca1a6437f8619034a069c1ea83d11d4e0adc0af8267071611cc1f9803b096902760418023010e245402886470dc61a4405540878bfe0146011800d167d008e04385cf0046014426c8b2a80a3180c0284091814200aa046c38f001502161c8800a80ef0e2c0054017867a002e29782cf056226ec47f800b154e01dc03a8abb01ba29aa005c01700ee02142698a6b03a626ec47f82b1157602346b581cd1e9a1a343018089158a10ec005408d91fe255c54b809914d62aec0b389bb0f0234d450c4085937629ac149895711fe0ac40e98ad3010a2a5c03b8abb067e180c26e8481158902162f38537023602dc267857b058d01de009855080db138403680170c7a0cf4102807518ea14e40178c7b1d461be42d68e5480db00ac3018b0c80bf084c10f84f880bb1bfc34c8291115204e415b850708e1014e0298a56809b07140d8404799ce14643044045801a392a01eca37165225c40778b20803b027c01c401998fe01dc1248c84801b1e040228047000a0034007c5930c7d003601e800d008e0114046800f00320074342804d1daa0402026c405019d00f6022803d03161a1201ec01d001e003402385e3007a017c247403d808e0034007808d0bc6013401e848e809b0074007800d09a2135c0d880f9051a00640e684f304520b6c02e4045801e0034023808d0f02013400c806d007a0112026c00d0f0202142688005001e011c225804d060a14b2042c047001a003c00e861b00bf02742f381d9021611847da40458032040201ec09d075e0d4401e400f8f02003c006809101ce0ccc269809d011a017c16f85ff01ca021414e8a2b1412048c022400f801a02fc048830909a6027405d85ff001e0a7400785e90eba1a3c04b82a08177171c2e18dfb03fa091c4714091801a0764023826f001a024405d85b10c36003402380bb04de024422685948177011c006809109a600742f185bf0536042c6c780bb035e123a05dc00d008e007426985bf0536042c6c7861a808f0074006808d0176034c02384d30d92149c20e81bf0266183a023c00d0032034c05d81cd008e0172069c303009b17e400ec00d01c2003406980bb039a01342ed85d70bb216d4046807501c6183c225801d09ea119408d8047020500760b981450032001405d81cd0bc6007407e811b1fae1652071c00d01a61b6c05d40e1814e38f403a40d38bb6013400680050b66038407184f709f6085406940e5801e0b7c47240e3801a0d4403a40e1860a0c1c29640d98696371206acdc5042213ea026c5d9047900360268781039e00342f180070bfe0f9c48e800f1b6e0aec3ae400d8f0202340e787930b0e00642eb800d033e0d042ff891d166a2a145ab8e53130501762f18db70eba17fc347805c801b1e040e783d901aa003410b82150422098418a8307027e0abc0a640d5800a167c0fd40cf883a0f0a046c781039e023400983d880db0734036405d80ba003a046c08d0bc6004c247408d8026178c04680bb040e0594246408d8bc602340678d90811b118c04640d384220c52036c2c300da36da067c01306a20b6201dc71b007501c62808070819b31440bd8d36819310ec04440ad868e325a04dc94d0bfe252a024c9d510ce2c0c0568a2d05222c44064809b035e02dc01784bd160e1b1402440c993aa2c0c0568a2d05221a142bc8c9705ee004c57d8a7310ce2c3c1da8fcd019e1aa4267873b016e3a840c4863f15b100ee01d863a817b2bbc4af823514d902ce0148601080d0226351870902ce08e467b4087810612142e78023005e19ec58a82e90ba21e0459986651476197c3684051804619ec59a4023810e022427080230f0201444e540238106180c05980390ba212144f1802313ad02ce04180b3005e0a8a059c0830c0607444b985d1090a25d401189688113021c04189e715f225dc19e826b10621c9c37d81f9122501460288a6e810f1e041748483090e021c044848307f6121c01780830c0628e42e881390cca))) (q (q (ReplayFast.packedGroup 6 0x1a4064802480ab17b42048d350006059c0b480cf0482052a020c037014a00b400d800b021a010407282f70006059c18a811902d207dc62f403d816e00bc006800700aa052426f84110e4e1ca4373869707aa152c020402d803600bc04f802d002603b4030809d01e203cc00588210d261a3439d86a3014a0e9c0588773046a034405b402d81da03cc030802f00161e047f588210d1a1a5437d80a5017e02dc040802d090200f4024409f8036027c009802f00c2002c3c08feb10421a346808113014a14140d780b7010200b204fcd0100360184076802f0162044c0058f510d261cec28280f101d202da04ec7811fd500860e88d9d0041020e0a282a080d73fac16580ba80d3027404d403d8066117201bc037051a06442538136806f027c034803d003602dc041803708ce0a34054802f00160c4c03580cf01321e0400180db04e1027e034803d003602dc041803708ce0a34054828b005e002c02087810006038c189830f02d2394464581f7055900de14680a90036027c01b848101f5027e00d828d01521e04021802f001620840e3809e808703dc08180990902010a04fc28d0152006c012810100361204021809d8132033a012c0a502ce0b2c69a82f7192e0092041c0a5051a00bc005811300c203c43c08feb10421a4c346873b010200b409380b101d2004a040c5cb00c200bc02ec43b00b900f600d80a5016e00bc005830f192e00f4030802d01621e042e4843b1ea202047f5403d861e325c034801b014a02dc017800b010603ec080810b0f023d4401e86930d1a1cec0748013011203541a8812a81070c3c64b83130036029405b802f0016020c072878102ce038c09c829500c6193c37981831ba6024c070818102c205b40328d7080c7039421d87090d46128417a83a3045a04f403185f88107029421d80b70b9200bc005806b0f0202ec410808180ba1a32035c0a508760c3c05b800b1ea20a4c3468697032a00342fd84c5011218b2034c01b014a02dc017800b00de03b43c080b90522208434687090d321a8c187809b192e3f74165816719ee02ac0c681a71dba22a405084b1099e01a201bc01b0082010a005c01b075a121c052808f001601843c080e3006e004c08a806b016e15ec26780810f860392040c487052a0392035c487006e038c0728295014a121c03080e50242004c240809d022a0cfc2cf80f4806f02fc2438481013a038c09c85cd00c20484052843b016e00dc041816d01ca11c414a81670e021a9438582f50942340411683a305fa018e2d98576806f121c05b81150902027407181390b9a0184052843b011e03d408d848104b600ec0b6802308e21c0438286e10da622d40bb833300c601aa005c4870236120404e80a50876023c017811d0f023fac04f81390102003408a80ef09a602fc05b803b00ba00dc34686cf1a1207340738d6b066603cc011800a81df38f424384810f02029400985e701e6058c1d380ef0bae0d5432f80b1046a359a077c487016e112c12d80370022361a040c487023a12043c08feb0522023c04e802f02fe1a6c75382f7022a03bc75d80b70d261a342eb850b0e761a8c0588081002505fe243802f0d1e3aec08a4015866600e40e88015005105f66498e5f049e386a0bdc11d021e3faa0bcc17d0281055e74084971b91043607a878101c601bc030809901ca00bc052806102ce331435386ab0d3a195c106818301f612041d640ff8b16055c07f400f821a003a005c39b001505de1cf800a82eb0e1c0054173872a002a0b8c389001505be20c800a82db0db400541658a92002a0b1c4910781057e248817282bb12440ba400f894a003a0adc4a9001d05661db800e82af0ee400741538776003a0a8c44f001d053e228800e821b112400740df81be079a07ec10d01f902b62ec80ac81ab134c06a40d989a603620a5c6e50c820e8c1e8403f805e002c1a884fd07f200fc2994149819e03d44ae84c906cd051e0e88f4d0d261a3439d86a301030a4c040414585260a4405d4031874e012a006c00d0061027e006809e80ab003402a409d801a0272029c00d00a500f6006803c80930034024401d801a00720a0c00d083502f600680bc808300340204115801a0452012c00d0049036e00680da808700340214037801a00da05bc00d016d04f60068fc4827700341404135801a19aa099c00d1ead04c6006822e825b00341fa408f801a023a095c00d15e5048600687e6823f00344084113801a1e8a085c00d1651040e0068a368203003453c40fd801a2c7207dc00d13bd03de0068a2281eb00344e340f3801a2412078c00d125103b600688c881cb00344d540e3801a266a070c00d13a9035e006898a81a7003452340cf801a29b205dc00d141502e60068944816b003452c40b1801a23b2055c00d12e101be006893480c3003446d402d801a243a009c63d001a08144938013001e0184017811d054e1a340168481164e10ec54681671e6e1e0417b8a57026e173402e80b6805b0034017802d151901860068a8d001a0814493811d005e004c00781671ea21a3434a86a30cae33dc26d8182805b0034009800f040a249c0168b0e80b30d3402c40578886003a026cd91001d012e0ea800e80670ce40054031923e2a1c7998b470096003c0198b21090200bc01840339e66012c007843b150e059c4fb8293005e) (ReplayFast.packedGroup 6 0x121401c800302de00042e984d918ea17444fa853913a627e400b84c90402000404b845c8007004c01780090ba6136417480030ba2004c242847908ee174c0008781015a1a140d1813f022210b42df858f007a05ac28980308007004c01782e90ba631d410b821d1e8e121401c800302fa3cd2001c0131e8e1214001400980260ba40098001025200bc24285d30be205347a3800b00073ea407c82ee8003004c1748013000200247d4800308c6121c712801102990026004800d0f02004c2438003128625bc4bf893303ca231a006c01300121e0433d80130002118c2438003005e00640b280150b9e197c01c896b127a0034460401992f624c449f88c303ca25b200ac01302de3a0c039800b1fce083c0aa802680131e04009867b002600bc00180010ba23e3c1998487001214e400a8019003a23644fc89dd035205b46f3401d803a293448e81e5163d00760878db1023a239200cc039148a043c5a24015802600242f58539005e000c0008463090e197c005816f0072005407e8a41122e003609c86768017004c1b280728013337400940018026121c00180350bde17ac2aa800d179a3d1c10e821703ae00dc3c0820b0016015c02681ed014e05a4414804f0182138c1b5863307ca0414097855b003a15a4000802f00310006004802f00020094134802c8013007c004802312fd00b66f58dc91926386c06f8e48803f24e4495895b12b2079445d400b802600d42f78487001a00dc0018781043a155410b800b08ca1114223815d062a00bc7a38287005a006413b8633066a007c2158eb9018a12e426689010c06240a016c8c3117222dc45f88c511820a4426480a28017004c01a800d005e000c2f784870f023f9c10e855503ae085c7a385eb014e05a43ab8829018603041f2824102be17d401680190016133403f84c312b500de33d8012801b004c01a85ef090e000c01b800d1c4a021c0a6400d802600d42aa85ef0006199400640378026000c01a8555014e0e040b485ef090e155c3c082af006e00ec006c02f001900ee13a8012806f06cc18a403599ae004a018cdb9085500967398e8502ea39ea009c005002600da010c03b00cd0076012815b029e00d2007c00f03c617e2009c0030919003601e800d17ea0234735400d82ea05cc5fb400782b20f7a001c483005e000c00e80070bba00340b280d701d614e40cd812d028e004a00ec483000600343c0802f003a0ccc24083430236011405985d9028a020c09a868d028e00843518013098e13240d68587016d00760018483005e00343c08481003a01140bd8134803b000c24187810902003402080450a3a04d2001c4830062120442081310856012401f8f470426086400e800319e2340c672824f027500762418481003900fe0188481108210ac24181310286010c241803109022104098842b0f0211ec23c803f171a34ac0428d1c807f068c01f8c1d02aa380a01fc04b00a605c40428c0717720d3c01f84b902c61624202805100e202da029cc0d02aa37da024c483005e00c42408841026210ac00e8d0a808700c42418781008611042328481108210ac09884f100be050c0d18fbd0222045c0608bdf02f1010e2418031005e110423284f509022104098842b00863d1c10e8deb02fa04ea021cd0b17f605546f540318086016c018808b06a201241118311065e13dc76b81070b66065a024c0430c4213cc6dd403188c6010c3108483005e016c08d8781090210ac0988125014e04240188dc50d0e1a2406c82150079010e021804906a2081c6b580590b663b5c0cb4049800a118c07384830f0204c4053802f0236110402480318282004c02280830d2604d404a86e5013200c41e840498212061c3a6812e80871e0478f87488083003409a804503a2010415286030522034a020c00d026603ac5f980b4807f305424b8c1a803b0074301808e807b39bc5fd80771ced00de002848e805b101425c402582a2054c0ad400b82ae39f2002c03700360094002802d005e002c052878101060514349868d0d2a1cec34c86a30df600f417b82cb00d63a9c04d81010902032c024403d802617ec09b8579016e133c3fe80bd0ac100de0028025005a006c086803d05ee030c062865a800b340400d8025002600b4017800b0f0200f400280b9016a047c28280b7099e15ec16380ba800b006c01680251a0200f4017800b10421a343c08037000a141405b80a50026133c454844b052213142968427066e0c14245860b05fa042c05583150b6600fa01ec781014a004c090806f01c603ac28280b7099e15ec13e80e4804b00b400d800b0f0200946808079000a09bc01e80e301ca0a5405280bf035e129c17e8167016e0e1407d85b500ea018c09c864f02da3bd40c181810126019423280cd0212057201ec01b005e00b43c08025007a002c041868d028a09bc00280791a0200dc05280bf035e129c17e80b7070a031c2d98075062a017408580ab007f00bc25e803b001a00fc10a8d6a807b002c04186950cae1a3435186930c2e156c05c80b500a602ec035816719ee0bdc0c180bf0bf6131412580b70af2102401d85a2804b13142f68409017e1e04016801b001600f401280a5005e038c05c80bb0086020c21d80890d190096005801b005a1e0405f8409007a02947fc815f05fe17b4017804101061a4c34686a300aa)) (q (ReplayFast.packedGroup 3 0xb2415080170d1a1a5435186fb1dda374c2ab80130b9e000c542800f163d0016017800b0002000c00488eb123a242404b82930009002e6be80128013180c003c02f0026173c26c80090006006c0008029052600ac0038917002e024460240078026006c000802b0b9e000c06e807b0666005c0198ae3000e056407f80308013004c00d802919ba00242ab8013000200ac0018917168a25ec5a181230ba22d042bd84cf058e1e040108a408013004c00185390002006c0368009046a074403e82510a56166448c4009802600040158003118225fc09185d112fa005c31b4005802e3012001c0030002001424440038026) (ReplayFast.packedGroup 2 0x260ba40008009012e004c00d80010012001c017800b14e2000c7a8868d0d46001400685cf001e1222006c47d0005002e00980090006001466e853902461e1400585ad0b5e0a3c149829d08b2182405786f90af2077c023872f0a1a2a22005c01300060014091800919ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28083 : (runProg 6 (evenMask 217) (s28083,get4 s28083 0) p28083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h96 h100 h108 h111 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s28083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4350,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1001 84),(R (R Z5415 u90 90) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2013 71),Z6850,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7478 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z194,Z4636,Z194,Z194⟩,⟨Z1182,(R (R Z5569 u93 93) u120 120),Z1182,Z1182⟩,⟨(R u108 Z2269 108),Z6976,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3534,(R Z7760 u111 111),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z392 1),(R Z5005 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1584 96),(R Z5771 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2619,Z7122,Z2619,Z2619⟩,Z3718⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5296 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1815 u100 100),Z6737,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2848,Z7267,Z2848,Z2848⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4392 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R Z5461 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2053,Z6884,Z2053,Z2053⟩,⟨Z3353,Z7572,Z3353,Z3353⟩⟩,⟨⟨Z271,Z4688,Z271,Z271⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5667 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7038 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u12 Z456 12),(R (R Z5048 u78 78) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u65 Z1692 65),Z5805,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z7156,Z2652,Z2652⟩,Z3776⟩,⟨⟨(R u71 Z748 71),(R (R Z5331 u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1844 u44 44),Z6755,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2897,(R Z7298 u80 80),Z2897,Z2897⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4494 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5488,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2112 121),Z6901,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3428,Z7641,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4930 u78 78) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,(R Z5689 u100 100),Z1375,Z1375⟩,⟨(R u64 Z2464 64),Z7056,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3641⟩,⟨⟨(R Z541 u76 76),(R Z5217 u86 86),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1731,Z5838,Z1731,Z1731⟩,⟨Z2671,(R Z7190 u80 80),Z2671,Z2671⟩,Z3822⟩,⟨⟨(R u65 Z847 65),(R Z5366 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,(R Z6782 u80 80),Z1922,Z1922⟩,⟨Z3018,Z7341,Z3018,Z3018⟩,(R Z4247 u86 86)⟩⟩,⟨⟨⟨Z87,(R Z4578 u120 120),Z87,Z87⟩,⟨(R u7 Z1141 7),(R (R Z5524 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2166 108),Z6925,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3472,Z7699,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z337 7),(R Z4960 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1404 12),Z5730,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2560,(R Z7075 u80 80),Z2560,Z2560⟩,Z3672⟩,⟨⟨(R (R u12 Z571 12) u44 44),(R Z5269 u86 86),(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨(R Z1764 u100 100),(R Z5869 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7225,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3861⟩,⟨⟨Z932,(R Z5390 u90 90),Z932,Z932⟩,⟨(R (R Z1974 u110 110) u118 118),Z6813,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3060 121),(R Z7429 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4304 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4359 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1005 84),(R (R Z5428 u93 93) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2030,Z6861,Z2030,Z2030⟩,⟨Z3319,Z7502,Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4650,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5578 u93 93) u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6990,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3550,Z7782,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5018 u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 Z1597 127),(R Z5780 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2632,Z7131,Z2632,Z2632⟩,Z3733⟩,⟨⟨(R u7 Z707 7),(R Z5308 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z6741,Z1821,Z1821⟩,⟨Z2863,Z7273,Z2863,Z2863⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4412 u93 93) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1021 84),Z5468,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2071,Z6888,Z2071,Z2071⟩,⟨Z3373,Z7589,Z3373,Z3373⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4704,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1341,(R Z5673 u100 100),Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),Z7042,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5054 u78 78) u120 120),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5814 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7162,Z2658,Z2658⟩,Z3783⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5337 u90 90) u93 93) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1893,Z6759,Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R Z7305 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4199 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4508 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5494,Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z6905,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3443,Z7647,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4935 u78 78) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,(R (R Z5695 u100 100) u120 120),Z1385,Z1385⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R u12 Z547 12),(R (R Z5228 u86 86) u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1736,(R Z5844 u120 120),Z1736,Z1736⟩,⟨Z2678,(R Z7195 u80 80),Z2678,Z2678⟩,Z3829⟩,⟨⟨(R u65 Z854 65),(R Z5373 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z6787 u80 80),Z1928,Z1928⟩,⟨(R u57 Z3032 57),Z7357,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4268 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4590,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5529 u93 93) u100 100) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,(R Z6936 u80 80),Z2202,Z2202⟩,⟨Z3498,Z7735,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4972 u78 78) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5744 u120 120),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7080 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3689⟩,⟨⟨Z620,(R Z5277 u86 86),Z620,Z620⟩,⟨Z1770,Z6717,Z1770,Z1770⟩,⟨Z2757,Z7236,Z2757,Z2757⟩,Z3866⟩,⟨⟨(R Z941 u20 20),(R Z5395 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),Z6819,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7447 u80 80),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4364,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1009 84),(R Z5447 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2038,Z6867,Z2038,Z2038⟩,⟨Z3326,Z7516,Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4662 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5653 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6995,Z2295,Z2295⟩,⟨Z3566,Z7818,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z427 65),(R Z5031 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1637 96),(R Z5786 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2640,Z7139,Z2640,Z2640⟩,Z3741⟩,⟨⟨(R u7 Z716 7),(R Z5318 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,Z6746,Z1828,Z1828⟩,⟨(R Z2874 u120 120),Z7281,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4474 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5475,Z1025,Z1025⟩,⟨(R (R Z2081 u100 100) u120 120),Z6892,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3382,(R Z7594 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z306 7),(R Z4722 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,(R (R Z5677 u100 100) u120 120),Z1358,Z1358⟩,⟨Z2412,Z7046,Z2412,Z2412⟩,Z3608⟩,⟨⟨Z493,(R (R Z5202 u86 86) u90 90),Z493,Z493⟩,⟨Z1706,Z5821,Z1706,Z1706⟩,⟨Z2662,Z7174,Z2662,Z2662⟩,Z3791⟩,⟨⟨Z811,(R (R Z5355 u90 90) u100 100),Z811,Z811⟩,⟨Z1899,Z6767,Z1899,Z1899⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7320,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4220 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4544 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5500 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6910,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3452,Z7673,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4943 u78 78) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R (R Z5702 u100 100) u120 120),Z1389,Z1389⟩,⟨(R u121 Z2535 121),Z7066,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3653⟩,⟨⟨(R u12 Z552 12),(R (R Z5250 u86 86) u100 100),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1755,(R Z5850 u120 120),Z1755,Z1755⟩,⟨(R Z2691 u20 20),(R Z7200 u80 80),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3837⟩,⟨⟨Z882,(R Z5377 u90 90),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),Z6794,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7383,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4598,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5548 u93 93) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2213 u44 44),(R Z6941 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3505,Z7746,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4992 u78 78) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5750 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2589,Z7090,Z2589,Z2589⟩,Z3696⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5283 u86 86),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1787,Z6725,Z1787,Z1787⟩,⟨(R (R Z2766 u118 118) u125 125),Z7250,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u84 Z950 84),(R (R Z5400 u90 90) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),Z6833,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7455 u80 80),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4384 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1013 84),(R Z5452 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2047,Z6873,Z2047,Z2047⟩,⟨Z3337,Z7525,Z3337,Z3337⟩⟩,⟨⟨Z267,Z4674,Z267,Z267⟩,⟨(R u121 Z1277 121),(R Z5663 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z7016,Z2313,Z2313⟩,Z3572⟩,⟨⟨Z436,(R (R Z5039 u78 78) u120 120),Z436,Z436⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z7147,Z2646,Z2646⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R (R Z5324 u90 90) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,Z6751,Z1837,Z1837⟩,⟨(R u64 Z2887 64),(R Z7294 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4480 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5481,Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6896,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4922 u78 78) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1367,(R (R Z5684 u100 100) u120 120),Z1367,Z1367⟩,⟨(R Z2427 u63 63),Z7051,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3613⟩,⟨⟨(R u12 Z503 12),(R Z5211 u86 86),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1723,(R Z5829 u120 120),Z1723,Z1723⟩,⟨Z2666,Z7182,Z2666,Z2666⟩,Z3805⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5360 u90 90) u100 100) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1911,Z6774,Z1911,Z1911⟩,⟨(R u121 Z2961 121),Z7332,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4230 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4562,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5506 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6919,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3458,Z7689,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4949 u78 78) u90 90) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨(R u121 Z2544 121),(R Z7071 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3663⟩,⟨⟨(R u12 Z560 12),(R Z5259 u86 86),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1759 u100 100),(R Z5860 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7213,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3854⟩,⟨⟨(R u84 Z894 84),(R Z5383 u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1954,Z6804,Z1954,Z1954⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7413 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4614,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1171 71),(R Z5557 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2224 108),Z6961,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3521,Z7752,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4996 u78 78) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1574 u32 32),(R Z5765 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7102,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3712⟩,⟨⟨Z653,(R Z5290 u86 86),Z653,Z653⟩,⟨Z1803,(R Z6733 u80 80),Z1803,Z1803⟩,⟨Z2825,Z7255,Z2825,Z2825⟩,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u84 Z997 84),(R (R Z5409 u90 90) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),Z6842,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7472 u80 80),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4354,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1002 84),(R Z5421 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7481 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4640 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5570 u93 93),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 Z2271 108),Z6980,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3545,Z7761,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5009 u78 78) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5772,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2620,Z7123,Z2620,Z2620⟩,Z3719⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5300 u86 86) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1816 u100 100),Z6738,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2850 u63 63),(R Z7269 u111 111),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4396 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),Z5462,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2054,Z6885,Z2054,Z2054⟩,⟨Z3357,Z7578,Z3357,Z3357⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4699 u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1312 u58 58),(R Z5668 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7039,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3589⟩,⟨⟨Z459,(R Z5049 u78 78),Z459,Z459⟩,⟨(R u65 Z1694 65),(R Z5808 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z7158,Z2655,Z2655⟩,Z3778⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5333 u90 90) u93 93),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1871,Z6756,Z1871,Z1871⟩,⟨(R Z2901 u54 54),(R Z7300 u80 80),(R Z2901 u54 54),(R Z2901 u54 54)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4502 u100 100) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),Z5489,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2115 121),(R Z6902 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3430,Z7644,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4931 u78 78) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1377,(R (R Z5690 u100 100) u120 120),Z1377,Z1377⟩,⟨(R u64 Z2474 64),Z7057,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3642⟩,⟨⟨(R Z543 u76 76),(R (R Z5219 u86 86) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1732,Z5839,Z1732,Z1732⟩,⟨Z2672,(R Z7191 u80 80),Z2672,Z2672⟩,Z3823⟩,⟨⟨(R u65 Z849 65),(R Z5367 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,(R Z6783 u80 80),Z1923,Z1923⟩,⟨(R u57 Z3020 57),Z7342,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4248 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z4580 u120 120),Z88,Z88⟩,⟨(R u7 Z1143 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2177 108),Z6926,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3488,Z7712,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z338 7),(R Z4961 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1410 12),Z5732,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2563,(R Z7076 u80 80),Z2563,Z2563⟩,Z3674⟩,⟨⟨Z599,(R Z5270 u86 86),Z599,Z599⟩,⟨Z1765,Z6713,Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),Z7227,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3862⟩,⟨⟨Z935,(R Z5392 u90 90),Z935,Z935⟩,⟨(R (R Z1975 u110 110) u118 118),Z6816,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3071,(R Z7438 u80 80),Z3071,Z3071⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4360 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1006 84),(R Z5429 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2031,Z6863,Z2031,Z2031⟩,⟨Z3321,Z7506,Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4651,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5579 u93 93),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6992,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3551,(R Z7784 u111 111),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z421 65),(R Z5019 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 Z1598 127),Z5781,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2634,Z7132,Z2634,Z2634⟩,Z3735⟩,⟨⟨(R u7 Z710 7),(R (R Z5310 u86 86) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z6742,Z1822,Z1822⟩,⟨(R u127 Z2865 127),Z7276,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4415 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1022 84),(R Z5470 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6889,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3375,Z7590,Z3375,Z3375⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4712 u120 120),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1346,(R Z5674 u100 100),Z1346,Z1346⟩,⟨(R (R Z2347 u111 111) u125 125),Z7043,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3595⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5197 u86 86) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),Z5817,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z7165,Z2659,Z2659⟩,Z3786⟩,⟨⟨Z773,(R (R Z5338 u90 90) u93 93),Z773,Z773⟩,⟨Z1894,(R Z6761 u111 111),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z7310,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4214 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4518,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5495,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6906,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3446,Z7654,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4937 u78 78) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,(R Z5696 u100 100),Z1386,Z1386⟩,⟨(R u57 Z2512 57),Z7062,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5232 u86 86) u93 93) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1743,Z5845,Z1743,Z1743⟩,⟨Z2680,(R Z7196 u80 80),Z2680,Z2680⟩,Z3830⟩,⟨⟨(R u65 Z856 65),(R Z5374 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z6788 u80 80),Z1931,Z1931⟩,⟨(R u57 Z3033 57),(R Z7359 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4592,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R Z6937 u80 80),Z2207,Z2207⟩,⟨Z3500,Z7741,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4976 u78 78) u93 93) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨(R (R Z2582 u54 54) u58 58),Z7083,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3690⟩,⟨⟨Z621,(R Z5278 u86 86),Z621,Z621⟩,⟨Z1771,Z6719,Z1771,Z1771⟩,⟨Z2758,Z7242,Z2758,Z2758⟩,Z3868⟩,⟨⟨(R Z942 u20 20),(R Z5397 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),Z6823,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u108 Z3105 108),(R Z7448 u80 80),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4375 u93 93) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),(R Z5448 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2041,Z6868,Z2041,Z2041⟩,⟨Z3327,Z7520,Z3327,Z3327⟩⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨(R u57 Z1242 57),(R Z5654 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2306,Z6996,Z2306,Z2306⟩,⟨Z3568,(R Z7820 u111 111),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5033 u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5789,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2643,(R Z7142 u111 111),Z2643,Z2643⟩,Z3750⟩,⟨⟨(R u7 Z719 7),(R Z5320 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1830,Z6748,Z1830,Z1830⟩,⟨(R u64 Z2883 64),Z7282,(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4475 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1028,Z5476,Z1028,Z1028⟩,⟨(R (R Z2082 u100 100) u120 120),Z6893,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3384,Z7595,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z309 7),(R Z4723 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1363,(R Z5678 u100 100),Z1363,Z1363⟩,⟨Z2423,Z7047,Z2423,Z2423⟩,Z3609⟩,⟨⟨(R u12 Z496 12),(R (R (R Z5205 u86 86) u90 90) u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨Z2663,Z7176,Z2663,Z2663⟩,Z3799⟩,⟨⟨(R u1 Z814 1),(R (R Z5356 u90 90) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1900,Z6769,Z1900,Z1900⟩,⟨(R u121 Z2955 121),Z7322,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5501,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2131,Z6911,Z2131,Z2131⟩,⟨Z3454,(R Z7675 u111 111),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4945 u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R Z5703 u100 100),Z1390,Z1390⟩,⟨(R u121 Z2538 121),(R Z7068 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3656⟩,⟨⟨(R u12 Z554 12),(R (R Z5251 u86 86) u100 100),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1756,(R Z5854 u120 120),Z1756,Z1756⟩,⟨(R u84 Z2696 84),Z7203,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3839⟩,⟨⟨Z883,(R (R Z5379 u90 90) u120 120),Z883,Z883⟩,⟨(R (R Z1949 u46 46) u54 54),Z6795,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),(R Z7385 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5549 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2214 u44 44),Z6949,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3506,Z7747,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4993 u78 78) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5759,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2590,Z7096,Z2590,Z2590⟩,Z3707⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5285 u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1788,Z6729,Z1788,Z1788⟩,⟨(R (R Z2767 u118 118) u125 125),Z7251,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3942⟩,⟨⟨(R u84 Z952 84),(R Z5401 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1992 7),Z6839,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3255 127),(R Z7462 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4387 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1014 84),Z5454,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2049,(R Z6875 u111 111),Z2049,Z2049⟩,⟨Z3339,Z7526,Z3339,Z3339⟩⟩,⟨⟨Z268,(R Z4682 u120 120),Z268,Z268⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5664 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7024 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3574⟩,⟨⟨Z440,(R Z5040 u78 78),Z440,Z440⟩,⟨(R u1 Z1666 1),Z5796,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,Z7152,Z2647,Z2647⟩,Z3757⟩,⟨⟨(R u7 Z725 7),(R Z5325 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1839 u44 44),Z6752,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2888,(R Z7295 u80 80),Z2888,Z2888⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4484 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,Z5482,Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z6898 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,(R Z7620 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4926 u78 78) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,(R Z5685 u100 100),Z1370,Z1370⟩,⟨Z2454,Z7052,Z2454,Z2454⟩,Z3620⟩,⟨⟨Z519,(R Z5212 u86 86),Z519,Z519⟩,⟨Z1724,Z5830,Z1724,Z1724⟩,⟨Z2667,(R Z7185 u111 111),Z2667,Z2667⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R (R Z5361 u90 90) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,(R Z6776 u111 111),Z1914,Z1914⟩,⟨(R u121 Z2962 121),Z7333,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4243 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5521 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6920,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3469,Z7690,Z3469,Z3469⟩⟩,⟨⟨Z334,(R (R Z4950 u78 78) u90 90),Z334,Z334⟩,⟨Z1394,(R Z5722 u120 120),Z1394,Z1394⟩,⟨(R u121 Z2550 121),(R Z7072 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩,⟨⟨(R u12 Z563 12),(R Z5261 u86 86),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R Z1760 u100 100),(R Z5863 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2719,Z7217,Z2719,Z2719⟩,Z3858⟩,⟨⟨(R u84 Z906 84),(R Z5384 u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,Z6808,Z1957,Z1957⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7417 u80 80),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4624,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1172 71),(R Z5564 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2225 108),Z6963,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3522,Z7753,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4997 u78 78) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5766,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7107,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3713⟩,⟨⟨Z654,(R Z5292 u86 86),Z654,Z654⟩,⟨Z1808,Z6734,Z1808,Z1808⟩,⟨Z2826,Z7259,Z2826,Z2826⟩,(R Z4064 u78 78)⟩,⟨⟨(R u84 Z998 84),(R Z5410 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),Z6843,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7474 u80 80),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4356,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1003 84),(R Z5424 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2019 71),Z6857,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z7491,Z3317,Z3317⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4641,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z5574 u93 93) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2274 108),Z6982,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3546,Z7762,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z398 1),(R Z5010 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5776 u120 120),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2623,Z7129,Z2623,Z2623⟩,Z3721⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5304 u86 86) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1817,Z6739,Z1817,Z1817⟩,⟨(R Z2851 u63 63),Z7270,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4403 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),Z5466,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2055,(R Z6886 u80 80),Z2055,Z2055⟩,⟨Z3359,Z7582,Z3359,Z3359⟩⟩,⟨⟨(R Z295 u78 78),Z4702,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5669 u100 100) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7040,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3591⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5051 u78 78) u120 120),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1695 65),Z5809,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,(R Z7160 u111 111),Z2656,Z2656⟩,Z3780⟩,⟨⟨(R u12 Z759 12),(R (R Z5334 u90 90) u93 93),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1873,Z6757,Z1873,Z1873⟩,⟨(R u57 Z2939 57),(R Z7301 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4192 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4504 u100 100) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5491 u120 120),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z6903,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3433,Z7645,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4932 u78 78) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z5691 u100 100),Z1379,Z1379⟩,⟨(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),Z7058,(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128)⟩,Z3644⟩,⟨⟨(R Z544 u76 76),(R Z5220 u86 86),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1734,(R Z5840 u120 120),Z1734,Z1734⟩,⟨Z2674,(R Z7192 u80 80),Z2674,Z2674⟩,Z3824⟩,⟨⟨(R u65 Z851 65),(R (R Z5370 u90 90) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6785 u80 80),Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z7347,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4583,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6927,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3489,(R Z7720 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4963 u78 78) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1427 96),(R Z5735 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2570,(R Z7077 u80 80),Z2570,Z2570⟩,Z3675⟩,⟨⟨Z605,(R (R Z5274 u86 86) u120 120),Z605,Z605⟩,⟨Z1767,Z6714,Z1767,Z1767⟩,⟨(R (R Z2744 u54 54) u61 61),Z7228,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3863⟩,⟨⟨(R Z938 u20 20),(R Z5393 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6817,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u64 Z3076 64),(R Z7445 u80 80),(R u64 Z3076 64),(R u64 Z3076 64)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4362,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1007 84),(R Z5443 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2033,Z6864,Z2033,Z2033⟩,⟨Z3322,Z7510,Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4654,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5582 u93 93),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6993,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3563,Z7785,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5026 u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5783 u120 120),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2635,Z7135,Z2635,Z2635⟩,Z3737⟩,⟨⟨(R u7 Z713 7),(R (R Z5315 u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1824,Z6743,Z1824,Z1824⟩,⟨(R u127 Z2866 127),Z7278,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4416 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5471,Z1023,Z1023⟩,⟨(R Z2078 u100 100),Z6890,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3378,Z7591,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z304 7),Z4715,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1347,(R Z5675 u100 100),Z1347,Z1347⟩,⟨Z2402,Z7044,Z2402,Z2402⟩,Z3596⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5198 u86 86) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1703 65),Z5818,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z7170 u111 111),Z2660,Z2660⟩,Z3787⟩,⟨⟨(R u12 Z776 12),(R (R Z5352 u90 90) u100 100),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1895,Z6762,Z1895,Z1895⟩,⟨(R u57 Z2946 57),Z7314,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4520,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5496 u120 120),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6907,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3447,Z7661,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,(R (R Z5699 u100 100) u120 120),Z1387,Z1387⟩,⟨(R u57 Z2515 57),Z7063,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩,⟨⟨(R u12 Z549 12),(R (R Z5233 u86 86) u93 93),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1744,(R Z5847 u120 120),Z1744,Z1744⟩,⟨Z2683,(R Z7197 u80 80),Z2683,Z2683⟩,Z3833⟩,⟨⟨Z864,(R Z5375 u90 90),Z864,Z864⟩,⟨Z1937,(R (R Z6790 u80 80) u111 111),Z1937,Z1937⟩,⟨(R u57 Z3034 57),Z7364,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4594,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5540 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),(R Z6939 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3501,Z7742,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4977 u78 78) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,(R Z5747 u120 120),Z1464,Z1464⟩,⟨(R (R Z2585 u54 54) u58 58),Z7084,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3691⟩,⟨⟨Z623,(R Z5279 u86 86),Z623,Z623⟩,⟨Z1773,Z6720,Z1773,Z1773⟩,⟨Z2761,Z7246,Z2761,Z2761⟩,Z3875⟩,⟨⟨Z943,(R Z5398 u90 90),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z6826 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3107 108),(R (R Z7450 u80 80) u111 111),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4376 u93 93) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1011 84),(R Z5449 u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2042,Z6869,Z2042,Z2042⟩,⟨Z3328,Z7523,Z3328,Z3328⟩⟩,⟨⟨Z261,Z4667,Z261,Z261⟩,⟨(R u57 Z1248 57),(R (R Z5660 u100 100) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z6999,Z2308,Z2308⟩,⟨Z3569,(R Z7834 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z430 65),(R Z5034 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5790,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2644,Z7143,Z2644,Z2644⟩,Z3753⟩,⟨⟨(R u7 Z720 7),(R Z5321 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z6749 u80 80),Z1831,Z1831⟩,⟨Z2884,Z7285,Z2884,Z2884⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4477 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z5478 u120 120),Z1032,Z1032⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,⟨Z3385,Z7596,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z314 7),(R Z4724 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1364,(R Z5681 u100 100),Z1364,Z1364⟩,⟨(R Z2425 u63 63),Z7048,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3610⟩,⟨⟨(R u12 Z499 12),(R (R Z5206 u86 86) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1718,(R Z5825 u120 120),Z1718,Z1718⟩,⟨Z2664,Z7178,Z2664,Z2664⟩,Z3801⟩,⟨⟨(R u1 Z817 1),(R (R Z5357 u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,Z6772,Z1903,Z1903⟩,⟨(R u121 Z2956 121),Z7326,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4556,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5503 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,Z6915,Z2136,Z2136⟩,⟨Z3455,Z7676,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4946 u78 78) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R (R Z5705 u100 100) u120 120),Z1391,Z1391⟩,⟨(R u121 Z2541 121),(R Z7069 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5255 u86 86) u100 100) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1757,Z5855,Z1757,Z1757⟩,⟨(R u84 Z2701 84),Z7204,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3840⟩,⟨⟨(R Z885 u20 20),(R Z5380 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6796,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z7386,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨Z141,Z4603,Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z5552 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2217 108),Z6953,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3517,Z7748,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4994 u78 78) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5762,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2602,Z7097,Z2602,Z2602⟩,Z3708⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5287 u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1790,Z6731,Z1790,Z1790⟩,⟨(R (R Z2769 u118 118) u125 125),Z7252,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨Z958,(R (R Z5405 u90 90) u120 120),Z958,Z958⟩,⟨(R u7 Z1993 7),Z6840,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7468 u80 80),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4388 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1015 84),Z5458,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2050,Z6876,Z2050,Z2050⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩,⟨⟨Z269,(R Z4683 u120 120),Z269,Z269⟩,⟨Z1302,(R Z5665 u100 100),Z1302,Z1302⟩,⟨(R (R Z2318 u46 46) u61 61),Z7025,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R u12 Z452 12),(R (R Z5044 u78 78) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u1 Z1672 1),Z5800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z7153,Z2649,Z2649⟩,Z3763⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1842 u44 44),Z6753,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u64 Z2895 64),(R Z7296 u80 80),(R u64 Z2895 64),(R u64 Z2895 64)⟩,(R (R Z4111 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4486 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R Z5485 u120 120),Z1047,Z1047⟩,⟨(R u57 Z2097 57),Z6899,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3425,Z7633,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4927 u78 78) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R Z5687 u100 100),Z1372,Z1372⟩,⟨(R u64 Z2462 64),Z7054,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3633⟩,⟨⟨Z535,(R Z5215 u86 86),Z535,Z535⟩,⟨Z1726,Z5833,Z1726,Z1726⟩,⟨Z2668,(R Z7188 u80 80),Z2668,Z2668⟩,Z3809⟩,⟨⟨(R u65 Z843 65),(R Z5363 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,(R Z6779 u80 80),Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z7334,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4244 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4571,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5522 u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6922,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3470,Z7691,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z335 7),(R Z4956 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1397 12),Z5723,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u121 Z2551 121),(R Z7073 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3666⟩,⟨⟨(R (R u12 Z569 12) u44 44),(R (R Z5265 u86 86) u120 120),(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨(R Z1761 u100 100),Z5864,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2735,Z7220,Z2735,Z2735⟩,Z3859⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5387 u90 90) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1963,Z6811,Z1963,Z1963⟩,⟨(R u121 Z3058 121),(R Z7418 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4301 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4628,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1174 71),(R Z5566 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2235,Z6965,Z2235,Z2235⟩,⟨Z3524,Z7754,Z3524,Z3524⟩⟩,⟨⟨Z387,(R (R (R Z4999 u78 78) u100 100) u120 120),Z387,Z387⟩,⟨(R (R Z1578 u32 32) u63 63),Z5768,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7108,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3715⟩,⟨⟨Z657,(R Z5293 u86 86),Z657,Z657⟩,⟨(R Z1813 u100 100),Z6735,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2832,(R Z7262 u111 111),Z2832,Z2832⟩,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨(R u84 Z999 84),(R (R Z5412 u90 90) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),(R Z6845 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7476 u80 80) u111 111),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4358 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),(R Z5425 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2022 71),Z6858,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z7495,Z3318,Z3318⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u32 32),(R Z5575 u93 93),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 Z2280 108),Z6986,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3547,Z7776,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z415 65),(R Z5015 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5777,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2629,Z7130,Z2629,Z2629⟩,Z3722⟩,⟨⟨Z705,(R Z5305 u86 86),Z705,Z705⟩,⟨Z1819,Z6740,Z1819,Z1819⟩,⟨(R u127 Z2862 127),Z7272,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4411 u93 93) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1020 84),Z5467,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2058,Z6887,Z2058,Z2058⟩,⟨Z3372,Z7588,Z3372,Z3372⟩⟩,⟨⟨(R Z296 u86 86),Z4703,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5670 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7041,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3593⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5052 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),Z5812,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7161,Z2657,Z2657⟩,Z3782⟩,⟨⟨(R u12 Z769 12),(R (R Z5335 u90 90) u93 93),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1879,Z6758,Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R Z7302 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4506 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5492,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),Z6904,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3437,Z7646,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4934 u78 78) u86 86) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z5693 u100 100),Z1384,Z1384⟩,⟨Z2507,Z7059,Z2507,Z2507⟩,Z3645⟩,⟨⟨Z545,(R (R (R Z5223 u86 86) u93 93) u100 100),Z545,Z545⟩,⟨Z1735,Z5841,Z1735,Z1735⟩,⟨Z2677,(R Z7194 u80 80),Z2677,Z2677⟩,Z3825⟩,⟨⟨(R u65 Z853 65),(R Z5371 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z6786 u80 80),Z1925,Z1925⟩,⟨(R u57 Z3022 57),Z7356,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4584,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z6934 u80 80),Z2189,Z2189⟩,⟨Z3491,Z7721,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z340 7),(R Z4964 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1429 84),Z5736,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2576,(R (R Z7079 u80 80) u111 111),Z2576,Z2576⟩,Z3677⟩,⟨⟨Z609,(R Z5275 u86 86),Z609,Z609⟩,⟨Z1768,(R Z6716 u80 80),Z1768,Z1768⟩,⟨(R Z2745 u61 61),Z7232,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3864⟩,⟨⟨(R Z940 u20 20),(R (R Z5394 u90 90) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6818,Z1977,Z1977⟩,⟨(R u64 Z3089 64),(R Z7446 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4363,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1008 84),(R Z5444 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2036,(R Z6866 u111 111),Z2036,Z2036⟩,⟨Z3325,Z7512,Z3325,Z3325⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4655,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R (R Z5584 u93 93) u120 120),Z1235,Z1235⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6994,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3564,Z7786,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z424 65),(R Z5027 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5784,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2637,Z7138,Z2637,Z2637⟩,Z3739⟩,⟨⟨(R u7 Z714 7),(R Z5317 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,(R Z6745 u111 111),Z1825,Z1825⟩,⟨(R u127 Z2868 127),(R Z7280 u111 111),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4473 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,Z5473,Z1024,Z1024⟩,⟨(R (R Z2079 u100 100) u120 120),Z6891,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3380,Z7592,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z305 7),Z4716,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1349,(R Z5676 u100 100),Z1349,Z1349⟩,⟨Z2406,Z7045,Z2406,Z2406⟩,Z3606⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z5201 u86 86) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5820 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R Z7173 u80 80),Z2661,Z2661⟩,Z3789⟩,⟨⟨(R Z782 u32 32),(R (R Z5353 u90 90) u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1897,(R Z6764 u80 80),Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z7318,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4218 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5497,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6909,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3451,Z7667,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4942 u78 78) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R Z5700 u100 100),Z1388,Z1388⟩,⟨(R u57 Z2518 57),(R Z7065 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3652⟩,⟨⟨(R u12 Z551 12),(R (R Z5248 u86 86) u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1746,Z5848,Z1746,Z1746⟩,⟨(R Z2689 u20 20),(R (R Z7199 u80 80) u111 111),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3835⟩,⟨⟨Z871,(R Z5376 u90 90),Z871,Z871⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6791 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7377,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5543 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),(R Z6940 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3503,Z7743,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4991 u78 78) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5748,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7089,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3692⟩,⟨⟨Z625,(R (R Z5282 u86 86) u120 120),Z625,Z625⟩,⟨Z1776,Z6721,Z1776,Z1776⟩,⟨Z2764,Z7249,Z2764,Z2764⟩,Z3881⟩,⟨⟨(R u84 Z947 84),(R Z5399 u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),Z6829,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3117 108),(R Z7451 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4383 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1012 84),(R (R Z5451 u100 100) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2044,(R Z6871 u111 111),Z2044,Z2044⟩,⟨Z3335,Z7524,Z3335,Z3335⟩⟩,⟨⟨Z264,Z4668,Z264,Z264⟩,⟨(R u121 Z1276 121),(R Z5661 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z7003,Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u65 Z431 65),(R Z5036 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R Z5793 u120 120),Z1659,Z1659⟩,⟨Z2645,Z7145,Z2645,Z2645⟩,Z3754⟩,⟨⟨(R u7 Z722 7),(R Z5322 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,Z6750,Z1834,Z1834⟩,⟨Z2885,(R Z7293 u80 80),Z2885,Z2885⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4478 u100 100),Z35,Z35⟩,⟨Z1038,Z5479,Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,Z7599,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1365,(R Z5682 u100 100),Z1365,Z1365⟩,⟨(R Z2426 u63 63),(R Z7050 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3611⟩,⟨⟨(R u12 Z500 12),(R (R Z5210 u86 86) u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1720,Z5826,Z1720,Z1720⟩,⟨Z2665,Z7181,Z2665,Z2665⟩,Z3803⟩,⟨⟨(R u1 Z823 1),(R (R Z5358 u90 90) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,Z6773,Z1905,Z1905⟩,⟨(R u121 Z2957 121),(R Z7329 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4560,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5504,Z1129,Z1129⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6917 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3456,Z7677,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4947 u78 78) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z5714 u120 120),Z1392,Z1392⟩,⟨(R u121 Z2542 121),(R Z7070 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩,⟨⟨(R u12 Z558 12),(R (R Z5256 u86 86) u100 100),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1758,(R Z5857 u120 120),Z1758,Z1758⟩,⟨(R u84 Z2707 84),Z7209,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3841⟩,⟨⟨(R Z887 u20 20),(R Z5382 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1951,Z6800,Z1951,Z1951⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7405 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4610 u120 120),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u71 Z1169 71),(R (R Z5556 u93 93) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2219 108),Z6957,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3519,Z7749,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4995 u78 78) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z5763,Z1553,Z1553⟩,⟨(R (R Z2607 u118 118) u122 122),Z7101,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3710⟩,⟨⟨(R Z651 u93 93),(R (R Z5289 u86 86) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1791,Z6732,Z1791,Z1791⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7254 u111 111),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4059 u78 78) u90 90)⟩,⟨⟨Z969,(R Z5406 u90 90),Z969,Z969⟩,⟨(R u7 Z1995 7),Z6841,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7469 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,Z4335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4391 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1016 84),Z5460,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2052,Z6883,Z2052,Z2052⟩,⟨Z3352,Z7568,Z3352,Z3352⟩⟩,⟨⟨Z270,Z4687,Z270,Z270⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5666 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7037,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3578⟩,⟨⟨(R u12 Z453 12),(R Z5045 u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1689 65),(R Z5804 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z7155 u111 111),Z2651,Z2651⟩,Z3775⟩,⟨⟨(R u71 Z745 71),(R (R Z5330 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1843 u44 44),Z6754,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u64 Z2896 64),(R Z7297 u80 80),(R u64 Z2896 64),(R u64 Z2896 64)⟩,(R (R Z4112 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4490 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,Z5486,Z1049,Z1049⟩,⟨(R u57 Z2099 57),Z6900,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3427,Z7637,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4928 u78 78) u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z5688 u100 100),Z1373,Z1373⟩,⟨Z2463,Z7055,Z2463,Z2463⟩,Z3635⟩,⟨⟨(R Z540 u76 76),(R Z5216 u86 86),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1729,(R Z5835 u120 120),Z1729,Z1729⟩,⟨Z2669,(R Z7189 u80 80),Z2669,Z2669⟩,Z3818⟩,⟨⟨(R u65 Z845 65),(R Z5364 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,(R Z6780 u80 80),Z1920,Z1920⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7337,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4246 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z5523 u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2164 108),Z6923,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3471,Z7692,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z336 7),(R Z4959 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1398,(R Z5729 u120 120),Z1398,Z1398⟩,⟨Z2556,(R Z7074 u80 80),Z2556,Z2556⟩,Z3670⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R Z5266 u86 86),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨(R Z1762 u100 100),(R Z5866 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7221,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3860⟩,⟨⟨Z917,(R Z5388 u90 90),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z6812,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z3059 121),(R Z7428 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4303 u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4631,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1175 71),(R Z5567 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2241 u111 111),Z6972,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3531,(R Z7756 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5000 u78 78) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1579 u63 63),Z5769,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,Z3716⟩,⟨⟨Z663,(R (R Z5295 u86 86) u120 120),Z663,Z663⟩,⟨(R Z1814 u100 100),Z6736,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2838,Z7265,Z2838,Z2838⟩,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u84 Z1000 84),(R Z5413 u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2010 71),Z6846,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7477 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28083 ok28083)
