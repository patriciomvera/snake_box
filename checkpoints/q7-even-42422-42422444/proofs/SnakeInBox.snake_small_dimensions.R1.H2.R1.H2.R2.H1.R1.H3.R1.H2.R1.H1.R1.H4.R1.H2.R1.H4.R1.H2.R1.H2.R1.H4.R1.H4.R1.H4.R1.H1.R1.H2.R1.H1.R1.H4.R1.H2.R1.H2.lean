import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s40222 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 6641602578033813061672) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 125356540198966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266394310) (lf 8781442893991406600212) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 113261375897744) (lf 8412417942723020161048) (lf 113261375897744) (lf 113261375897744)) (node (lf 26941055082509) (lf 128654135607336) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440332) (lf 1053968763756265544) (lf 14027440332) (lf 14027440332)) (node (lf 974947) (lf 7969786166841337839658) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 7896161310237346398232) (lf 1677910037) (lf 1677910037)) (node (lf 4094074901) (lf 8634058105779951190060) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882121) (lf 14362083414) (lf 66526426882121) (lf 66526426882121)) (lf 3195157)) (node (node (lf 2214846491) (lf 98966515908636) (lf 2214846491) (lf 2214846491)) (node (lf 4228309039) (lf 8412697181293080428596) (lf 4228309039) (lf 4228309039)) (node (lf 122609909481630) (lf 7969786148149640167432) (lf 122609909481630) (lf 122609909481630)) (lf 3162439))) (node (node (node (lf 1613989) (lf 3441021) (lf 1613989) (lf 1613989)) (node (lf 2751782921) (lf 8043591156435308150824) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 112162668904506) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 7969786155846221561878) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879456905) (lf 6641602569237720039448) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 8486484170782192386124) (lf 46734814781461) (lf 46734814781461)) (node (lf 958549) (lf 8560289146082511536176) (lf 958549) (lf 958549))) (node (node (lf 88520954929301) (lf 119856968712216) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 6863008549512073887796) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311374647448) (lf 8634103167064992415834) (lf 119311374647448) (lf 119311374647448)) (lf 3211553)) (node (node (lf 14966579355) (lf 102265050841116) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 12080578612) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 8781623031379431981064) (lf 15504023779) (lf 15504023779)) (lf 3260753))) (node (node (node (lf 106507) (lf 774704900767711243) (lf 106507) (lf 106507)) (node (lf 97318121824393) (lf 963862685005971496) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968211596) (lf 1026932871938015304) (lf 114362968211596) (lf 114362968211596)) (node (lf 13355938164705535475786) (lf 7969876233336327274528) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10182836931263069331474) (lf 7896017195049270280216) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12819226795) (lf 918828887084433452) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1053954471044661324) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147497) (lf 8191327254005001420868) (lf 8121147497) (lf 8121147497))) (node (node (lf 85231410240267290920763402) (lf 756690504137375772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623145) (lf 8486340042399976734772) (lf 8120623145) (lf 8120623145)) (node (lf 120410684874907) (lf 128658162139236) (lf 120410684874907) (lf 120410684874907)) (lf 3244331)) (node (node (lf 10805813401) (lf 8633995046589074866204) (lf 10805813401) (lf 10805813401)) (node (lf 56630687899719) (lf 100063611781174) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 8191020978444014092300) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755))) (node (node (node (lf 918828892453732493) (lf 14630469639) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884532267569981440010) (lf 8412670153098246389800) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1053959967663112264) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 8191327236412815376420) (lf 7315693613) (lf 7315693613))) (node (node (lf 84022336846697872777953286) (lf 837753101628162072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 7896161321232462676012) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 116556286394452) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 8560289163674697580624) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 774704904257503260) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911211163) (lf 112162266251316) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 5903633718300100444168) (lf 53332690034775) (lf 53332690034775)) (lf 3522869)) (node (node (lf 125905692598437) (lf 8486484144393913319452) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 8043744286519220420662) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798918) (lf 8560226075896518934540) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 126455515512999) (lf 7895981175048344272936) (lf 126455515512999) (lf 126455515512999)) (node (lf 58829979639883) (lf 1053942376416755766) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 7674755343157132083220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473613) (lf 6346436649659320827928) (lf 3288473613) (lf 3288473613)) (node (lf 90673421184014633310388236) (lf 810742495758942252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027423888) (lf 128650914381896) (lf 14027423888) (lf 14027423888)) (node (lf 811059) (lf 8781695107665167712298) (lf 811059) (lf 811059))) (node (node (lf 1677910025) (lf 8634031073187070640152) (lf 1677910025) (lf 1677910025)) (node (lf 99517816152213) (lf 1035922479141093420) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 1026938370838528086) (lf 66526963769429) (lf 66526963769429)) (lf 3277079)) (node (node (lf 2080595991) (lf 7527091322972686172188) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 1026919677798645812) (lf 12819325103) (lf 12819325103)) (node (lf 53332555735073) (lf 7674728314962298044424) (lf 53332555735073) (lf 53332555735073)) (lf 3293511))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 810740299956912168) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 954865383637680186) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608659625) (lf 7674737329858134196246) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14027202705) (lf 7527046284777389129752) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 1026932871938179148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 7969930293024530235454) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 10201333784) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322647) (lf 7896026217641687826484) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1035947769116541018) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 8191210140627843104918) (lf 963856087936204828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 837769592691966006) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 1155085) (lf 11543085063) (lf 1155085) (lf 1155085)) (node (lf 128104984289445) (lf 1053934678895558696) (lf 128104984289445) (lf 128104984289445)) (node (lf 6376005711) (lf 112158239719496) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962027) (lf 8560262115688654241824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 94564443029548) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 8412679184486756958292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958573) (lf 8560226107782356140102) (lf 958573) (lf 958573))) (node (node (lf 120407194837147) (lf 756690505747988508) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120606745) (lf 918833285130944564) (lf 8120606745) (lf 8120606745)) (node (lf 120410617757850) (lf 15436021862) (lf 120410617757850) (lf 120410617757850)) (lf 3522861)) (node (node (lf 2617548835) (lf 8043735265026314502172) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 8412634131997808754742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127558718603460) (lf 7969687071156861091852) (lf 127558718603460) (lf 127558718603460)) (lf 3318163))) (node (node (node (lf 385035) (lf 15301640199) (lf 385035) (lf 385035)) (node (lf 129205167055019) (lf 963862685677174824) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 1026940568519524424) (lf 16040714439) (lf 16040714439)) (node (lf 7449960527) (lf 8781695104366632828964) (lf 7449960527) (lf 7449960527))) (node (node (lf 84023517546408279781031942) (lf 981868287690866712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 8634031084182186917932) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 126458065109076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 8781695132953935151192) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280084) (lf 774704905868115996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104466155389082) (lf 954862083492184116) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690001951) (lf 8559982879317617229832) (lf 53332690001951) (lf 53332690001951)) (lf 3277113)) (node (node (lf 12148121765) (lf 1026906483659112476) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 117659958689846) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777095) (lf 8560289126291302236172) (lf 131407277777095) (lf 131407277777095)) (lf 3309929)))) (node (node (node (node (lf 1220745) (lf 3449251) (lf 1220745) (lf 1220745)) (node (lf 1384489) (lf 8633850937998068514856) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 963872580610621498) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273498697) (lf 8191327227616722354196) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 7822176175558769311768) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8043591158634331406380) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 8412670172889455689804) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 7969885249331675054128) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 963853889584152600) (lf 2214797333) (lf 2214797333)) (node (lf 12148048020) (lf 8634103141776224976940) (lf 12148048020) (lf 12148048020)) (node (lf 66526426865689) (lf 128657222615126) (lf 66526426865689) (lf 66526426865689)) (lf 3162395)) (node (node (lf 6375596055) (lf 8633895967397272535068) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 8486529193584326639668) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600452128) (lf 7969885227341442498568) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195211))) (node (node (node (lf 9740061028098951421958) (lf 3473791) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57727112224777) (lf 819747497601056808) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 12483035194) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542568) (lf 8560262110191096102934) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1812127763) (lf 8412490000317058220056) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 837764093523214380) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 112158239883340) (lf 118761551708356) (lf 118761551708356)) (node (lf 974935) (lf 8781623061066245931070) (lf 974935) (lf 974935))) (node (node (lf 720660063086346376) (lf 1026904285978066968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 100067638165556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 15301640288) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 10625473221738958618640) (lf 1035913683047874588) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11953940561512800755778) (lf 954863182198407222) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 59930162520133) (lf 6272559594774731063308) (lf 59930162520133) (lf 59930162520133)) (lf 3539285))) (node (node (node (lf 9887797121270329483274) (lf 100060390408203) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1044931881915957412) (lf 918826689403387944) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449731147) (lf 1026937269984591944) (lf 7449731147) (lf 7449731147)) (node (lf 130857656139946) (lf 7969759141945038684196) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12147990677) (lf 7527091320773662916632) (lf 12147990677) (lf 12147990677)) (node (lf 11215841098488869093392) (lf 94566053642284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 981901273442500692) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711431637323710524) (lf 8781623065464292442182) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 119857371906203) (lf 756690507358601244) (lf 119857371906203) (lf 119857371906203)) (node (lf 1405189057927249944) (lf 98962489540660) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 6241869853) (lf 1071971068376105040) (lf 6241869853) (lf 6241869853)) (lf 3260721)) (node (node (lf 29140078370853) (lf 8634031075386093895708) (lf 29140078370853) (lf 29140078370853)) (node (lf 15436726471) (lf 918834387595395126) (lf 15436726471) (lf 15436726471)) (node (lf 127558718357668) (lf 7969759128750899150860) (lf 127558718357668) (lf 127558718357668)) (lf 3490145))) (node (node (node (lf 647215) (lf 983051) (lf 647215) (lf 647215)) (node (lf 128655344107691) (lf 119858042454056) (lf 128655344107691) (lf 128655344107691)) (node (lf 53331750412361) (lf 126450683084872) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411994831) (lf 7674728331454972461094) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118209782210711) (lf 1053925882802536472) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 963864884700430380) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 14228062292) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 88521223397517) (lf 7527082315773431414812) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124061) (lf 954862085102796852) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 7969732104954111623176) (lf 6376087631) (lf 6376087631)) (lf 3522875)) (node (node (lf 1026919682631073957) (lf 85769960816668) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120437257) (lf 8634058111277509328950) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 8781325800401094754324) (lf 128108608413863) (lf 128108608413863)) (lf 3441003)))) (node (node (node (node (lf 1351821) (lf 3219847) (lf 1351821) (lf 1351821)) (node (lf 57727112241189) (lf 6862999535715749363752) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 12482838586) (lf 119860593524939) (lf 119860593524939)) (node (lf 66527500738633) (lf 7969714098252183502870) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 8412471985918548705304) (lf 10805715085) (lf 10805715085)) (node (lf 96768634470564) (lf 98967589650476) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698586323) (lf 8043744298613848326220) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8560226095687728234544) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 963853891194765336) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309015) (lf 1035922480349102124) (lf 4228309015) (lf 4228309015)) (node (lf 66526426767385) (lf 1053962166686449754) (lf 66526426767385) (lf 66526426767385)) (lf 3391773)) (node (node (lf 12819112095) (lf 8043618171436002656284) (lf 12819112095) (lf 12819112095)) (node (lf 1564833) (lf 126455917625396) (lf 1564833) (lf 1564833)) (node (lf 7181475939) (lf 8191291192222633558024) (lf 7181475939) (lf 7181475939)) (lf 3490125))) (node (node (node (lf 79791760605869320014209030) (lf 83569326358535) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7046766601) (lf 102265856147496) (lf 7046766601) (lf 7046766601)) (node (lf 114362968260804) (lf 12483231802) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030211084331) (lf 8560262112390119358490) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 29139004497941) (lf 6715425574329711493144) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 118761551593620) (lf 8634112166567665778764) (lf 118761551593620) (lf 118761551593620)) (node (lf 7986667575) (lf 7674755369545411149892) (lf 7986667575) (lf 7986667575))) (node (node (lf 972865490711117960) (lf 10201530392) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691421737) (lf 7822257255745224917044) (lf 3691421737) (lf 3691421737)) (node (lf 12765561280206010400794) (lf 15704342624) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3309863)) (node (node (lf 88521357631641) (lf 7822338307344378200092) (lf 88521357631641) (lf 88521357631641)) (node (lf 15369609413) (lf 1026920777310076982) (lf 15369609413) (lf 15369609413)) (node (lf 59930162274341) (lf 7305577262904345001996) (lf 59930162274341) (lf 59930162274341)) (lf 3490135))) (node (node (node (lf 11611119757) (lf 6443040779) (lf 11611119757) (lf 11611119757)) (node (lf 1400875) (lf 918826691014000680) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 981902372551442504) (lf 14027448523) (lf 14027448523)) (node (lf 7315742821) (lf 7969903257133114802212) (lf 7315742821) (lf 7315742821))) (node (node (lf 954862087519273109) (lf 8633895965198249279512) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702701) (lf 8412634126500250615852) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 1026937269984690260) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640521278) (lf 8191291228506517274698) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143888236565) (lf 774704902646890524) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834534455804051482) (lf 7822338320538517733428) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241820749) (lf 5534689829625983565832) (lf 6241820749) (lf 6241820749)) (lf 3391797)) (node (node (lf 10773348923201055662114) (lf 963856088607408156) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535120453701) (lf 8486457137089800208438) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 7674737324360576057356) (lf 61029942616103) (lf 61029942616103)) (lf 3424613))) (node (node (node (lf 1695889) (lf 702645109585575960) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 125355600674856) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553310987325458780586000) (lf 1035953265466703944) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1076488969238724782) (lf 8191291208715307974694) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963870386419859607) (lf 8043699234030272217112) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094074931) (lf 963864886311043116) (lf 4094074931) (lf 4094074931)) (node (lf 48934106603545) (lf 981902374564741206) (lf 48934106603545) (lf 48934106603545)) (lf 3244303)) (node (node (lf 87971467575436) (lf 810733701276532764) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 8486466143189543338036) (lf 1564735) (lf 1564735)) (node (lf 122610177982670) (lf 7231871349203642138632) (lf 122610177982670) (lf 122610177982670)) (lf 3309887)) (node (node (lf 88859811120682653817520134) (lf 126454307012636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 12214599734) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941383) (lf 7969741118750436147220) (lf 135805726941383) (lf 135805726941383)) (lf 3285391))))) (node (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 127005875314855) (lf 6862963506918730334248) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 126456051843126) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7969849205141493235732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 8633778871607937433624) (lf 1187857) (lf 1187857)) (node (lf 59926672416805) (lf 11275272232) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912791199888) (lf 15435874376) (lf 114912791199888) (lf 114912791199888)) (node (lf 974931) (lf 7969930282029413957674) (lf 974931) (lf 974931))) (node (node (lf 18143619768329) (lf 8043735262827291246616) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557072917) (lf 119858310889516) (lf 3557072917) (lf 3557072917)) (node (lf 48934106505241) (lf 117655798022230) (lf 48934106505241) (lf 48934106505241)) (lf 3162391)) (node (node (lf 2214846487) (lf 810733702887145500) (lf 2214846487) (lf 2214846487)) (node (lf 4228309023) (lf 8634058110177997701172) (lf 4228309023) (lf 4228309023)) (node (lf 53332690018385) (lf 8560081958509419560968) (lf 53332690018385) (lf 53332690018385)) (lf 3211591))) (node (node (node (lf 882795696851353736) (lf 3473789) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 7046766631) (lf 810740298346299432) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 918836586618650682) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751456828358694338600) (lf 7969849206241004863510) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940553) (lf 6715389545532692463640) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 8634058123372137234508) (lf 48933972254741) (lf 48933972254741)) (node (lf 958517) (lf 7674737351848366751806) (lf 958517) (lf 958517))) (node (node (lf 119307280507029) (lf 981868289704280088) (lf 119307280507029) (lf 119307280507029)) (node (lf 100617327796375) (lf 819754093060210740) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647448) (lf 125358956118106) (lf 119311374647448) (lf 119311374647448)) (lf 3244321)) (node (node (lf 12819095703) (lf 837755300651417628) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 837769591081353270) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 8560289124092278980616) (lf 15772459235) (lf 15772459235)) (lf 3293521))) (node (node (node (lf 221195) (lf 92363808899083) (lf 221195) (lf 221195)) (node (lf 128104984289447) (lf 92365419773992) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 1035940071326974024) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535475754) (lf 7969930276531855818784) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10182981059645553180693) (lf 8043591147639215128600) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 16040452267) (lf 954857684640268332) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 13691191372) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147481) (lf 8560262135479863541828) (lf 8121147481) (lf 8121147481))) (node (node (lf 85232590831888008332066826) (lf 7527028272577902870556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623129) (lf 8633913994989921583156) (lf 8120623129) (lf 8120623129)) (node (lf 122060489244874) (lf 1053967665184194660) (lf 122060489244874) (lf 122060489244874)) (lf 3309867)) (node (node (lf 10805813393) (lf 112160655638556) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 7822338321638029361206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304034852) (lf 8559955859918876213260) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490139))) (node (node (node (lf 253969) (lf 14630469643) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 8634031081983163662376) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 14362001480) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 8560262117887677497380) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517438318590189256710) (lf 918817891968155672) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879653521) (lf 8043735273822407524396) (lf 11879653521) (lf 11879653521)) (node (lf 135804116066455) (lf 8634103163766457532500) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 8781695128555888640080) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 8412490002516081475612) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 918833288083767348) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338139) (lf 7969669054559328321544) (lf 6510338139) (lf 6510338139)) (lf 3178809)) (node (node (lf 12148088997) (lf 8634058096983858167836) (lf 12148088997) (lf 12148088997)) (node (lf 57729796874311) (lf 963870382258569270) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 8191327223218675843084) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 126456052383911) (lf 8043555127638289121320) (lf 126456052383911) (lf 126456052383911)) (node (lf 99739700883462732043010058) (lf 12214796342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 7969930269934786052116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 6641584554839210524696) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238059478307651596) (lf 7527082324569524437036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 983112) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7969849220534656024624) (lf 679987) (lf 679987))) (node (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148162724) (lf 1053936877919010860) (lf 12148162724) (lf 12148162724)) (node (lf 53332287332377) (lf 8634112172065223917654) (lf 53332287332377) (lf 53332287332377)) (lf 3293463)) (node (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 1035926877187604532) (lf 12819325087) (lf 12819325087)) (node (lf 53332287299617) (lf 7969876220142187741192) (lf 53332287299617) (lf 53332287299617)) (lf 3342663))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 57727649128485) (lf 819747495990444072) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 963872582892437562) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 7969930271034297679894) (lf 15638249700) (lf 15638249700))) (node (node (lf 7674638256168252833928) (lf 7822194189957278826520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 1035940071327137868) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 8191291221909447508030) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307817394325) (lf 83570937561112) (lf 119307817394325) (lf 119307817394325)) (node (lf 135801968320663) (lf 8043600170231632674868) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 128657491050586) (lf 51133398212635) (lf 51133398212635)) (lf 3195173)) (node (node (lf 1318945) (lf 981870486714122268) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 8412553067204515938358) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430972003) (lf 5903624713299868942348) (lf 59930430972003) (lf 59930430972003)) (lf 3424597))) (node (node (node (lf 42334217805837) (lf 11543085067) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447385737) (lf 11274879016) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 963886874261880904) (lf 7449747535) (lf 7449747535)) (node (lf 131407411765419) (lf 8560289137286418513952) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12147957909) (lf 810731503863889944) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715651750) (lf 1026915279751938092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 8634040113371674230868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 893021) (lf 8781587036667273412678) (lf 893021) (lf 893021))) (node (node (lf 120409073885339) (lf 8412471988117571960860) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120508441) (lf 954862082686779444) (lf 8120508441) (lf 8120508441)) (node (lf 6510321755) (lf 15704457322) (lf 6510321755) (lf 6510321755)) (lf 3178801)) (node (node (lf 2885984291) (lf 954848889352650780) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8486421108292781178934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127558718603428) (lf 7969714092754625363980) (lf 127558718603428) (lf 127558718603428)) (lf 3375457))) (node (node (node (lf 647179) (lf 15301640203) (lf 647179) (lf 647179)) (node (lf 102266259734699) (lf 117659019165736) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040845519) (lf 14630469704) (lf 16040845519) (lf 16040845519)) (node (lf 7449960495) (lf 7969786164642314584102) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985504407) (lf 83569326751768) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 116559775957036) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1035944470581657684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 8781695136252470034526) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663780156267462668) (lf 6715425576528734748700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816283967642) (lf 8412670159695316156468) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338127) (lf 7969714090555602108424) (lf 6510338127) (lf 6510338127)) (lf 3309881)) (node (node (lf 125906229502117) (lf 1035913683048071196) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 963870383869182006) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 5903633724897170210836) (lf 131407277777063) (lf 131407277777063)) (lf 3342697)))) (node (node (node (node (lf 1351817) (lf 3473785) (lf 1351817) (lf 1351817)) (node (lf 26940786663461) (lf 94569274638376) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 981886979388538938) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273498665) (lf 8560262109091584475156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604689) (lf 7895963151853741735960) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 810742497369554988) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 8634031101774372962380) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 7969903263730184568880) (lf 2023603) (lf 2023603))) (node (node (lf 1677893641) (lf 8486466127796380549144) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 125355869110316) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1053959968602800214) (lf 66526963769417) (lf 66526963769417)) (lf 3195163)) (node (node (lf 6375858207) (lf 100066027552796) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 8634103146174271488052) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944727638820388896) (lf 8560181037701221892104) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375437))) (node (node (node (lf 9740205143287027277830) (lf 3506559) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288670217) (lf 8412535045109425029160) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114897932) (lf 102262635233338) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249640) (lf 7969714100451206758426) (lf 15638249640) (lf 15638249640))) (node (node (lf 3422740499) (lf 8633850929201975492632) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 7822257251347178405932) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 8634103159368411021388) (lf 118761551708308) (lf 118761551708308)) (node (lf 974903) (lf 7674737355146901635140) (lf 974903) (lf 974903))) (node (node (lf 972865490711134356) (lf 126454038577176) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 819754096281436212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955625001034) (lf 125352379449440) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211559)) (node (node (lf 10625756950164884652056) (lf 1053928081825792028) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953940565910847266882) (lf 963870381587365942) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 55531981545509) (lf 6493920523659648335884) (lf 55531981545509) (lf 55531981545509)) (lf 3359063))) (node (node (node (lf 95118293082253) (lf 12214255623) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044928033423917192) (lf 8412634124301227360296) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989319) (lf 1053958868151468104) (lf 6375989319) (lf 6375989319)) (node (lf 130857655943338) (lf 7969786163542802956324) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14295474325) (lf 7822239225953552613400) (lf 14295474325) (lf 14295474325)) (node (lf 1369121227842879504) (lf 7822338316140471222316) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110881991) (lf 8634058127770183745620) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449862207) (lf 8560289158177139441734) (lf 7449862207) (lf 7449862207))) (node (node (lf 119859250954395) (lf 6641602571436743295004) (lf 119859250954395) (lf 119859250954395)) (node (lf 1531963) (lf 1026919677798449204) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 5460866824533992112136) (lf 6510321749) (lf 6510321749)) (lf 3309873)) (node (node (lf 55528357437477) (lf 116558702215196) (lf 55528357437477) (lf 55528357437477)) (node (lf 15436792007) (lf 8043735279319965663286) (lf 15436792007) (lf 15436792007)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 81605370723245044590002182) (lf 6346382606463792283672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128655344124075) (lf 1026913080728879144) (lf 128655344124075) (lf 128655344124075)) (node (lf 53331750395977) (lf 128649974775880) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411994799) (lf 7969876236634862157862) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 100066162573463) (lf 10201137176) (lf 100066162573463) (lf 100066162573463)) (node (lf 12550856883) (lf 8412679162496524402732) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 981902372954128470) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)) (node (node (lf 86322065875085) (lf 7822230220953321111580) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 8043744285419708792884) (lf 4094074925) (lf 4094074925)) (node (lf 105784551419033653416149022) (lf 8191093033839028895752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162431)) (node (node (lf 1368103) (lf 8634103132980131954716) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 119858981978166) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526599) (lf 7969687075554907602964) (lf 131407143526599) (lf 131407143526599)) (lf 3457387)))) (node (node (node (node (lf 1613965) (lf 3375485) (lf 1613965) (lf 1613965)) (node (lf 3288670247) (lf 810740296735686696) (lf 3288670247) (lf 3288670247)) (node (lf 128656686547147) (lf 102262635036730) (lf 128656686547147) (lf 128656686547147)) (node (lf 66527500738601) (lf 8191075027137100775446) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 8633832914803465977880) (lf 11879456909) (lf 11879456909)) (node (lf 96768634470540) (lf 810742498980167724) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698602707) (lf 117661435084876) (lf 14698602707) (lf 14698602707)) (node (lf 135255098540210) (lf 8191327243009885143088) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972959257) (lf 981868288093667352) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 128654404042796) (lf 3691307031) (lf 3691307031)) (node (lf 119311441764505) (lf 14630518874) (lf 119311441764505) (lf 119311441764505)) (lf 3440925)) (node (node (lf 14966595743) (lf 837755299040804892) (lf 14966595743) (lf 14966595743)) (node (lf 1450145) (lf 1035926878395613236) (lf 1450145) (lf 1450145)) (node (lf 7181492323) (lf 8560226073697495678984) (lf 7181492323) (lf 7181492323)) (lf 3178833))) (node (node (node (lf 11342651529) (lf 83569326358539) (lf 11342651529) (lf 11342651529)) (node (lf 97318121824421) (lf 837761897721184296) (lf 97318121824421) (lf 97318121824421)) (node (lf 936861435992506508) (lf 963882476215304264) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 59930565173323) (lf 8560289133987883630618) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 46731190542357) (lf 6862999526919656341528) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 8633913990591875072044) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 126457528238156) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7969930296323065118788) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 6346436651858344083484) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 8043618184630142189620) (lf 3691421721) (lf 3691421721)) (node (lf 122610245066955) (lf 128650914381920) (lf 122610245066955) (lf 122610245066955)) (lf 3326247)) (node (node (lf 10805829789) (lf 7896125283639350624284) (lf 10805829789) (lf 10805829789)) (node (lf 15369674949) (lf 1035927976699035702) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304280644) (lf 7453151215494289850380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359067))) (node (node (node (lf 13758603405) (lf 589831) (lf 13758603405) (lf 13758603405)) (node (lf 58827831877675) (lf 7896161319033439420456) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 117654187327560) (lf 14027448519) (lf 14027448519)) (node (lf 7315742797) (lf 7969930278730879074340) (lf 7315742797) (lf 7315742797))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 8633995055385167888428) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 1035944469373648980) (lf 122609976631495) (lf 122609976631495)) (node (lf 210014103650366) (lf 8191327260602071187536) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584825526706189451290) (lf 8043699249423435006004) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241820701) (lf 5903624711100845686792) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 10773348927599102173218) (lf 117658213859356) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 48933166964805) (lf 8634031089679745056822) (lf 48933166964805) (lf 48933166964805)) (node (lf 65427989127239) (lf 7969885229540465754124) (lf 65427989127239) (lf 65427989127239)) (lf 3457381))) (node (node (node (lf 1433759) (lf 7822122132363240767512) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 1026913082071089192) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 1053967664244621384) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407344681134) (lf 8560226090190170095654) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 117659959279767) (lf 918817893310365720) (lf 117659959279767) (lf 117659959279767)) (node (lf 3557187621) (lf 981879283209945132) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348809) (lf 1026938369496318038) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 86321998758028) (lf 8412526031313100505116) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228341815) (lf 117659824472116) (lf 4228341815) (lf 4228341815)) (node (lf 1004422578034032798) (lf 7674593206973476683784) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3350935)) (node (node (lf 88859811120685952419553286) (lf 128653330300956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 100063611977782) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941351) (lf 8781397857995132813332) (lf 135805726941351) (lf 135805726941351)) (lf 3309935))))) (node (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 774711499716657192) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 1035927977907241014) (lf 50033081294923) (lf 50033081294923)) (node (lf 8781695141208057757862) (lf 8781505944386189901844) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140957193) (lf 85772107743256) (lf 1140957193) (lf 1140957193)) (node (lf 59926403915789) (lf 6715425585324827770924) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912791199888) (lf 126451891093576) (lf 114912791199888) (lf 114912791199888)) (node (lf 974899) (lf 8191291210914331230250) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 954846690329395224) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 981879284820557868) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 8634103164865969160278) (lf 66526426882073) (lf 66526426882073)) (lf 3211543)) (node (node (lf 4228128799) (lf 6863008536317934354460) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 119858847760436) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 7969849198544423469064) (lf 53332690018337) (lf 53332690018337)) (lf 3227975))) (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 8412526037910170271784) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 954865382027067450) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196222757367775272) (lf 8560145016600784257046) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11879587985) (lf 6862963498122637312024) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 51132995510293) (lf 119860458373196) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 7969885257028256448574) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 1026904284635856920) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 7527091336166825705524) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564376728) (lf 8634112174264247173210) (lf 14564376728) (lf 14564376728)) (lf 3277089)) (node (node (lf 14966579351) (lf 918820090991411228) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 7527109351664846848054) (lf 6644359235) (lf 6644359235)) (node (lf 15772475619) (lf 8781695088973470040072) (lf 15772475619) (lf 15772475619)) (lf 3342673))) (node (node (node (lf 352267) (lf 11274616839) (lf 352267) (lf 352267)) (node (lf 128104447402121) (lf 1026913080728682536) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465227) (lf 1053954470104891464) (lf 5436465227) (lf 5436465227)) (node (lf 13355929156955920744490) (lf 8560226086891635212320) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10537345173) (lf 810731502253277208) (lf 10537345173) (lf 10537345173)) (node (lf 12819226791) (lf 963864884029227052) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 8043744303011894837332) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121032793) (lf 8560289157077627813956) (lf 8121032793) (lf 8121032793))) (node (node (lf 85232590957989897410068490) (lf 7822176177757792567324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557105689) (lf 102266661453876) (lf 3557105689) (lf 3557105689)) (node (lf 122060489244826) (lf 15301804132) (lf 122060489244826) (lf 122060489244826)) (lf 3391789)) (node (node (lf 10805780625) (lf 918820093944234012) (lf 10805780625) (lf 10805780625)) (node (lf 98531217785703672605851654) (lf 8043699250522946633782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 8781316788803793485836) (lf 128108474425541) (lf 128108474425541)) (lf 3539291))) (node (node (node (lf 385041) (lf 8053850119) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 117655797940296) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 8781623046772594769956) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 954846689523990552) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 797232803100295312) (lf 954857685445673004) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571270) (lf 125358553464916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 8560289168072744091736) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477269) (lf 8633850931400998748188) (lf 33537319477269) (lf 33537319477269)) (node (lf 104466155454634) (lf 7896161325630509187124) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034719) (lf 8191029983444245594120) (lf 53332690034719) (lf 53332690034719)) (lf 3211577)) (node (node (lf 125906229469349) (lf 119857237147676) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 8412679167994082541622) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 8560262104693537964044) (lf 128108608643271) (lf 128108608643271)) (lf 3178857)))) (node (node (node (node (lf 9518817198302440800262) (lf 3408249) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1035927981531660455) (lf 774711501327269928) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99740291233317385855918090) (lf 918836583665827898) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1908841) (lf 8191291198819703324692) (lf 1908841) (lf 1908841))) (node (node (lf 2214731785) (lf 6715371531134182948888) (lf 2214731785) (lf 2214731785)) (node (lf 90673421238057828838834188) (lf 7822230229749414133804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 8043735291414593568844) (lf 5839167571) (lf 5839167571)) (node (lf 13651122103079349665842) (lf 7674728336952530599984) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972893719) (lf 954846691940007960) (lf 5972893719) (lf 5972893719)) (node (lf 12148162708) (lf 11543511084) (lf 12148162708) (lf 12148162708)) (node (lf 66526426865737) (lf 126458199326806) (lf 66526426865737) (lf 66526426865737)) (lf 3326231)) (node (node (lf 6375596059) (lf 8043600157037493141532) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 12080382004) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 8560172030501967134728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457353))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 7527091329569755938856) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947140) (lf 981886979791339578) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542568) (lf 8560226081394077073430) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1543675923) (lf 8043555118842196099096) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 1053954470105055308) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 8191327250706466537534) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 8634103130781108699160) (lf 119307280490633) (lf 119307280490633)) (node (lf 855784546461073558) (lf 819754094670823476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905947) (lf 1053962167626055770) (lf 52232909905947) (lf 52232909905947)) (lf 3227941)) (node (node (lf 53328528777241) (lf 85768350007324) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 102266795671606) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 6051198665889813790732) (lf 57731139264581) (lf 57731139264581)) (lf 3473749))) (node (node (node (lf 9887652997286160605194) (lf 12080021511) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 128104984289417) (lf 92367030386728) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302214727) (lf 981901273039798344) (lf 5302214727) (lf 5302214727)) (node (lf 129207851638955) (lf 7969741127546529169444) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14295441557) (lf 6863008534118911098904) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 1053936877918814252) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 117661971955796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 892989) (lf 8191327255104513048646) (lf 892989) (lf 892989))) (node (node (lf 120409073901723) (lf 8633832917002489233436) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405152774043533336) (lf 963869282075738164) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6241869909) (lf 666609718516678668) (lf 6241869909) (lf 6241869909)) (lf 3211569)) (node (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 8633995060882726027318) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044961022799544484) (lf 7969732107153134878732) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408225))) (node (node (node (lf 385055) (lf 15435874315) (lf 385055) (lf 385055)) (node (lf 128654538801323) (lf 963862687287787560) (lf 128654538801323) (lf 128654538801323)) (node (lf 8781650092566125297862) (lf 119854821228616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 8560081975002093977638) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171548823) (lf 1026904284635660312) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 954857687056285740) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 128657088397396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 85837127663781805736230924) (lf 6862999529118679597084) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 8486457135990288580660) (lf 4094124085) (lf 4094124085)) (node (lf 6510338079) (lf 8191075019440519381000) (lf 6510338079) (lf 6510338079)) (lf 3359035)) (node (node (lf 15369347237) (lf 1053928081825988636) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 981884780768084022) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 7969669061156398088212) (lf 135805324288199) (lf 135805324288199)) (lf 3359083)))) (node (node (node (node (lf 1613961) (lf 3506553) (lf 1613961) (lf 1613961)) (node (lf 2751782949) (lf 774711502937882664) (lf 2751782949) (lf 2751782949)) (node (lf 129207314784459) (lf 102261024423994) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755017) (lf 8781623037976501747732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 8043537104443686584344) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 8412526040109193527340) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 116561923440716) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 7969930285327948841008) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 8634040080386325397528) (lf 5972893717) (lf 5972893717)) (node (lf 3691405335) (lf 1026915281094344748) (lf 3691405335) (lf 3691405335)) (node (lf 53332287234073) (lf 14362280022) (lf 53332287234073) (lf 53332287234073)) (lf 3277083)) (node (node (lf 10805829787) (lf 819740902141902876) (lf 10805829787) (lf 10805829787)) (node (lf 12819243169) (lf 125356405981236) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 8560199052099731406856) (lf 1859683) (lf 1859683)) (lf 3391821))) (node (node (node (lf 9740205152083120300038) (lf 756688302966505483) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7046832169) (lf 100066832859176) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 125356808634426) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638233256) (lf 8191075029336124031002) (lf 15638233256) (lf 15638233256))) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 7896044227642150830124) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 125358016593996) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798679) (lf 7969885260326791331908) (lf 7986798679) (lf 7986798679))) (node (node (lf 972861642219094152) (lf 128653061865496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 837768491569725492) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287955625000986) (lf 15435874400) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227943)) (node (node (lf 10625756950164884619280) (lf 10469572636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 981884780365283382) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930430971973) (lf 7010429357724455305228) (lf 59930430971973) (lf 59930430971973)) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 12214255627) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044931881915957384) (lf 8633995053186144632872) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449731143) (lf 14227767368) (lf 7449731143) (lf 7449731143)) (node (lf 129207784521898) (lf 7969849213937586257956) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117110136348821) (lf 819738701508034584) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369121227842846736) (lf 8043699245025388494892) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881943) (lf 119860995244116) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652382) (lf 8781695123058330501190) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119859250970779) (lf 6715389547731715719196) (lf 119859250970779) (lf 119859250970779)) (node (lf 34638576050203) (lf 12080185396) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 7969624018563054534664) (lf 6510321741) (lf 6510321741)) (lf 3326257)) (node (node (lf 55528894308389) (lf 954848890963263516) (lf 55528894308389) (lf 55528894308389)) (node (lf 126458200178887) (lf 954863183003811894) (lf 126458200178887) (lf 126458200178887)) (node (lf 57731273482311) (lf 7969786150348663422988) (lf 57731273482311) (lf 57731273482311)) (lf 3375461))) (node (node (node (lf 1302673) (lf 6641530511643681980440) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 11275075624) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 786504) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877774) (lf 7674737338654227218470) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117658348617879) (lf 83570937364504) (lf 117658348617879) (lf 117658348617879)) (node (lf 102266796671155) (lf 8634040091381441675308) (lf 102266796671155) (lf 102266796671155)) (node (lf 48934106603593) (lf 8412697199984778100822) (lf 48934106603593) (lf 48934106603593)) (lf 3244301)) (node (node (lf 88521223348365) (lf 7896017197248293535772) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094074909) (lf 963869282746941492) (lf 4094074909) (lf 4094074909)) (node (lf 122610245099727) (lf 8560027915313891016712) (lf 122610245099727) (lf 122610245099727)) (lf 3244351)) (node (node (lf 88858040197222780681601030) (lf 125354795368476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 981884782378696758) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526567) (lf 7969714097152671875092) (lf 131407143526567) (lf 131407143526567)) (lf 3162479)))) (node (node (node (node (lf 1351829) (lf 3391869) (lf 1351829) (lf 1351829)) (node (lf 26940786663433) (lf 7527082322370501181480) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491853515) (lf 8043699252721969889338) (lf 128657491853515) (lf 128657491853515)) (node (lf 57731139051561) (lf 7969732112650693017622) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14026940557) (lf 92369177608216) (lf 14026940557) (lf 14026940557)) (node (lf 95119165653132) (lf 6863008545114027376684) (lf 95119165653132) (lf 95119165653132)) (node (lf 119861130461395) (lf 963882478497087564) (lf 119861130461395) (lf 119861130461395)) (node (lf 991349) (lf 8560262124484747264048) (lf 991349) (lf 991349))) (node (node (lf 5972893705) (lf 8412697165899917639704) (lf 5972893705) (lf 5972893705)) (node (lf 34638307581975) (lf 1053936878858616876) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564376788) (lf 119854821277786) (lf 14564376788) (lf 14564376788)) (lf 3490077)) (node (node (lf 10671579287) (lf 8412553052910864777244) (lf 10671579287) (lf 10671579287)) (node (lf 12752126112) (lf 128654940913716) (lf 12752126112) (lf 12752126112)) (node (lf 7181459523) (lf 8191327221019652587528) (lf 7181459523) (lf 7181459523)) (lf 3211601))) (node (node (node (lf 92919001391241) (lf 1053925882802143239) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 918826688061177896) (lf 92919941079177) (lf 92919941079177)) (node (lf 114362968260748) (lf 981896874993221704) (lf 114362968260748) (lf 114362968260748)) (node (lf 61030076801099) (lf 8781695098869074690074) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46732801155093) (lf 810731500642664472) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 102266124582956) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 1035940072535146572) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 8191291225207982391364) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 6641584557038233780252) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623157) (lf 837768493180338228) (lf 8120623157) (lf 8120623157)) (node (lf 122610245066907) (lf 983136) (lf 122610245066907) (lf 122610245066907)) (lf 3162411)) (node (node (lf 10805829785) (lf 918820092333621276) (lf 10805829785) (lf 10805829785)) (node (lf 125358554316997) (lf 1053942375476953142) (lf 125358554316997) (lf 125358554316997)) (node (lf 107598678076773038304280612) (lf 7674512144379207122956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835))) (node (node (node (lf 13758734477) (lf 589835) (lf 13758734477) (lf 13758734477)) (node (lf 90068884478223274941366282) (lf 8043735271623384268840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1026938369496236104) (lf 14966989007) (lf 14966989007)) (node (lf 7315742765) (lf 8191291207615796346916) (lf 7315742765) (lf 7315742765))) (node (node (lf 47830836387863) (lf 819738703118647320) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686313) (lf 112161729380396) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631447) (lf 1053958868151566420) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 8560262142076933308496) (lf 3187075) (lf 3187075))) (node (node (lf 33537319477275) (lf 7895981168451274506268) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911276715) (lf 918833286473154612) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 7969660047360073564168) (lf 6241755165) (lf 6241755165)) (lf 3473717)) (node (node (lf 99517413531813) (lf 963856090218020892) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 116560447045686) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 7969930265536739541004) (lf 57731273252903) (lf 57731273252903)) (lf 3506533))) (node (node (node (lf 1695903) (lf 8043483061248158040088) (lf 1695903) (lf 1695903)) (node (lf 33538124898341) (lf 126455112319016) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396644407632502292496) (lf 15301640264) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131407076245678) (lf 8781587019075087368230) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 3557187605) (lf 8412697176895033917484) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 1035945568885276758) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 87971467526284) (lf 8486313007608072929308) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228341807) (lf 963869284357554228) (lf 4228341807) (lf 4228341807)) (node (lf 122610177982622) (lf 7969741112153366380552) (lf 122610177982622) (lf 122610177982622)) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 1053928082765594652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 8486529194683838267446) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 7969759133148945661972) (lf 131407143297191) (lf 131407143297191)) (lf 3342703))))) (node (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 100067236446375) (lf 7822194198753371848744) (lf 100067236446375) (lf 100067236446375)) (node (lf 58829979623499) (lf 128655075131446) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 8191246162823429537812) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 702645112806801432) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307651620) (lf 6862999537914772619308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027440272) (lf 15704342600) (lf 14027440272) (lf 14027440272)) (node (lf 811091) (lf 8560262121186212380714) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 8412670144302153367576) (lf 48930482233367) (lf 48930482233367)) (node (lf 93091568025196665124454420) (lf 1026915279752134700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332425) (lf 125358687682646) (lf 53332287332425) (lf 53332287332425)) (lf 3227927)) (node (node (lf 6375612447) (lf 819740898920677404) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 981883682867068980) (lf 12819325111) (lf 12819325111)) (node (lf 53332689952801) (lf 7305793433487435923464) (lf 53332689952801) (lf 53332689952801)) (lf 3260743))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 98967321215016) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 116560715481146) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757233557544) (lf 8560172038198548529174) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14027071633) (lf 774702703623634968) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 819749696624312364) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 981896877006602316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 7969903271426765963326) (lf 991351) (lf 991351))) (node (node (lf 119307817394327) (lf 1035911484024815640) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322663) (lf 7822239241346715402292) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564360344) (lf 126458467762266) (lf 14564360344) (lf 14564360344)) (lf 3293473)) (node (node (lf 14966841503) (lf 954848888547246108) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7822257256844736544822) (lf 1613893) (lf 1613893)) (node (lf 128658297356515) (lf 5534689831825006821388) (lf 128658297356515) (lf 128658297356515)) (lf 3375445))) (node (node (node (lf 614411) (lf 11274616843) (lf 614411) (lf 614411)) (node (lf 97318121808009) (lf 1035920280117641256) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 13690830920) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962059) (lf 8191327234213792120864) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 99516339658901) (lf 8412526029114077249560) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 981879282807144492) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 963886874932985940) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872496543863466164312) (lf 7969930297422576746566) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102815008792731) (lf 8043537106642709839900) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120606761) (lf 837768494790950964) (lf 8120606761) (lf 8120606761)) (node (lf 122060489179290) (lf 128658296356966) (lf 122060489179290) (lf 122060489179290)) (lf 3457325)) (node (node (lf 725166411895472272) (lf 7896161312436369653788) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821732469624815622) (lf 918834385984782390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 7969669056758351577100) (lf 128108474179749) (lf 128108474179749)) (lf 3277151))) (node (node (node (lf 647185) (lf 8053850123) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 954855488033030184) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 119853210615880) (lf 14966972615) (lf 14966972615)) (node (lf 7449960551) (lf 8560289139485441769508) (lf 7449960551) (lf 7449960551))) (node (node (lf 84023517546408279848181766) (lf 963853888912949272) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1026937271326900308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 8781650096957661364312) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 94568469331996) (lf 33537050976269) (lf 33537050976269)) (node (lf 104466155454618) (lf 8043735278220454035508) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338135) (lf 8559964864919107715080) (lf 6510338135) (lf 6510338135)) (lf 3227961)) (node (node (lf 15369314469) (lf 981870488727535644) (lf 15369314469) (lf 15369314469)) (node (lf 57730333745223) (lf 8486466144289054965814) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608643239) (lf 8781623033578455236620) (lf 128108608643239) (lf 128108608643239)) (lf 3228009)))) (node (node (node (node (lf 1155209) (lf 3424633) (lf 1155209) (lf 1155209)) (node (lf 126456052433063) (lf 8412490009113151242280) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385788735498) (lf 954865381221662778) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 8560226080294565445652) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 756688305114120216) (lf 3288473609) (lf 3288473609)) (node (lf 90673421238059478307602444) (lf 7896017206044386557996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 954875277631717452) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 8560172052492199690288) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 8043744270026546003992) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517749035156) (lf 94566053838892) (lf 99517749035156) (lf 99517749035156)) (node (lf 48933972287513) (lf 1035945570093285462) (lf 48933972287513) (lf 48933972287513)) (lf 3490073)) (node (node (lf 4228112407) (lf 819740900531290140) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 98964100350004) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517664) (lf 7674737322161552801800) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046766629) (lf 7822239234749645635624) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 981886981401952314) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542568) (lf 8191327228716233981974) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1812111379) (lf 774702705234247704) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 819749698234925100) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 13690994764) (lf 119311307530437) (lf 119311307530437)) (node (lf 974951) (lf 8560262132181328658494) (lf 974951) (lf 974951))) (node (node (lf 119307817394313) (lf 125354526933016) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220161190) (lf 8412535051706494795828) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 14630715482) (lf 52232909840411) (lf 52232909840411)) (lf 3309861)) (node (node (lf 53328528744465) (lf 1026906483658915868) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042086981) (lf 918834384642572342) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264549) (lf 6124985642184786214924) (lf 57731139264549) (lf 57731139264549)) (lf 3490133))) (node (node (node (lf 9887797112474236461066) (lf 12080021515) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 792726454291169416) (lf 7822338313941447966760) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989323) (lf 116554675683400) (lf 6375989323) (lf 6375989323)) (node (lf 130857656139978) (lf 8560036937906308562980) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117110136316053) (lf 819738699897421848) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 11543314476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 963886876543598676) (lf 119311441748167) (lf 119311441748167)) (node (lf 761917) (lf 8560262136579375169606) (lf 761917) (lf 761917))) (node (node (lf 102265185861787) (lf 92369446043676) (lf 102265185861787) (lf 102265185861787)) (node (lf 1405189058061467672) (lf 981883680853655604) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6241869901) (lf 936825696159399948) (lf 6241869901) (lf 6241869901)) (lf 3244337)) (node (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 14362984647) (lf 112162400469046) (lf 14362984647) (lf 14362984647)) (node (lf 125909249589412) (lf 8560027917512914272268) (lf 125909249589412) (lf 125909249589412)) (lf 3440993))) (node (node (node (lf 647199) (lf 983047) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 981877084186689576) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1712209) (lf 125351037239368) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 8560145025396877279270) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118209782161559) (lf 1035911484024619032) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 8043744281021662281772) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1053958869091172436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 88521223397525) (lf 810733699665920028) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124077) (lf 116560312827956) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 6125057697579801018376) (lf 6376087639) (lf 6376087639)) (lf 3391803)) (node (node (lf 15369412773) (lf 10469769244) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 8412697182392592056374) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288167) (lf 8191029990041315360788) (lf 135805324288167) (lf 135805324288167)) (lf 3391851)))) (node (node (node (node (lf 1220749) (lf 3187075) (lf 1220749) (lf 1220749)) (node (lf 22542605918217) (lf 6715425583125804515368) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 1026922976333332538) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500754985) (lf 8560289130689348747284) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436219409) (lf 756688306724732952) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 8633886968994110799916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 954875279242330188) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8191291214212866113584) (lf 1859763) (lf 1859763))) (node (node (lf 2214797321) (lf 117657945423896) (lf 2214797321) (lf 2214797321)) (node (lf 4228309031) (lf 126455380754476) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 1035947767908532314) (lf 66526963769369) (lf 66526963769369)) (lf 3375389)) (node (node (lf 10805829783) (lf 7822257242551085383708) (lf 10805829783) (lf 10805829783)) (node (lf 1564849) (lf 1026919679140855860) (lf 1564849) (lf 1564849)) (node (lf 6913040483) (lf 7969930263337716285448) (lf 6913040483) (lf 6913040483)) (lf 3457357))) (node (node (node (lf 9740205152083657170950) (lf 83567715745803) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 57727649128457) (lf 819747499211669544) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 1053944575440011322) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 8191327230915257237530) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122323) (lf 774702706844860440) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 837764095133827116) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 1026932873280389196) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986798647) (lf 8560181070686570725444) (lf 7986798647) (lf 7986798647))) (node (node (lf 972865490711134344) (lf 1053925883742339096) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 7527109350565335220276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955624935450) (lf 126451891093600) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260711)) (node (node (lf 10625756950164750401552) (lf 85769960620060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14295867589) (lf 100062001168438) (lf 14295867589) (lf 14295867589)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789)) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 6443040775) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915941000) (lf 112161460944936) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449862223) (lf 116556286296136) (lf 7449862223) (lf 7449862223)) (node (lf 1071985919098699946) (lf 7969885242734605287460) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14295670933) (lf 8412535036313332006936) (lf 14295670933) (lf 14295670933)) (node (lf 1369121227708629008) (lf 918828888426643500) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804250415303) (lf 981901275053113428) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 7969930299621600002122) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051498) (lf 98964100153396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510321693) (lf 8559919828922833928200) (lf 6510321693) (lf 6510321693)) (lf 3375413)) (node (node (lf 55528894341157) (lf 8043744272225569259548) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178887) (lf 8412670160794827784246) (lf 126458200178887) (lf 126458200178887)) (node (lf 61029942616135) (lf 7969849200743446724620) (lf 61029942616135) (lf 61029942616135)) (lf 3391845))) (node (node (node (lf 1433745) (lf 6715317487938654404632) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 92367030583336) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 8053850184) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407344877742) (lf 7969930279830390702118) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117659959230615) (lf 7822338305145354944536) (lf 117659959230615) (lf 117659959230615)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 119861129461846) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 87971467575444) (lf 8043591149838238384156) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094009373) (lf 8412679166894570913844) (lf 4094009373) (lf 4094009373)) (node (lf 122610245099679) (lf 6494001586253917896712) (lf 122610245099679) (lf 122610245099679)) (lf 3277119)) (node (node (lf 88859811084653856798556166) (lf 1026906485001322524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1026920777310273590) (lf 57729259970569) (lf 57729259970569)) (node (lf 127008828350631) (lf 7969732111551181389844) (lf 127008828350631) (lf 127008828350631)) (lf 3244399)))) (node (node (node (node (lf 1613973) (lf 3416479) (lf 1613973) (lf 1613973)) (node (lf 57727649128487) (lf 7822230227550390878248) (lf 57727649128487) (lf 57727649128487)) (node (lf 128657491869899) (lf 918836585008037946) (lf 128657491869899) (lf 128657491869899)) (node (lf 66527500509225) (lf 8560036930209727168534) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10805715081) (lf 756688308335345688) (lf 10805715081) (lf 10805715081)) (node (lf 96768634421388) (lf 819749695013699628) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 981896875395989580) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 8781623053369664536624) (lf 958565) (lf 958565))) (node (node (lf 84628054144109948558278664) (lf 8634058094784834912280) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105015642841255) (lf 11543707692) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311374647448) (lf 8486529214475047567450) (lf 119311374647448) (lf 119311374647448)) (lf 3178785)) (node (node (lf 12819095707) (lf 8633913981795782049820) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1053941276905127988) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 8560262102494514708488) (lf 7181459491) (lf 7181459491)) (lf 3244369))) (node (node (node (lf 92369178460297) (lf 774704900767711239) (lf 92369178460297) (lf 92369178460297)) (node (lf 128104447402149) (lf 954855485617012776) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713499443340) (lf 112156629106760) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030076604459) (lf 7674728328156437577760) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801187861) (lf 7822230218754297856024) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 837764096744439852) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 128656551526476) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 8560226106682844512324) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738740763) (lf 6862945485923151052828) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691323417) (lf 8412553066105004310580) (lf 3691323417) (lf 3691323417)) (node (lf 122610245001371) (lf 126459138850916) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 88521223381137) (lf 8412634117704157593628) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630279) (lf 12214403126) (lf 1630279) (lf 1630279)) (node (lf 107598678058756990325784612) (lf 7969660049559096819724) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440987))) (node (node (node (lf 112711552966797) (lf 13690830855) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 954855486422417448) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1035945568885194824) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 8560226089090658467876) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447000599) (lf 102264782405656) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318390276241) (lf 918828890037256236) (lf 97318390276241) (lf 97318390276241)) (node (lf 118211661586583) (lf 14227865684) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 8781623070961850581072) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 8043555121041219354652) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 8633995059783214399540) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 8559955857719852957704) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 11611218085) (lf 981870487116922908) (lf 11611218085) (lf 11611218085)) (node (lf 40136939708425) (lf 954863184614424630) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 8191291194421656813580) (lf 61029808136231) (lf 61029808136231)) (lf 3539301))) (node (node (node (lf 1695919) (lf 702645111196188696) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 1035920281325846568) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 125352379449416) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1076488969238724782) (lf 8560262118987189125158) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143619768341) (lf 918817894920978456) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074917) (lf 8486484153190006341676) (lf 4094074917) (lf 4094074917)) (node (lf 53332287348761) (lf 1053959967663194198) (lf 53332287348761) (lf 53332287348761)) (lf 3326223)) (node (node (lf 1302559) (lf 8633886960198017777692) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 981883681256456244) (lf 4228341791) (lf 4228341791)) (node (lf 122610177917086) (lf 8560036922513145774088) (lf 122610177917086) (lf 122610177917086)) (lf 3195205)) (node (node (lf 100617059377319) (lf 10469965852) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 8634103147273783115830) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805189808295) (lf 7969786154746709934100) (lf 135805189808295) (lf 135805189808295)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p40222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c16a506b8b461952834c197024a03ca833c2a720cb024c167473f8e7e097280dc18b00520c7480d4fa7843a3e9a818c57f0b0240b624d85488ef31f243bc4fa7811e40c239ac2b10052062c81687351f4d418e18d87388e6b1cd4404877495df159c57747118de2205c38840ff815a03fc0705061832e0202298c46b209514ae298852b1e191bee233860a80e71bec039505f8152417622d80808e0f02a437cc45d01011bde0128073004a1bdc37c881710121b9c383803101c208441898206a0b71e043735059804a011c398903ea02b40540da5057874640e27e2cfc500e541561558fa6a0a702a482750518f061e4640c8790a09f0adc0404fc780e63f1c071504d80e61bdc40b86e70065412e15c8080a09300e47fa81b4a08b062c0219044a08f0c7439c504581620c747f750438c7a3c32141c2831e1940fe2228025074640fa820c025207f0f941e2503d8f3611ea37fc6ff00e540ee012810301c540e631f840e9e4f161c7934fdd804a3f7281bc277059d405e0819016a06b1bdc039503380e61bdc40b8fec9f533ea40fb503182121ce2401c81f10061a32817c025042e00c2816c355070940ae7f9874ea053040c046821d054a1ce2813c02507ee00ca7dac58708fd1ce601290250f921ce40fa80071f69409601286ed00613f167e281fa8eef1fe43bb4fb780e63edc0da47438f921d0a811c1a52043135407a478b8ef61e2a793c07308fe3c9c37b501f9fea06c280ecff30de9406e05880e0a033152c24885610a691dbe40f876ea02f009404681830362038480acfc90e45404e0e081768dc71b8c3d250118da2203440f881ca01f13bc09384e48dcb1b943d7500d8572081a805c82d0f7b207c3de50098cca180a407c811101d1bf637e8072a00f1ee43e988328f53207c3d4500584060cba801c1d7051d400635885670db13ffe0cf83929ffb0bb41bd8358905320ac4148f889ff7117c0404ff988d615fa39ec8170e793fde40487349feb1c8c7f9c8090dd13fc608181b09fdf009c0398fc701d13fb63a582d48edb20ac3b64fcf80fa0e4a39fc73f1f9e0b42379c8190de53c3634686d11e1a20027f5cfe70db13fa634e8f891fcf1b4478688289fb3011401481cd1fb209743998fe590321cfa7e2cfc50e693f8e0148fd89fc3003c008817a8e631e2c371c0730dc61bfa36ec6dd0e613f7e37c80729fbb01cc37b86dd8dba1b9c01a478590121e127edc7390f921e227ecc1cd03ed3f5e1d184c507953f56013808f04663f4e0848fa085a70b4c0394fd1809a0b3c3798fcf90321d327e6c45901013f2e7e380728ea71d4c0394fc990121c1a7e3c7071f8b202437c47538df63d1c07042d38dfa0b4c370c6e10ea51c0e40b87029f87009c04681031f4300c40398fa10dcd1c563fc87149f633ec43984fc1831203827dfc8170e611c4e40c87128f03205c3c04fbd8052086c0fa81b10e62205c38f4fbb83623ee60398fb79f421c7a384c7090ff21cda7dac0e100623ece3818fb1902e1b9a390c1b101821c84380c8190e013ebe0498fa49f5b1b8439c4fab905a1fbe40f87ee9f531ce403986e10df93e9e0e681f49f4b0b3c7d1c0730e963e8640b86f69f3f01dc1c94f9d858a081a7cdc6a70dae3be677c86c69f33158c2c64f9788de10e27cac1e506151b9637288149f2700f409b4f918aae06b42c74f8f81de0cca7c6c3a708813e2e35486150d8d3e2635386d88eb3207c3ac4f87818e3e0a7c2c6b5078213227c1c2ef06193de603f85808b231b442c88f7910393e0635986d89eff031c7bec2f106193dee2c687a91ef3207c3e64f77892e146c79fc0c909651d6e3688f3f0eb53dd6067830c900b201434647ab90221eaa387c6e50e1d3dce3d387bb90561eea7b8c7bb1056202a7b7c68d0f7e20444024f6d89921e9c3d9c82b0f653dae13683689ed320443ad4f67838601540bc40df8d7213fc06f84ca9ecb0b041354f63857e09b27b0c3b508713d7e20a84389ebb1b1c7adc58d0913203c40887ce8903120403c84889eb31a8427a848d094d3d5e1b3836b058209b27aac461083d3d4e7a98d9707c636427a9cf4b1b360f9c6c74f5185a23d3e39888170e951dce40b87729e9b01e403e81c69e970fe41f08d929e931e1c7a3c7f90e1117b61e885e50bda1a6a7a2c2f106153d0e34f85c31e831b443ec8f3f90222082273c6bb09ce3cf623083d09e7711841e74f3988c6107a79bc46b01013cd6347869509d1381e22e8f329bdf38446f784c11c0d3cce0cd857a9e63111423e4f2f813e065c09281c69e5b04ac2934f2b88ba121a794c7811e4f205c3cd4f25857a19f2791c461083113b6276869109cd3c8622e848700ea15fa2bec19b038d15e62be807d0af13c7e22d84869e3b066c78dc45d0afd3c6622d83d09e2f10d422c84189e2b116c1e74f138a9e101c32d8f118a663c3e36887bb1e1b20ac40d4f0b901a1f5e40f87d69e130a1c783c6d10e8e1ffc4114f058d321a4410183329e071a64348819d033e0cc2780c01f02f93bfe2a784070a713bf62fe8eee9df7152c29a4ef990163bde41588289de73bcc66f8ef589ee3402779c4fd0a123332778cef10cba2a040f28b9c9de33bc454c81e514253bc60f081eb144d3bbe15f820e97c7152c2b084910a652ece7768bb30a262f8a776c4fd0a022eda363c69d0d8d) (ReplayFast.packedGroup 6 0x119c1ea4fcb83063f2c073518186c23d928bfc2b904820b928bec64322f70de412c8364a2f31a0436a5177870e0bcc1b245718ae219a436a517580be05f28b9c6cf22de159c3d38ef70da945c62cb85bca2df123427984a8a2db1f843ea5165891a45928b5c6cf09e6159c80091698b1e459e3e88832a2cb13cc80084a922c71eac4175161818e0c328afc49b0a8945761bc9000a2b70bcc1985159893212c28abc7d90fe1455602f829ea2a7453c25651518d2e173a8a7c7af104145362b1914b8a96163a8a4c4990965451e3d487d70b761a1c2535145893212da899c6a70b4610542a191330c9d450e33286d4a283126489fc3b5096d44f6077913b8d7e13ba89cc6bf066144de24b84b4a26b079418851338cca157c36a5131900e1fcc322512f8b9644b601085c8a257125c259512985de0c3a893c14b224b10542a451238abe3e22890c3b50b9d447e35f80ef066144760f58f44a237099c1b551198b46193a88bc4150a8544563d4856722271f342c651118d7e03bc28d84e8a21f052c2a2510d8ac614da885c7bf22131eac254479d8efe1e72883c0d3096d44163f6881aa20711bc2c651018a1212a425380b5074e05f422081ab08de164a87fc4990a8543b62a690eca1fb099c32850fb8b46172a808d0110d8d43e61338364a1ef1e5c3e050f585e20d92879c2eb06b543c606a8310a1df166432250ed891e14e27ffc2c106c23ffa875c0290f121e147d68fdf000607da874c04708a21f4a873c099010143967b380808de71bcc3c14dd3812202140478dd2a1c708dc870c3a307d6437e1e290dda0b600d226dc467032a136c29e857a8de3066c05386f881ff009c04390dd01fe1c0c37850dd82c6013286dc2a707094366047823707ee00d286bc5a50c9d435615386fd0ef20e12869c3df078a434682d8032a19f15d424d8542a19b06740a750cb8a7a0542864c5d70cdd431e18c80e0a18b061480f50c381e603ec26a81388e830fe436286248bf30aac0e68355063a1d022f9c5f30bf21a6a860cfb103ed406e18e901b0e1207d285fc497096142f63fc87bf0a651d063a08260a177123c29950b9839240bc7d881f4a16f0bbc185475b8eb60c1a85ac24905c942ce0d18080a14f3efc85350b187e210ac019901d009d42be37787a508fd42b60d280f2a157168c2e450a9857a0b92853c31720a942961c580809e6f069c79b50a3873e0f0a850c73b0ef619ba837c1a320dd427e2ac86d0a13b07dc00583c4a13711ac8444e078a52381a194c32906421a6a84cc2a50bb219ba79bc2c91e6d425e38481faa12b11742c05083a1064152849c2eb06ad4246215804ea11f134c1e7508d87f600e27a8c2a50bb23d440fb43b383ee1ccc39d877f0f161fac1d983c709ee188a845c4c501d140f63e9903ca1130b2433e50879fe600d2814c46907a11d068148740a10b0e7c1e250838e6e1da41a65081859241fe2348080a0fb3d042e0507b863641e682a87091f8141de3818fc0a0eb3fcc01c50598302056480f473f808a09dc39f5057822600c239fc1cb0e7d41260188fb31f81411641090418fa2163281dc08905023ea281ccfbf1fd940d62168799104140a67fb90549fb3040c7e04fd781ea1afc19743358dc20b52196c32d0d260cd27e8c1fb1f8b3f6c1e24fc38d8a0d3a7dec0931f793ed601290488e7f0a8c39f4fa980823f427a9c0291f513d2e0148fc49057113482c46dd80561b72413c1831f85139e27384e8904b11247da4823854e0b5240fc04720712076023905690330ac48224817889e3f5a408c60d1ea503fe0c180fe9013060c81d4805830640a23ffc4472081014602080508ffb0aac7ec47fb87f63d2a01ac025006900c60128030806f009401b4033804a00ca01cc025007116fe34f85be8b831a7c2e04141808605020fac02903e90976022825c8287010c0a14145808605121e3c02b078d0f1601583c4809b010402643c380560f0a1e5c02b07950f2601583c883f300a40fc41fd805207f20fbc02903ed07ee01481fa81d3009c07440e3804e038a072c02701c9039e01380e681c3009c070440b808e102a206c0470819013e020804e860f1a8c18344ad8d4212b2255c6a1095512a635084a884c30114130440f808e103a253c6a1094d097e022825e8b871a7c2e145bb8d3e16ea2dec69f0b791fe640888048f6f20443db47d990221f623fac81f10391e5640f87948e8b207c3a24719903e1c623f3c8090fcd1d9e40487668e5b202439647d3902e40d23c7c8170fe91df640b878e8ee31df43b847618efa1d823a4c77d0e911f463e987d08f871f4c3e147b98fa61ee23d7c7d30f5d1e663e987988e3b1f4c38e47f38ffe1fca3f1c7ff0fc51e5e3ff87968f1b1ffc3c647db8ffe1f6a36fc82b0dbd1fb641587ec8fc320ac3f0477b8ef61ff23f5c77b0fd51e963bd87a48f931f243fd47e98f921fa23b5c7c90ed51cbe3e4872e8f8f1fe43e347698ff21da2392c7f90e491dfe40c877e8e57206439546d1904e1b42410c8250da1207640e86d09037206c368480790461b42400c8210da11a36403868c8dbf2004346400d8dbe003280fc08d004a407a839c35503160ab41c25055805241527e0c0b1004e3f02838c0a71e5541be1648ffaa03f407c018506d832e048407950498b160fec82447478ffe1d1a374c6e91012)) (q (ReplayFast.packedGroup 6 0x5c8a2841ca60711ac980c2c301014bfe233908ea5fb075c14652fb82964b6297cc2f3065d184e30981d30cc245c2106c2b904194136826800523494bde3e9800507854bd618d92e0a5e749cc0fc52f18d2e181a976c31b0212088405692ed01c201b403192ef83f63ec401852ed84421c2c7a38fad0dd607ec0329056a5d71a6419952e985e20d9a973c23b20194b961cf83c6a5c71194161864b0cf1493e939924ea5c3072410a81f4a53b11ac0d3857ea473073491c5293875e46a2719ce331a82197c65f4e338cb6196465a4dcb86ea0ddc54d4dc99b92372c7194d59822a35628d6c3e5255d20468d688108ff746b46cd87fb1b3d46b694e929299730ebc1d68a3c990332e41d58c8098f331fc8d68c78a5bf01c403781f525bb1c2407352db83920ac40fa52d98932151296bc1a1029d3be63538ef90da94b562a985092021102e1d0842308154b4e2f49028809b02140268030a5a315040aa52cf813e00fa966c117011a00c2965c3ef0b6e0ec2964c4630a7e15fa33bc08f006119d633a807f0ced4b1e1338298a58b090c961c2b90411076e0e481f503b637b639587329abb35740848deca4b3028492c52c18cbe16ea924c5df24914afe2a6848f094d4a5e0e49296a32f465c2c952bd82ae46ea95dc5290af54ae629f8150a56f3d241e552b5893a1a6a6e4c16302b23722959c1912563131407152afa55e0fc41fb8ec8a55f3acc1fe8eb6a55b0a947a552ab8b924aa634a84b6a54f149c952c5252547125c25b528f87c64a3a371c31d100911f6371847ca5434a8475a83ff1d6d4a861fa83f71d9d4a7e1ef83eb07d23b0a94ec3e907ca0fac76e529b839a3d4a7f1c2ab1fc542e610b90b8a3a31afc8e8529980120f2a94bc21324a14a562a691e6a5274a4c1fd83fd1d9d4a4e76383ff1d914a463c387851e8e3f7c00080e2a51f0f746c4528d8b3219642de528b8b42172a944c6950d1e13aa943c6350c6618262d085ce8c0b18243478604a50b060c6d352838e06038289fc497227d4a0635386d4a4ff1054327527d80be110293dc3a30815470e0c491c2a4f31f5c93bc1d70cc2170a93ac3030b7d49ce00590dea4e30de48b252098cc24822937c54b1fd51bce379804ea4db123425350d3873e434a935c213042e3602815d02b05a149a60e38df49ac304346b05267820a35626adcd610202356a6f5c117022604246f540e983fa1c240745265829605da92ed25d01bd498e0f59151a2a20c2a930c5a10c0d497e2468f850b1a49763d987caa4b707243c187890e563eb43f481db03f20cf43115259849a00fa92bc241040d495637583e500651936325864d0c01436e0c290daa4a7086c16a5251854a3d4a831c10920c5493e36e81f6a12309cc17983668e23136409480f4815f022c0c6815f0a5e424438880aea49b0e7c1ed83c2a4970724924c2b303ed491e23c9087a10e1e7a922c5f120a1490e33885a50c01490603c80770cfd3eee21b8418828706147dd40af815e057c0a1453d8a7a055291fc23505a948f60c480b101d148ee01381910df948e615581fca46f063c07452358822433a850d0a103ed47c68f8866ea4670eec00e85ce8c8f1194323841aa463201c3f98640910348c49198881017a2732919c0b9017e241a918c8c712f602ec5b5522f8d521b1a916c49724571afc34d52218cbe4882914c3ad244f16642dd522581de1afc911c49b0a863cf42775221875618642dd521f8332465290ec5bd0d0e12a290dc3ad228d486634384a10b8145962a99164a4270ddc909521782f2005c0bb5215882a10fa909c663009610ce40387970865484635f84e4a41f152c2b18532a41b017c14d50c1a18200d2905c7b3099547f62a986a123f948260e985c2a40f02d42545205a32e163a901c68d24031ebc25351ff89521ebc34651fd85da0dec8e651fb8fea20348fcc6a70d8d47de34b830aa3eb1f6c3ae51f3816a05ea8f8c7c90df947be2cc85bca3db18342e551eb84b6190a8f4c50b23cf123c25447b18ec21ec28f2c8070fb616ea8f1c7f30c85438622690e0a3c3096c882d1050c85477e7f386d6a39b0dbc8e651dd8ed61bb28edc5630a694766019901d00a11b9637284a8a3af1fe44175109a21220028a7d14f094d404634e90109b97057c6e551d5857e0822813d02723a73ecc0704a61857208ec1044a4f94c2293c1d58a3ea3a303bc24b84e909d6473e23383d0a39b197412d881b0eda0d5a8e5cbe309fa15843de87cd0b1d472602282a30df9414611f8208881f11341d183cb20a2103a8e3c4510746177c1e551c58bbe0f228e1c0b11f8d4706023844f0fa546fe15881931fbd46f606583108217042c07351bb833e0d840a751b98d5e1b5a8dbc0a5033202028dac0a52367066c04051b188d20f52736c2b7052209aa6c1d1b11b06088473651b1846a086c1198d7ea35f186464151ad8c2a183c63e48299052202a8d5c49b221d46a62cc85c0a34f10942118db6a34b43441e151a39b7e042c6d351a1a01614d28cfc0a7013236f28cec44707ca43741e4519b854a0aa46fd51998bfa083a026d01d0099465e3e88820a32b0b0404051938ca23d528c8c0ad016236a27e3c0271f8d463e35e869aa31b01e403b867aa3170b8402b829a84bb0a8c0e5827704b9462622a85d70789461e03f8208a30b067407d518389a6) (q (ReplayFast.packedGroup 6 0x4f2e9e586c6918f0d0c463537b838205f299ac6a7091e1a84201935f1ee24dec99a87bf0c1a0bf421b87f90b2a17229fcd45b0d422c045c18d211a5a34641b9866103ae1a9c28493f91042201ca2e87af0fb60bf49d192190b5b16b4786545d96022e0c6968d1906e61a9c96a545b8a9a154c68c54598cbe0ebc8a754578a9a154c4ef5455905a513aa29c833289d51464108f0d0f5e0bf4254544f8cce1abc36a544d891e453aa25c33d154d512619e8beca88f0cf45525445875e451aa21c3871967080c659517b891e166435386a126be158c3df87c10f861fe43f9883305ce43bc8bd8f88a88318645a7427d8b3247e440687d70fde16f413e90eea87f28941a08b2ea8670dcca19543d8a9a1a849af93911e1d50ee90c8f0ca87302540a1529386e64a4aa1bc54d0aa62dfa64fc54d0ab2154c64f53f98d4250dc33081d710023da43ec87ab060e1a2434593f90b7950de580937b161550d609d8368953f0cf454f543383ae4f3aa18c4c51b8150be3ec9170a85b0964877542b8fd21e229f0d3e10fb94e562789394a853159c36a52938ab24a4aa13c553131d509640987e30bc1508e9ff8b1c952b196432e8a94a69b166c333934ca8430ee42e8541f867a2f52a0ec513169520463e887b90f5e1ac424685671021506e0a585450d323d5aa0cc3b90b9d505e2a0869aa29f1a848a7541586f23faaa09d177070e50229c1d383060d504635f80ef09d1503e19e8bfea81b0cf4554540b8cce2e6aa04cf6325f1501e30c9228a80b0cf45eb5403867a2f0aa00c33d15454a4e1d7865b0d42208440091310f321f64218827f25254ffe19e8aaaa7fb0cf455053fb89ee142467d53f98d8a12a256cc65915b14fde2cd86670c814fd632e865b15154fce3ec9292a7e31d8418353ef85d20c1a9f6c2f3070e0d9a9f5c38719671af497c4adb9966198432f8ada99672c443318cb295b3197432d8ad8a7d33c1c14653e7809620843cc8430937326f49f389b90aaa272a9f3c5570aba323a4dec5590aa6156c4de53e58c1e48ba9f1c1e105314f863d784aca7bf183c8fd53dda27648440778526a7b7095c9ecc00f053d4f5e09d915ea7ab118420d53d38d320d9a9e8c365033e05429e7c5990cb24f367a085bca463166432c9230a79720343de8be2a793116424353c78d76182a9e2c37112dd4f0e09e89aea7834c747cd53bf867a0d1c51a53bd8ade14ca9ddd1f9277318645aa53b78d6215bc7f553b58c3226d29d9c41f08b21102496c349125924969d98c6f0a3224929d9c5130a2e23b2244c58f09121b1a67ac56719e94ec61db9106a75f0a4c1ce53ad867a30029d5c69d0d3e2e5a67fc5130a0233fa9d4c7bd22254e9e491833b17e94e9616e829ea74712b42538303243143be32c90eea74302d48ba539f8b92173c0f08632a73b0d8c34d41b9837202029cdc6810d8d4e660a38178a72f4d1c2535101901a20543d487d122014cd6247935f0f7e1ef43d587cd220125fe99a897ea72b1aec27253938f5e1f729c8c48f0a124d7c9c7d37d0f7d4e3619e8bdca71714242868c74a71318341d385c8a70f0cc49c2c19d02a14e0e34584a8a703029c243537f88ca19ea9bec7ab060212a29bdd35f091e1424885537986f24dde09d8366a6eb0b9c1b3537385ba078414f537193f602fc676536f8cce320a9b6c2b120c54dae3338d34a6d3199c67453678ac6159c662536589fa144c625535f891e483a7b8c48f241e14247b891f89023129c26483d90b191fee40887faa1db123c9af90eca6c70d045965361a41e4d7e7b984a6a6bb147429380ef02614d6e3338ef8a6b334ec2b18d2ca6af025c81e53558f761f2a9a9c50909594d4607d8136a1e70db4879534f85c20a7a9a6c3c10bc14d2e3f88644a6930eb47ac53478f5e20548fc534581b6132a9a1c3b9268307b42e7533f93fe02fc678533d8d3a1a845b8533b832a020299cc3b908814cde1b6837513353f2e0138fcaa66b0db41ba899ea66726041b88b44a66307b414f532f8a0e142463f532d8a0e142464448b9868222e2995c80d0d8d4ca619e8349068e2232993c1ab07394c9634f9130a6470afc13953218f5e45ba98fc5070a1213cc632490189fa2402898c65922614c763338b98a26316648984b3f858619ea4bdcb3f06e225ea98dc50909e62df25a1c5070a122d5a4bfcb4306e225fa98cc5090a16232a98bcb950cb22e72923c091248d484e2ae9212a1c7113487150c3834a430a7dac0911f693ea60448fa8a18b045c862525581224952929c2a724a5418e1109062a47f0a9c91f52a1812e0b528dfc029237d45ce3589172a33b02448ce51d18a364742864c4552191406e158901a9ea3087c7a84fa7854a3e9a415c09110554a4e32c9292a35b11bc8d652578572495a947c3eb251d4a7e94f92a0a3d315348f452298cb248a28e2c455238946be30791aea36f0aec8db510d8336160285ac0a92169431e0c790c6a163152c8865059811642c2087c10f20b1209604a88249047024c411481d889a207240bc02b102d102e222840aa62b04bc96752c983424b2295cc1a1257146a632c91a8a2ff02848bf5199858e46628b7c55322dd014604280508a7b068429e53138bce4b12865c1a121954c4615f826aa61f09b403f841aa61b177c927530b8296151a984c14b260f151434c836aa60b) (ReplayFast.packedGroup 6 0x1dcc38f517d8b36199c8be91b8a98311dc0a154bd89fa145c2898c3b1eee238a431c5170a2652a47bb88f088eb11d4a1a8862a96334ac32e8b02a86b352c32e8b1ea813502432d865d15bd502658e86631981218e43184751a5d4e9e7bb93a690c711d4a31891f10c64c261b98b1e90c7158c2a586a310421f444318d4b2162101c6614cb384b250d2431cf61087e11bc2c684f1096212e434c81731ead11d6a31891f08ea218ca5e94bf0cb63292431c33d0692218ca04843f297e1974a634863a98a218632e8aac88eb518ca608cb308ea19a61b98b0288eb34ac3518157194a218443185551036208477b87d1261233dc2b384fd20024a042c7858d056a19a41a4847502854c267bb8349124132cea588cb306e62b74203930913664cb2a63c56315ba101c567848108e63b62a58d4b11967158c2a586a310363fa477b8379067a0d1ca6390b1289e101c52b8bcf196632eaa63c349067a5312685d3ed22ee04ec7b1901925f21afc35e8d0aa98b301c49a940926f703249bd54c38d7a080c2d086290c05530648f94bd80b610faa5bc33d17e552c61b98b1aa00b1af480254ad870e4be2a31d4631a79526622f8486a90319745865463867a0d24a315409a7da45dc1c381712811518e5fc892922ee0e1ca11c1c1281309b415b839ca7f3181c30193bd88d20f3a48fc91f08c64b242bf8f6b80f6069c7b5491f85ee247a984c56315ba518c58b491f923e4bec58f9309265b0cf455650b18a9642c248fc91f265a4ef497d865d06e61a8c201940927f242c640d87bb100e1fcc2b190b1241e04ec34386830c8a3faca08c259290150262a593f997e60cf469753bda5f64c22553caa7067a2c3a9c8c33b12554dc65f6854f178d4cb697d932c91ab0d2446a532d9a7a4c24987c33d17f14c268bb826d00fe107a6efc13b0a71270624893bc937b0bcca4c491f938252b44de94b5123e1a8c6768d390aa6377c4b280bf10021eac8b78af528464c161c391f3a2ee1afca044ddf923e26f44e08ced1a72154ca5694b50d4635049b881d710023da43d583070d164cb42544cbf8d4620044038f690e8e0c1c146804923e527ce0d58176938332fc48f8d3913e6377c0a59309082215147b3869913820d9a6efc3730806377a4f9d41b123e34e467689bd296a100c2a986a310361eec9af93f893830e2c8ca49bd93e652b498283a7123e1a8c201930f297e270466e8b0b13da32b44de93e6a61f0ee49824ddf9bbe2c7265fc41d261e4c224e0c6a3295a2704a5f8b1b13f632fc02588210f3210bc99ac473190d4c166a5833d068e301c540838722ee3d8c97c868f03ce173a4f9d41b1a96247c4f98d389bbf334c1b98ae927222c02669c5530a96334a4f9c40319da34aca2d943d266a52fa4f1c1d71e8526ce35e9412923f247c6a549918ace3e4248fc91f25f612646ef8d3913220e9ca5a94ad24f226cc2ab86a323f60cf427885170a2652a44789411177926ce4b289f313c626ca4c8d4b5295a1a8c25b84b109e226442ab927923f5264619e8349132252c44414ddf923e4bec35194bd1a72377c1d38cbf163627ec64384732425377e48f92fb093252f469c84b1260a0d242408cbf163627eca5b8c870096159c2398ddea97f32fc3318b1a9383155c2aa89c0a97b12641da84b70692033449a54bb83ae170248fc91f1a9552e60d69204a4670dcc58e4c7b8f6e1efa48fc6a31a7248cca5a891f074e34ac2a58b1b06e620043ec86a724f2404493b851318f549e66a08619190d278e289927923f1247e69c923308060cf41a4891f13c652d435184b7096252e41ba837312ca032445954b9a97234aa4f1c33d13c552e641087c317c652de688851b1269278e24586910d32100c6958563241e1f0c4198f8906f25264603491f8a96278c5f8891f22ee0e1c0648f63096e1a4497c54b59a82198458d5233a4661072a59c33d180d48ce1da94b5096e52cc91954b58d323d5c20f807d08b2524c0a854b38d2e3d5c20f807d27620542a58d177070e048c7b1832ca95f18342e44ca38aaa152c65149e38aae152c4f15279a4f22032a56c37529570dcc4b254a989fa144c63054a786e6075ca3d4cf58ac633d2a52c1d703aa2832a51d4a30a9e152c65854a39a3a155465354a19ed2527e3448306a93b0dcc4b4549b81921492a4cd40906c9525e2b785631a05279e4f38d1d0aa227c24f3c54b0aae279aa4acb5d0a9e2dfaa49c05b076e1102a48cb810a962e22a47d48f12f215445bf548f8a96155c4bb48d78692235aa46c33d17ee152c5f74a33867a0d1c519548b88e61632a44c6190a2616f4a43cf0b0d8d52163459478a9070bcc916548186f20da2a3fc3f907e60f9c759547d8d2e0d92a3dc80128f33da43ec830728de1702a3bc3a7096d51c624c9470a8eb005c22054738d761a6aa38c4b1003e4522a37c3a7016a12daa36cb8f0aae260a4e2d46d138a15544f8546d8aba155c658546ba8d615542ab89bea8d732a42ae89e892e325c45ae855d12f125c62aa855712e151a624c94678042007425b5379a6f23e22a32cbd30a962f524e5cae30a962b9213ec65904fa47ea4e4c9c90a9615444e549c999a2155c4e454638cb64fda7adcf5b23f14fde9fb8fab289d518633087f4a4030eb491487dda4021f72a2fc48f28bb123467c54578ab6515a18ac3150995)))) (q (q (ReplayFast.packedGroup 6 0x11cc5aa4baf973a3e24a27928106f22ebc5cc4bcd8b222dbc5e685530a1206ac3fa880102ee20343d580b523f24e242564bcd96de154c2849204977b2e34569d31f010e00340a593ed2836157c5698d3d26121a8c2c8814b2a0233c42a987f5105a352c6058f81289e1acc1bc8d490daa2ebe1b483670cca3d8c34c86930c164f542a44b5f8fea20b436a4ad3801a052ca0d855f27da4c7c5698b5f06e64cb25afc14b27da1a8c2c89501010e4e342a98509100248143d581ab02ee02d425684a9074e1a0ca57901095a700340a593ed261d2aae231841a954f02d40bb48678abe4c2a432c46f0abe163231ec0bd23d1167e2d085cc816f327c646400d801a4c7c0438b8d29ee167c5c28b5b152e2d845aa848f075211cc05b92bf080e1ea4a6a91128b3f544c006d423263e003205bc3a908e6129c21687970f5900360438ad3193e003405b83730b3e2c1458e8adf15a2123c203850707524d822cfc373288e167c247850906e61b34a1e856326fa101c3e7948b1599167e1b993fc816f1a8c05b940910421ebc2cf8c6d194e141c1d48473095a465c21980b5035601240be459f8d46206c77b88210f86476c2cf863d0a0e0ea4a26463d96be32222cfc6a319822f4485886b30ac60ba4295863d0da902de05b833d0b3b1674331865b155516765e6865d154102de19e8bf30d4620843e88509067a513405b83a9177a101ca1e40b7975e47ec2b183ef0b1900360438ad302ae2c2c0068373154d003664f86a306a620843d787c317b62fec6588c7710ce2194a7d8d1d1a763bfc17483a90d663c4c78694f9031a167c2ce80b702821c540064bdbaa06327c35188210f5e0cf45e38bb717da0ea495f4ad3a7ea2b4c5e9833d19ad2b4e5698bdb06e650045764bdb8d462f6c67794c7192d2f6e3519403067a531c5ed4ad395a6198c32d8ae895a7324c32e8ad2a7eb507c6704b5f880e4d7a54bd3f516be2a5aa89c08716dd54462478efa9dff32c4a7d8d1d1dfe34eaa11d1771ec64fb40a3838725f20cb435f942301e94e3e2478509271e476a647c4dd0d35323664785550a963232647cc8f0a9e33428c7c5a1231d476e24791da96172c2c32d865d15ad2c2e65686631615542ea8594f2aa1f1424286851111d553b6676865d15d52f6635686a917b14c7ea878f6729da4c7c91a84872673016c99c550f82964c7aa86d2bf1709542e285850f18ed54261a38a42aa0f2fec2838bc0aa0b0cf451a5503867a1424a7a4a31867a28c2a80c6971ead53fe2a9854d1a3953f62a58a5ea9f734742478ce0a9f33474670854d095553dea0e8b57171e141c5b8541da9ee2d0e5a1941ca9ef2d442868b68a9eb2f542868bb6a9e724ac47a8507121953c622e8438a9db4c7c0a5941b1ed616041dc94daa9cb40047c08beaa9b711742088438905320a48fc536588c6160298fc3b929b53bd677a931f26ca53929a9c55326a543b62a690eca9d33b7472485871dc9539ea738ef5a9da3bd4a7454ef8a96335a67bc48d19ed53b66638ce10a02313a66ac54b19a953ae1e78604a9d331dc27a8d02a9cf4c7c91994e5999e13ec62b54e3867a228aa70c5670ac633daa6fd3ed070e051ca6ec0f50659536e02d8d2a810f0eec04354d98a2e535e28988bca9ab158c5c154d38d3a1fd2a68d4d10a2613ec5be54d196ae533e27e8b4ca75340642b093a8a9972caca4dc34311852ca635686ab16514d562a5858d26aa14da23ac4b1293612da043c08708ea12640a584b7019203547ab82f3299553363038601040219eaa65d4bf17415326178933581aa0c325b9c5670ac62dca23ac475266952fea5f88c8a8c70de41ce5335a8c60324a649334a97f0d0c5985335a8c60324a5f9334a9931a6499a54c7880e42c2a5fd4bf02763d5a460c8c1118a14145ba54bfa8c61a5404380d5019217245c68ba1297e230628b84fd118152fe3068b8d174247e440687bd297d518e25c8525096e1a54a3154c5856e026c17254bf96f640645c254bd944e187c5aa54638b9e07049d9c01902f94cd629284b096bf198c5af4b5b8aaa152c5ad52338a2e13f428988e6a20f441c282851918b5441e475850112214106582901915f123e62aa854b11f12f162aa854b178934ae9d9843e923f0adc1364087810e12640a5854925f6118c7b585811eae0bcc7bb891f12720cec605491f9eae0bcc19e88d58692236a41ec33d06922362334c33d11a9021e1dd80870af211d624b9106810f11d41da80870b2352fc32d865d15b9021e23a9463123e19a404385911a5d19ae4918f7719f116461da86a30b220dcca634591a162101c1da8cc2810f19a423a83b528c6247c65180871a591016410856709f64102043c3b509020e9c35181570ac648cc40d88211dee1eec3e8866b266a10cc2c88ed90b1a01040248087035610140bc817d0276032429a86831fd61b5415a811b107a050a335c3b5198119a623a83b528c6247c1a984811a5619ac65286690aaa1a8c41087d1297a31ac23985130b1952f62b3834912423ddc67b466b8ac619ac1b98add080e3b642398ace8cd7158c2a586a70d46055c858881b10423fac023840708123bdc3e894bd250216342c783490cd6025442f81429a57055c65188631a561a9c351856316360dcc40d88211fd6481477b87d1067a0d240c292810b1a0ad404a83850362) (q (ReplayFast.packedGroup 6 0x2bbea118b670a12508c5c1944123f220343eb9407169d243e14387c1001a2e7ca8d94b5170a2bbc27884fd121e032419e84b317c21a44a094aefa96e45dc7b194ad0d7a2bbc5808d2503ae165c30793e51e1616f2577c6a7198a54a40eb8aef26b62bfa5cfc2870f821a7ca118b9f170a52dc8bb8f63295a1af465f8cd32a062c04692866127bd32fe5cf86a71a4e2bbc65f8afe9a4f19640eb9529198b183c6934cbf8cce32ce3078ef8862b20b441788030f6e0c5264fc4fd26362d925d7c55316dd2e7e27e8509198919ae905880a850f1f04027866b050e125c2a595350d3e158c5d08f5702762c7c0eb8373100220843e18c9f1df50a1e335854b0a52013ca9a87c10d3e0a1c8bb93ed1ec604eca5686910d7a158c5cf8baf0f86410477d81d706e61a1c345947a975f20cc4108373163a513c58c4b9f8ac62e7c5be8b9b175e4062143c66b0a96013ca9a87c10d3e0a1c09d8ba11966344c5f58af90b320ba435981d706e62004a8c8f0c850f158c2a595350d3e0d9c1bc94e5105a20bc3fa8ba106e62c745578af90b3212441434cb38a9614a4a9a84912751327e343948497eb0e9c25c466b809e1f0464f9423170e19ac9828bf48cd712ec19d866a993f013ca8d8d2e90cf008425b47c1a66a013c43387c097f71964a9449f38d561ab45f0490f89fa145c48749b39eee344a433d423222a54c48b08bf3068624823e0c04f2a62458499e46f5a08632ca027c00d1a8a33c4a9a8c9f009e34ec5878b8f0dea0dcc1798bfb0d660b9c2cc869f0f8253fca7d8f0c8f830bcc5fd8699029615242019293196251349c846f5809e2c3c64f8b8f06e634ec2cc953519e21a7ca1194ff29f61fd440d8801105a1fb4143917d17f626cc69b404f809e2c7a143c2e90d661fe2044c0b513e645aa027ccf1193e022417982e70aa654d434f8ba106e6075c368881b0ec21eec18380b5017a0a1c0278d2d126e476c0e09514809f075c34f855306e6201c3ed86d10ec20c1c90c81570b3243b478686b30d5e2fd402790b10c7e32ca143c1d706e61a7c3688761060e02d40a5950102ee09640e0836911ba0de465f408999e2154c64f95350d3e219c0448b9f1a5a0dcc2b187f5103620b43dd91db02764fb41b38c0906f23e02044d5350aa61a7c0ab8599011245dc12c8f63050e0dcc3fa881b2a7220b43f6917d009d0a1e9f6813b22ee09642a98b8723b61f043f9864327d6502a044c5992a6a154c34f815717420dcc0eb87f50da2206c4039539105a1d843dd87ed0fb645f4027825922f22fd417486b328760c1a027c1d70d3e154c1b988070fb646a41d686d10e9250cc97e82870112013c37a87e7046a1892898c2cd050d219e2a995350d3e052c9f6836706f2219c5cf8c0903ae32fa433c14b06d609641b383790aa654d434f8ba106e61fd4a809131105a1a1420188670db154e62a9869f298e43b40eb8b86aa6f0f343054f8f8d7e3e3a64fcc9f1a7954c617891612a61327e67882f122c2154ca9b8f570276476c3df87ab193e24e2a9bcf7b1a5d54d633086591639402e2a9856323b6402c7c05533905e400265fc14b0d660ba41b98cbf1fd609642af9306aa6345dc1c38f63137a1afca6f4fab9f56190aa97c33d16ed54b65fc833d1719507e982941eaa57025c1548fa4a807186ca9453a98d3e4ea42cc8b1d1a5a0dcc78753a9a8060dcc82093a9155d500e40088212a2e1f0c80c8bf4a753545c3df4aa782762a9a7cbc5610aa64ea47cb9402a1db1a7c87655298d8e3c2c8f755278a2213dc4885525875e0eb46234c7b98f614d2a91c5990d3e123436f87d50eae46a42528306aa432dfc1b98afaaa3f1ac4248856f23421b624e0c4071381547602d817ca89b052ca26551b89323daaa8cc48b28f1545e17486b90ff1545609d8176aa272e041b98afca2d345a436c550397060dcc580537595de0dcc5b9452b8a96206c3dd87f5105a1ac480090190a560de409d9374a2f3158c2a5836506d60de409d8feb0d063bea659c5630d421fd4659882d22f132ce2b1854b0fea206c41687bb0fda1b6c8ed864306f232caa5ad4b50cba19645894f0f9e1e4062a80c1d7197d51962a99464a9f3154c4e54aef8ac62bbaa6ac5630ace243aa57c5990c853dae0a5910f0a923dac9b254539e82489aa26c0c500b605ea66ac55319a950b62a9854b16cd478e403859923c5508e0a58f5698f731ec265541b88c615eaa04c465083d500e5ed9510a7e7101c21650eda7e620023d6c407075e4afc87687ad02761fcca16836a95b71a7ca194ad995b22b6a9e7c69f279d4ff69c985c2a7eb13a427584670afd4e261638206810f01e42c0400d810e00347bdc14b1ef54d8628a8c569f2f0e9c7cb533d97ba0d0c485525da4ba163298fc4031f2d327e64f91e89dff0e9c0f285cc801b3bfc00651158ac6123c2a982f10a1244543df882f23b63e2409d837925d144563d591149dff0bc477f5115993e12a2889c0b51f053dee1788f569e271eec29a4eff81a207bc1874ca78a0e44547ac4c9f816a0c32649cbaf23b532361d484730a0e3dec95f4bdb8f7e1eac95f4bcd803605ea5dec7e90c452ebe3e1945295a71564657408795a6021c5d04b598aaa154c5ac4087977a021c006814b263e2b4c99e95012836157c5e686cf16de14240a5950116c22ebc41987d10b1a) (ReplayFast.packedGroup 6 0x34b42a585631fd62c24400831906761a1c3db8937099626ca13ec04f050e1a640a58f6b116e443a0d7d3ff067a33145f8404f850e037c027814105e652ca0a0c28705e22e7406fc28705e60b9c34c80df062a09f40a081af08123ddc3e041af8282037c14382f3193e050413e80df050e0bcc996869f067a5194a1986c117062bfa0a0c31501be0a1c17888d313e60a1c17882f301be0c5413e88d31eee05042a594ca82830c54469827d01be0a1c17982f105ce1a643f88b310d4e3ddc2cc869f02ae0d4ca4d8ae9101a202c40a87bd10063bdc3e888c9109e213424a8f890ae2163c1c08185035e01cc38a81410a6e101c9d88b6095d33ddc5da47f19eee1fc2469c0df050e0bc45a1827d01be0a1c17882e70b321a7c3538b8516de123c401880d27751fc62b194ca84fb0c5406f828705e60b9c34c827d11a63ddc0a58549080646ac2af87c10b3219640eb837328f21fc44178ae891a71a648d5814b0a923ddc201855f05e227cc59491f90c32234c1a188bc91a70bcc1788b3084fb0a1c18a91ab0abe037c179827d11a6327e284938c91a7052c34c85490806196417988d3038205dc05a932d05e60b9c34f81d706e60cf418387610da2154c2aa944d1785234e90b81ab11a6327c2c78553197d234e32c869f06e648142a9833d0692234a13ec28705e22a6414380df05e22d0c14382f101be052c34c854908062ebc34f93b904f92ca64068b291015327e3e687cb16531fbc77b8ae9a1de50447c449f39eee5362204c5990cb22c242a594b6862b0c5414386991ed6037c179932d0d3e27cc2a5840893e727cc57f4315850e0bc434c8f6b16520bcc06f85990d3e2e14a68831516622ba45cf4b29850e1a647b580df05e60bc41738c9f0b321a7c5c28b29062a2dbc5988b7b173e04ec24781c102ee1a3405a932096131a7ca534409a8660d24362840881bf32b458480df009e0a1c17982e70d322c7c2cc86590d3e075c1b994791002152c9d34cad850e0bc45d04b0981be013c143869925f6052c45bc5490aea034c29540df809e166414382f305ce1a6434f8f6b16122abc57c8b050d72158424888030ff21ed43df80df20822ba445b4b098d3e0a1c17382f105e6166402786991ed62c2432c81d706e651e440093b129452c265998b7d0d722e1c2b0849110061fe43da87bf01be40644658ae982760324809452b896e05ec21b841a850f0a1c2958d388d4b153c656452b8d4a4c1457486a51eee349414386690a551a966928599050e508c00694b50a564c3c8bb82591ec652b435286bd1a4e2bc457d8b090ade199c7d586d49a4f0034a5a8d250a560a1c98791771ec652b435e825903ae16649b586430fe21f648d791ee9a4b0a1c69e4af5892220849db87c315df0de49bb853495d30a1c69c942315d2013c29582871de6507c57a854d15de349257ad30528912ba6574804f0a560a1c57a4d25a60a512a57ac6a70b32196434f8af51a4a346c2a6848f28a1349617b86cf05f20c04a90848f23fd2bd632c86a715ca075ca948619189d2ba6027828702964fb4987852b8a560a1c5c6452b8a560a1ca98916117f20d0c494490f8ade2c02459cb750a022d42295c2870a562e3a3d6d007099514ae99a804e850f0a1c487854b0f5a14ac27e85170a1234942b18d2715ea22cc7bb8ae89a4f1a9c34f866103ae0dcc7f5880110420de43ec87c306ce04ec29a86870d8a16f2692c2870a56142428b87ad121e152c5778d0b1a4a3ddc98294009a4b4c14a714d0b8a2613f45624bf58d1614d2577c69f15dd2c6e05a8bf48a571eb448782870a562c6c662c5630a961a7c3308373067a47ec7f488210c1e0de43e18d0b180d14ae3d6890f050e14ac5c1833d260a2ab265fc8ab06862a8a5c1c5630cb2152c34f8373170632ce0d592048813152c32c85630d4e166434f815703ae0dcca4487f52162531c7f492050f9a10240c2858d012a06c423d87298f4a1ca2295c5630a9614ac0e08b8315ee124419e8b01155a4f941c389bd0d7a2c5a5c1c5630d4e19642a5869f03ae0dcc3fa86d121623fa4416874906f21b541ce863f226114ae2958b830f830d24a71452b8cb21664353869f03ae0dcca4490b1069214ac47347ad850e1f043d685170a12144ca6888bd1eee2dba3d6c7c10f5a2e7263dc48f1603203440587bd1dee4de429a47ad8b32243c14387c10d3e1eb463d80c91eee07040bb813b0ac60c541c389bd0d7a2e6498e8cb2862b158c353854b16622dec24883151602400263dc2870f8231ec98294be98f752fc5c1d1771ec6537a3d6c90f050e1f045c193050f5a2cc25f0c65903a6500a3d6c5630a962dbc427884d22f61eb420493bb101a202c40a87d70f7a3bdc3e8940723b63e242c7858d03020e0404a903c976b47e41a1861911792e7e1a188c897070a1c48785630d4e152c3e08b83070e45dc9f68f6302760cb406d8b6f16f6123c63d4b838f822cc43e0890f17062dbc3d68b609707243c14387c10ac61a9c2cc869f16de2dec8bd848f062a4004201837906ce04ec7cb4b2b81b60cb2580c31918f52bbe3629432921f243c9828aef284652dc1434aef921e4c143e0890f28462bbc7bb88c3050e0d0c5954aef8f820a1c4878aef28462c0419e930517e12c064879305050e1a9c3e08aef2846511c57fc6590b32075ca44833d1769))) (q (ReplayFast.packedGroup 6 0x3072728ce5119c2155464b4e518aa615646584dd188e6154c81a4dcd8cc611cc2aa91968503069c1b3427b84f63a046ea827f1ca509ee13d82770502374213dcdcd04f63942876ce611bc60a0474d50b18da63982856d02d212a151a852c49b2455143e28794eaa1270adc15e8650a09b0adc1355041833a03d2809c5a3225d3f5e19f8345166535766ae81130202358a7d5c25b1e113e5e1a38a3e9ef70dcc1b68ab681c7038c00087d29ed70db48494f13858209ca787c0d5096e3c2e34c830c9b070ccc19781a301e92edea7a8513176d14b63b788030a5a0d62496c6b1125935de16282089a5b4d942a44d2789e213b477a4d2586de3ff2690cfd70659347e1ee8d909a0b2aac2a4404f809e517466b4cf9810233de2bb81490a892ede5d88bb70a122f020d4c0eb035133d6919910699c747dc2e54ac3959214245614cd195a22c3c2838aec999301f41e8491d804a247257fcaff189133167748eaf0da63b9265fc45d090532b616382088a2314444728517189d1446288850911d5327e7438eaf06aa38e2649c17102e604e2630c55508e6164a629c56719f12e4e9b38b929893542ca79936119c13026248856f1f092ffe36d91b91a52158c69b4bf180be10f25f7c0ef06592f96063831097bf484435f8bd78d320cba5dad50717bd2e4e663856f19a12446a6a891b0ade24425c8c02b20992e0e297840e970303c489d42879b0608e411a82231aed06fe3538286837306fc0dc4b2f88e62cba5bbc05302f12cbe1d485071d752c462d182670ca22c445978b6b8b464d0a5a1c48708812cbe13385a30caa1944232841896530e248524b119612052c9838f3706d12c2602982e10535278e1b989e295eb0eb464544f989f22bd257fcaff0a1a14444534aff9586146445548f1891e153429544f989f2245427a88f08a1f1aec30144f98a1e13e46304af5999624242818c5295d30ce419d889e95cf13ac85684e49553166491049f3a30a05da4d9c14b0a9124b63578d0e923b0f94826490783ae075450a46418b32190246bc25511a7004c12848c78c22352245bc6190c36292a431c33d151520f61d68b548fe3123c67b47c183c60c2a06fc3af01bd1bd61b981d72a45190e58f857183ae2e82295cf1310350c563d49206850f1ac43598bea835f1ac42b7849123421b5206fc3ad189102261d783ad1879013e2478491199d00360278089001a34c2044c04f001a022406f854b0aa634840d78ce281bf003402780891a860a1c5c980df05e6503a06fc00d009e02241438b9301be350c18a8d051eee24b218ac00d009e0224588828717260dcc06f81af1a42350c34e85610c850a1ea6480de835f003402780891a8612640a592fb0a92118c29580d517260c54a1140df801a013c04481af01be4c145ff40df801a013c0448d4319c60a1c006804f0112350c7bd80de835f003402780891a86338c34e8b111a0a159c0d782f30ae2348488a8b9306e6190ea5a8af48ae306bc204c14b27d906be006804f0112350c6718bff035e0a1e690911501bd06be7b586992845037e19e8b928113102404482f305e2037c027800d107a0a1c2a9808905e60bc406f804f001a06ba204c28701120bcc178869901be013c0068f6b291a5242143c409050e3ddc006808905e60bc406f804f07010a1e0068089296a0bcc17882e701be013c2b886a70d3a0a1c0d7848f0c8515c6006808905e60bc406f804f0ae2003402780df01120bcca5a84092356157c34c814b0a92100c9fb85750dea47e43068c0105e20bcc1c086990296152434b8693067a0d045c88a25289a4f54a6646f5829620543e8858f0356485a204c00d011252d417982f10d32037c0278f6b0dea1a7414387c1070203240e0840902ee1fc409d8f0e8deb013c00680890d323dac06f82f305e21a9c14382e70d3a06bc3e0848d0c87102459787f10dea50f2044c04f28460034044854b1a4505062cd8642811305041c391f3028245dc7b18089295a1a44a6f80c90382213625b827d803605f20a0c141001a022406f804f04fa20f67bb838084fb050400694b52846037c027827c8fe32aa41b98b2e8f8354bc5f24141a66a0226027800d0112154c672408981124c1406f804f001a050424a45718a1206ba24acc0108130cf45ca43818702235c5974381867a231a0d7d40516d50506a1181408113037c027800d011206bca9891771ec652d467a93ed295a1af409d869d0702102424a8af51a0d12561b9938f15cd10265b58c9317210e06a898d1f0fea51520d7c00d009e037c0d783810cba503454a4381809e003404480df035e09f667a869d050e09f45ca428797de0cf45c0427d867a2aa45f2837315e906be0448141801a013c06f9161035e05041a19115120d0226006804f01be09f40a58f6b06ce4fb42458379296a3dec044828706e62b9c579937d2a650a1e7f4833d0ace2f92044c6a70d3a2dac5bb856722ca02247f5427da7f613f466441af97ae44545f7414197de0d0c48e40df809e00346a2404f81be05040278d3c8283013c14382f3261d037e027828705e22e32027c2870d32037c027814109e212cc0648863126e14546444141850e037c027814104fa0c5417981ae862b0bcc34c814b221e1524231852b019220f213ec141009e037c14382f305ce1a6434f953518122c741b986b304fa) (q (ReplayFast.packedGroup 6 0x458c95f4d5b9bd6499c6ad55b187ca0f646c655af87de3b1aad6d12f077956ae24b9472ab530794a32416d817e05b2a9ec48d09ee12a26e4cdc92a7948c634f92308c031a4c34b8600ab4f080c12a52af8c1a0fac95752f18d264bc2ad2cdad0b6e36daad1c2030c0e1a5c19752a98b421804305862929e530960ee8be493370ed49549120932f30944cd8553132d30962ab855b18495686a4392269a331864a034c2d93aa154c4f849cd8aae154c4e649999a3230b42ab89989a3315442a5899a9947070406491748d4b328c3528d18a6830eec9a0559f86ee56762ab87f4ab37182c79d864ea03f061c80f559986364052acbc587030e06d280ec2c90ca1014680e8050ab2356445b85595868623caac9c46920c156461d78b62ab1f2c9c1a08a1ea6c70d1c9b1558d8a7e3ccaac5c1c9042e07e2a52ca231712074c5494a73a94a2c1c0e88a72ab1307544a84a2f868e28baa17c301060650bc400558784ce45da379d185295a4332212c08b2876109437951e58b2e4792a29c65928a54cbe673932f1a65560e2869582ab0b31bc9978c50ab07144c66c558193aa02f44c1557f817a24e2abec00f02713e8e04b8fa2866f1af419b435b85d6096c1ad557b8b4a1942abcc2df053d55de3058f9d063e1a6aabac4d31e7555ce1978333034648b407a557189324b5e2a492d70a8555be8a3932a9d7318dc203841d1d7155b61d588eaaad707ac945556983c2172aab3c09f038d55961da84b0a36b11ac8da530b882a4c2aab1c46b08c6435a140c1a10501558604782372a01557e153903aa0575484114902aaabb125caadc6bf01de13aaaacc56325013d7635585611eb91eb624686b12002159c27987ac9d4318b430d8ea0a223125c8885407a80e1434a435557803e12c27b6d26d091a3db2aaac37b05da0d5aaa9c0ef0269554618b954caa9f0b0c987554d856207ea5ebc69117ad552e2ee94de9fa317741588fd0a61b11549864a598d8a2962aa4c185012a1bfaaa3c2c304e50f5622d83d4aa8b080c128554387564b02aa0c6a10ab61fd2a9fc2412a1554f66df8df302b637d27e2c4551f8954ee6db8daf1b7211540e48fc5873e0f6c7e2461b8c36187250aca7b1452075c50a553983a2074c5cb461b8c3629e43078a7c8c37185c30d8d3e8c3b2a0c645861d1a8954d611b8038aa670b2433d4d63820a045c08d8d62aa63118c20c552f8306040c7fa552987d20fac70955238dc20b3aa90c2290061546e1bc9326aa33116420d551385da0d62933c111035637ac933550b864a0e727d1c2a91f464a82a83cdb31b5a1cfc6d845f99b6a369c6d48daf0bf236c280ac183202a0382a81c045054609dc7d2550185460b52a7dc1c903ed53d6051803e9e37069478d54f3857e081aa75c46107ad0bbe17794e5803a0c32a71c5d924961cec3f58620a4b7177492d83c4a9bf43ac1e294d9800a002c7a954d588ae112c2c654658b425192a68c2dd0531533630785e2a997003c12754c981de04daa63c08f297f40ac01a514b8ac2452aa57c44508f5529e1008080a68f123427b93470951526e34f90110d024f328ebd1d70db1525634c869309d15246101832ca91b104c21f5489837a52161c7839c90631f8c418547b85ba4b1aa32c6290b9551860f290b6a8bb07041ce545786e21fd29d4c5990fb61fcc9d485bca3c71a7c8f143058fae1ea43fa85c3060a12aaa2ac26904c60032a28c195014e3f32a26c195029d512e04b847aa89317c41e8544788464b2aa20c4470982493237cc0a3034e1be2a1ec2bf010150ee22683a30785422e0c8908aa867192c59f54238b461942a0fc08f0069503e2d290fca7a7052c9e9540d85620e12249c0ad0926132aa05c65104b243caa02c45503923f12a01c4030c9d500609e9018a7ff0bac1b683589feb02340d88ff500654fee1ef8ebea7ef1dbc1ab53eb8ac631ea9efc55f10514eee2ad84aca76f1a5c3478332a7570bac36f46e58dca1b1a9d4d377039e4e9e12c8298a7231ea4936538fa552173a9c6d0fd04ce51f29bec5fd1959472e2a591caa5430aa49504fa786363e9a9bcc05f087d190632c8640a6ef1964a5749c9a8ae2722913c659244d4d9e35193aaa4b708bc92d4753804e1d4a86ac18521a93ef61528fbca523009c9485365862e4b6a9b0c2a70dfa1b8491f535b8bbe471c7ed81fa9f8b177c7e29248a69f0fc401952558dd600c28d2c10324aa0f947a38809001246928e1c04323854cf634f9460a2cf16348b386d8a66b1a7c3fa532d85c20b6404053218a9e200298dc1dd06154c3e0538ffaa60f07747a251b5857a46d297dcd4b0cb6330a94fc29f25270a7416c8272a46748cc1a4834b143d48ce45f8347112148ae2b18f80a423014c9a7520b80f601f433d52078ca24c4430551ffa1260b928fbc1e519c5347e94f8d8b1a3e367a8f9cf3d1e3210e2653c553194d47be28e8132a3730ed42e451ab8d7a080c9fc4b5b96b652528d0c6970d1e0cc2496c6a71259465e2fd869aa2f7150c2a490cf034202028bcc6bd0c0d42c601e8254976b2edc5da4e559caa42c4732516b89320552898c19502a9347600e817c98a7525c6298d1ca22b33ac3338ceea21f398c6cf82171cfd441e5b492bf16fd40d62b390449d0347346894bdb97b64d7a60fc59b23d5307660e8c2d0a9e307a60ec54b0aaa) (ReplayFast.packedGroup 6 0xfaae8c2132b8a177c3c48fad24953f6e6e28569013e049400a8db7002636b401f824d048a41a46d98daf23360c4cae28fdb25c1511e92c8db29e67412c794cdaf2b9654ea2b4c4bb1e6613042628f291b7e3704097925908ba36cc2b48dbca8630e8c226943b078a12ec3ce8dc50bbe36bc12293151b7e1304799479d89761e747948f33aba2369a794c4bb098213146df8dc1025e005479991450a3d1e7625d807d08d6370425e84c51b7e369c09780f4874b0e7cae684471e522ef42db8db3012e496c2ee8daf058e0e941e1942b08ca36ec7e3879d288d50ae04f90610102369c0cd9430874b16dc1cf87830efe511c6dd878b0dde1e243f495cd2596354c7948bbd08ca36cc1d28620a597024401a43a58bae37142ee8daf058e1e2c3778785088e00ac04b90d9074a354c04f808102fe06647ef82a71b69496ea1583c4977b3ca43238dbf002a36dc1cf812f0c1a573422380131b5a5694117925b1b5e090492b9129195a174c2cf83c5144a22643c4834917793ca600a8db7073e371400992cb1b59191e04f80151b6e0e7c7948db3002636b43238dc5259708bcaf94647ab4a36b46db839f077e13c430695cd088e0af48da8dc1097a0f0c3c1877f288e4b2c6dd842108ca191c83085cd09da3172afac3951b69510604b847e9e5343246e295cd012e510423584651b8236ec25e8fc71e5250eaa20d0c91b8a027cae68097088e51043c487851f5a1e7c23f85831b82066c04082a105860b1c6d88daf039a177410f81f6a883111ca20924d1b4e12ecae8c197024a03d22b4d0c91b8615a498a55cd87ca0f64af68d528ad35734ae88d52874b174c0238dbb008a36c486492e31b8909e61f284550ffe40fc1e482791b7615a41d28dc0abe7175c6db95a507ba4624a15d42b0c4157c611c8036abdf04147e052d186260e3c1ca83871b564b440c18105232203821d0c3a12bdb00546db529b808a4a6aaf5c045008e36c46dd8459232957a610995e7843a577c6d655e58e9e4a82af1c5df08aa1e147fb83c500164922af0d5dd2bbf004c6a955dd812e0acc10e95db87ca4c32ae7cdb72a3310d4a8c426f8126061c137552b81463cda7abc4470df236f23bdcf571b623f8c39d877b0cde18dc31f8dbb213314fc7aa4f5788ce069c160919506c2027c6d581831b4e4334029826a86bb176410f82a50052000c00581cd1b620b04136827304ea0d841688da90e9e1e147f99189006a36e46a98f571b82115c0c6835c9eaf0b0423381a70df246546de809f089654ac0c08daa9ea7087c15290990896115c6de8dc11ea607346d882c10df2573c6a94f538bb2087c152903903ed09be2ec821f054a0d740228043000636c46d48f5103ee0d8416082750e7609bc3bd86370cdd0d7615280291ea61bf47d281cd0f9209d46d8866f23023d9431b835d1ead576633784210c6e106aaebc1930316370429f8da8a47f3bcc54150c18ada11fa823c00321811fde0cd84670bfa17a46d78dc3054a087c3fb86f1010236f404f8d5307fa42848238dbaa143011c2228fdca08f119c0cd87f70102027c6a985fd1b5e3cec2708fa79f4e369a3fbc5e91b8617f46d7821f0ba60b241618db51b623f8c7fb874f247d1e5e6d391a3208d1c560d58181086336a40be92b8874b111c21887f70f1e1e143cd83c52896002c1cf8421074a36da218c2a9088e19bc31b84308dff071407944319e7214fc6d4818b030236d41cc8daa874b118c15484472a622aac29f86371b5200840c58181031236b46da8dab1b4e0e946d785df042642821d2c17f012e0b141928081013e354c11995d10e7e53cc6d84279874636ec1cf8db7001200148648dc30552025c223802b0dfe01cc37e903d0f4a1dec38a8743084211fc13c866f0ba6177c6d783a51b8254c496485291b5200840a28dad06a609746d8931123aa09d4108952a874b025c15486d31b6a00541628d5320a23f74169c2291b5909e62aa83a3073e0e940028097088e00ac6a6865b08621e4c3cb87ed100e191413c82d2a193432411a92a0a193175c1f182a9012e111c3a7874b0eaa1e143c787a523120f24864944b08fe0e8c2b38637084236ec5558dc0abab57446d955d38dda00d2ae8c2a9012e08441f295cf8dd200d2ae6c2a90422025c122824b1b5e36b42ef90392495572e00982151b595726ae183ceab8f1b4c6da45ed813e049401f906909b236fc2708dc109be571c2f68db7079a116c21d84271b7a0fb462155c789c2370426f84610bdb1b4c6da8321236e17b446b55c58bbe0e7c22a83caab871384ae0c6d31b8156fe2258091046642bc01c550f802a4a1a029c05302f9386679f814e9ad735ac6c583e51d7535ae1ec83df1b2d2ffe62485118a22543c28c85131209135e36b86a717fd133e26b84cf0d3535866b08d6b021238626b0c11d1ac153362cb94cc9fe302347f84e099c1256fc4ad80bd12a556fe05c80bb151938264558873017e2282215c5fd2361109e2118e09084e36f2211c42b084636eaadec2a71fb9421e04890871f8d56ee08180e6ab73065c07a55b7873e4622adac011026556ce223858b07c211faa57c0ad0ea5499e077851ca3b302148ec4fc7884652ba727d1d514c20a726bfcfc7252200241e14d6f9afe393c11c8d6e9aff08b41178d7ea217123c8858532a2c7154c2ab89449bd7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c38180e709760f5ab04c0a51b5602846a981030306011401280a91b7a020c1f291a5098a00cc6e086e71fe61f4cb1282af2c1236d2b25c1830556418ab24c0fd020603cc6d35647854609dc81555f989761314afc56458f021c0cb1f8313064a590e6d396418212039ab1fcefd1dde36e42e985eb079258f61f58dc2a48348f46d346498bea1924920489f9b7e0474362889eac7713846e04f2788923c9ab1cd0631b5d423e1b081a7211e36ec29f8154a11f119c0d391952c72423c6df56398106009c222804700e61c94083858b036958de98a8db70876469c6df963587da28f297ac4bb056658d400992f51b5958d639b8f470636039a3cdc00703ed038e3cf879b1f92038ab19c211002636b4b1882151b5d58c62f8962ba30e0f42b0ec0a1010157be18983252bde369a8cdd19b1b8258ac25e8dbf024e36ac0c38fbf2c420c4c07e8025010658746da83251b5e088401c86eb0e4a58c43e9800303e958c60c3808300f201d48298dbd0b0e06d2b0ec1870ee65884077831301fa009404180751fea50243e98db305620ad40548daf1b8a36f433c85871b7606d423c87232c3a41d27fac04300d236a41c28ff52c5f0d4cb16c157029d466e6e0962b097a36fc0938fbf07ca0f046de80a91b6608cc8cd839cac573704b108025010658ac1f28dbd233e02a46d5962d1b66061c6dd80472382502415296151b6958b6b1583df07ca36dc6de8435090158ae0779621038a36ac0c380fd010601e403a8b912c5636f405490532a1636bab15c58718b5587611680211b59505e0418032a1a300b4052813101de03f40548dbd010601e41e78db9207e0f948684479815236f40528dab010601e403a8db7234e4d3c1f886e70dde1df43d2840b08f214a42c3857b1b81466e18983252c3a36bc8cd81faa813061415387d2a0b70fac11c83c520b600e233cc3251b6a0b1c191832b2c4203ac07e831308ca020404186791b7e049c6d596291b62192cb139409212217d4a0b5629830a0114156807302861ddc0ab9073070a36a41a9814eac4f192c9205625808a0ab47ef46798106119401682c701fa13c409c80a51b6608cc01886eb0ed23f0c6e185eb25c619e482886372a0d1fde033806f088e1114224844b1b7236ec6e08dc529d646d43fb8db2ac470f3c6dc5621888603bc07583cf1b72114cb0fc5811b813ef60948fbcac3b0c946d780eb01fa049c0948dab1aa60884046961ca0a70a941558db320a636c2b0ec45f05920c4c04080a91b660a94977961b8ba619f27dec0ef024a586c6de8fbd1b6a3c546dc84551eae0b246e2561b81de111c2228db91e7636ea7decfbd014604e27decdab01de03ac07e831300de110c78a8db9089a114c22a8dbb1b82371404082c705860af46d78db11b66073410d8fbd0e6a055cb0cd2b91b515846093902290a303f408e90231b7d1cc600a8db7025e58446dc809f1e5636f41ec8447073e00ac01f8013042236b481183a51b4e370c0729259048a37146d98daf1e6e1e7404b8569063636d419683c310a2063c398561189a61492a18d60d286140860bf81831b4e04a48105431812a00ac22280472c2236cc2b494310f3e3f7c0c381831b82369cad996179b7e04a48115615864a36bab08c0151b6e02541d184452c220f143c2879f1f8d584e235867aac2311bc20180150876469c12685d3002628f46d68215258636bab07c1a501e950c622280950056011c2b494311b82061c7935431888a0e8c3c283c50ba650ec25d9431030a060c0c08db51b4e36a48c283251b5e177cb04d09b1b8950c696f802b008e111416683a30f0a0f142e981ab044e3e8c6e2909b073915a615082a5055236bc2b48dc48427084c0e482a5088e00ac04b846b08ca37046dd8047286236ac0c385870fa61e6cb04960d87b257b2b05c0fd03695826223960788f200548d356059b4e04a46df5431808e111c01595cd28621e243c28fad1fbe07d40c883132bff41a46d35431874650c41e285dd1b8556f6ae6802b1b66025c11480350dce1e047df95bd1b5e0a940e495dd03ea3714189846b08ca37046dd91c1287606440c684bb1b4e46146d455bdab9a36cc04b8229006a1bbc3d286ed0dc21b9c3c084432bfe174cb018dc508d611946e08dbb008e50ec25d84c5097a369c6df812701e641041928da91b6a062cade56039b6608a404b82a92baa4754168960184ee36c2affc443012e40fc6dd84651b8a09e613c847eabfb027c8cf8d532b9a08a496555fb84624382afcc0fb1b4d283e6d88dad1b660a5c13b822b141d57de11e82089eaf114c7ab8dc0a5333f6c6d79315002a36fc6db82a504364a6496fc0131b594a6618d810d03924b8496f873b0f1649327edc0e51b8a0b1c2b4c5eb0847091410440e58cca15a47ed8da72bf236ccafb80fd01ca36bc12285690cca3f6c6d395f91b6657dc07e80e51b5e04bc6df8455013e00546db83db249a1e1c3c28f470f3e108c18983191f3a36d2211c0e702fe063c0c88db51b820b1437c80811b7a118c211944a81cb0aa422a95e90bbe0c6c0fd87370e763d1c3c5929901c957e62b48455002a09346db93151b7e49343c387891e8e3eb4afc80fd2bf636bc15985df063607f400380e4abf757ec1899256abf7039c0c795f4abf3093496755f7813e00546db8569002636b4ae88daf048a) (ReplayFast.packedGroup 6 0xa940728dc3043e03f40928da7063607d439b87691f850ece0728dc3043e4c546df80151b6e0e7c1f385dd054a004c6d695a503920eca205c09f081604bc01f440b857a36bc04f840b072a0cb4ac98bc8881703946df8dc3072a36d418b82230d8a28da072c09f081636e407285651b8a36d42f68db3049a005415e90a9262a36dc6df83db0f3a36bc18b8bc920d2369c260818f236e1c343c592e5249a110cb0d4bc9865a065c09291b517be03d23cec5eb1c9d102e2058daf048a58c2205c40b25a63712205c0131b5a1e74108840b1b6a4d9439b87691e8e09346d9831703e63d546d382f5179236fa7aac40b1b6a065c0928eedab8603d25e4cdb501b604340c7832d069e3bb4073479d881636d40f9809f262a005401f8dbf1b6e03f409295cb1b4e0cb4969831d031e371451583ed1b7a4bd478a45ed9fb636bc7aa8dbf0bda1e7422984471b8241c46de479d802a36dc7ed8daf01ca37142b4879d249a4a643c48da71f5a2f227aac5ed262915960728dc50eea36bc7aa824b049a36b46d9856508be084c6de4f5581ca37141648f570f3a1dd46d79315002a36fc6db924d0f123eb41ca8db3054a4a646d38bc9a0d20c4c7aa43a5874a57b23bac2c50332004c00a8dad1b6e2f2410882451b861dd46dc839f074a36f484bd30f2be637125e4c2c504122f246e185f10bd636e40728dc497930b1410480151b6e004c6d6860d0eea5694117859f1b720f745224775813e0664162808108b636f42308dbb002a36dc21d91a707de311a396d09701cd102e205856483b704bc00a801324b2167cafa8015025e004c92c8dc32b4a36b41178db70142036c1bc872d1b72076c01f84bb04823cec78a832d0876109c5e4472d825e49646e180151b6e114c1cf8bbd07ba36f47e894f5048236ba0edd2591b86004c6d6822f0142076c01f870b04823eb496d8dae85eb0a9c17a8d53011e04241198335204917ce2fe867c85eb0b3404f812f0e62004c01f8dc1239201f436983d11b8a17a42fe825083b7063c013923d01ce48dc6d480fd020a042400080071b56354c3988015032a027c6e08013007e36b410881db0eea1de43968ff725b636bc12282411b8636ccad282a703b209dc6d8943d0886116c37e80971b79076e0848d53020a36ac04f80fd007e08440098dad032a063c06d8379239236cc120824d1b5e0cb46e182b12b4a076c17b83850da60d4c6e2815505ea40a49de849b0be5472616686d31b8a11a481492d30102080412851b789820434073509988d2027c90f82c31b6a020483082b1032a369c6d4831d1e621c2c7d68f55a5c24b7a798d23d09764ef22f6c0131b5a08449b28ff70e9e1cdc7a3824d1b660c5c15880e51b8a17b46d882c31e6201f40ca8197285649046d44f318586027caa78dbd042602022f6c0e51b8a027c0098dad04ee0b3c04b94991b79159604f81990aca36e40728dc5059202022b2c09f243e36c40098dad0aca09346d982ab039208440f991c903ea1ccc7f2825d0c6e4b4c6e2863f1b76005479d8f55093612ec79e85d31b8a07cc2f692a31b4e1c246d4909909ce04bc2934565813e487c6d882ab0332004c6d681c903e600fc98a8015024a36fc6db8da7010246dc18d8215059236cc14b81f51b8a09dc399953b140a1cac1e781d9226e0eb4503440b881636bc12285f1230d102e2308dbb08b636f4233844325a637142058db3002a0934ae5963688170acc0098dad039207cc0148dbb008e37046de821b012e00546db91a7239207d4399873b1fee1e443d28fdf0816159479850818bba17646dc90811b8947261898daf063657fa7f7c21b00ca19be0fb81c925bd11f66e2844b012e174c150807f097657246d38027031e03a46d782bf0bee36c48e487c90cde18fc3698dbb1b82464c269847c81d3063c013831d00063f7c7f78ff7000e07f2001c001000603a265fc045039a4a5caf3925088fb592c6e284bb0ba60114150807709c214fc6d38da9004e0624b278db308fa32fc5558dbd0c6e025c8f8447d8ba614fc6d4964f1b6636fc02282a100ee108423e8f2b1b79593e15082b9057636bc6da81cd063a1c2223ec189004e025c9ab847d0a2a470a384c1fd0e1248f2b25cdc500ee112c22b8dbd2c3f3cac6e054fb8ba636fc15080150042354c6d691a301220fec01986e71f7e587c6d882bf1b5e085ca7d561f9b5a174c12c81cb1b5e0ae41008db3052e09dc1148a049f4b121c6de42d183060614156cda7064a36d2115c0450bfa36e401585eb1b86020c03c807500ee0ab46a980a3013e58746de8dab1b66111c151827704563e9416881870eaa37043d290212b6636fa156c5fd1b7217ac6e1808307d608c401a86e70dda0ab43708db3206f0a8c81b42ad815236f41568447089636e42fe8dc4855b02946d580a91b7a020c03c80750ba60114b258db9233a12ecb2682ad1b6a593c6d384c52c3d593e19280faac9b009441387d31b4e06040c28da91b6a0c948c2564b814a36ac0418079004a01142fe8dc5055e209c3e98da7030e58ec1e741cb83960aac10b81f69f633ec401a56098142354c0528dab015236f404180770306040cb258daf2c1211142238dbb1b72082410794eb04220c4c25d80311f6656eab04c0830142354c0528dab2c9636bc081818300f201dcb048db90412083c10883130062)) (q (ReplayFast.packedGroup 6 0x3d22edc0910bb51626108846f048a090c11f85eb1aa6374c6d685891b720f9496586eb0e4a175403e95bd08d636ac6e085db822e565a2eac2c70cf916262f590288847370c1218db2864f36dc1cf95f2850709041228db32192370a059c35d1b6a17e46d782c50ba602cc6e285d70846370a059c5d30bf236bc0598db3048232b2059c4470506174c2fc8daf01ca36ac04a81830056540c0598db10f42475479b82451b82370c2c382fb87c65102141c5d30bf236bc0728dab012a073c0828183005635340508db32a0602cc6d887a10ea2475477792a1048a00f418f9129064e37146e1864907c6176c2ea869b288222f416b848b0b120bec17f82828bf303946d581050c46174c2ef85dd1b8a370ca188dbb0c8e02846d982a50bf24b82323c465059202040cf8da920f218969718db08c4707240fc85f981661cda2b2c2c501ca36ac0c180150df236dc6e0839f041213142e985648b5f0d746da80e51b5604140c18211045e08541138dc31b5e36cc00a82c524ae36dc7ab8313073e08242e985311b7a1be46e084c50acb4adc0734531a6260c9c18f869b002a36dc1cf82c51eae03946d5943107b236ec1e287871e8e4b421aec0e51b5604140c1802b06320d746de8447012a102c6d784c3042208bc1138dc31b66005415c8db7073e0f6410485d30bd60f146e287870f160ad47a383b32a91130e01580e51b56060c0828447012a102c6d7831906f20efc059878709861c2c7e487790ed61c8cb12834f069a06d40d88db105fe161c2c482bf098e04ec0218073054e0ad46d98dc50482403465685fb2122174c2f5864d1b8636ec1f183a30789131e0b587171dee1db48798385056a4a02261c0e51b56060c01580e701c2131400091911b8201cc0d082a7056a36cc6e280a10a6102ce0728dab012a111c08281831a9a3d1c392876901ce03847e081b503620d3426284c70986002405991910b12055c1ba8dc1257205ac6dd871b28621fe46e185d50b5e0f8c92d440b8632072410a82b103ea0f9e39b8ff71e8e3f7c1d9c00101c10d7618c80e51b5604140c181db1b5e072410a82b103ea406c39b8da91e8e039c25d84c51b82068484a41dbabda0de40e780db03b646841ae83b1848a543a1aec3a701ca0de40e78dc30b9a08bc1ee85b7148a09041ce41db81ca495c1ce40e581ca370c07c87751b6a076c6dc83b3047a0d7400a8db72b4a0f742e8906917720e9618c8da686bb005407c83b303fe076c6dc835d01ca370c11e8dad074a36f46db839f0762369c0cb9096876303e41d9823d1b5a36dc0ed8db9073e03946e183dd2b4a0d741d28dbd03fe1bc46e084530eea36d404f84c507861e0c3bf83b108421b4c241845f1b890ece0728dc306ba4c546df86c503b636e400a80f90026569453d859f195a29fc2eb8dc483b7076c1aec0e51b8608bc96f41db81f203946e1809f03b6065c00a8db706ba36cc12082b920964c5482f84611b7e10ec2138a5886bb039407c81db002a1dd46da83e707660d721f3cdc3054e36dc221846708b611846e08dbd1b7610ec213819307de011c42f9356876703e40cb809f010207fc834435d83b6049496741db81f21dd46da80e51b86369c0ed8dc10e62119c6df83b306320d721d9c0f90e6236fc3ba8db50ec61c0c0cd818f0632043407384bb0b01076e07c87751b6a369c0ed82f58da637120edc0f903b61c2c3b5937d01f21dd46da80e51b8609046d9831905ea36fc1aec10d1f85076e07c87751b6a027c1638469010206546d483191e6103e60728dc31b5e0ecc108835d01f236fc00a87311b820f9c6dc9099002636c46d695a5039a40a49de85d309b23f8c6d387330e56076413b8db30636076a1f3c0f91b7e1cc46e080151b6e0d741d982111b5e03946e1809f0bba0f741cf8453078a1e243c28fad0f3e3f8c6d882c307ce369c0cb9061261e11946de8dbb177a36cc04b8fc687cf36bc1d9821101ca370c2ee80f91b7e00546db83dd073e1cc46e08453078a1e247d687871e8e0c6c0fc8007211503e61ae83b3042236bc0728dc3013e00546db83f30aca36f422f840b1b720e7c07c8db1243e0b0c6da86f120c237046d38453063a3f4207ccdaf01ca370c2058db90bba0d742b28dbd002a36dc1f983b30422027c2fc807b05920af46da8db307ce188c7f18da70e761e2c97284bb01f2410418987351b51188e18e90550e761e2c26092e48bf336bc0e682ab04b2117c98786f120c217e22b2c35d076608446d780e51b86027c3238db908d242646d882ab039a15940409061033617e60cc81951b4e37046da8da90bf212fc18e87090c6e17b62e9867e8acb0d741d982111b5e0b2415e8db51b66025c18b92531e9e4152205c35d08d20ecc072809f0816369c8308013057a0942205c35d01ca370c00a8db707e6102c00995a52052167c08688ec881736bc1ae90991b6211a41d9821101fa0f9c6d9907b057a36a40ca961c86bb00540728dc31b5e37142ec82b3076608446db85651b7e0fcc20582471b661b1431287e51f7e1e3caa881f71fde36d41ae86371ea5159609792a6876736bc04f83b31b8a00fc0728dc30bb20acc09781251b7e369c11186c5063607ec39d87eb002a17646db83f30c46004cad2440b9b5a5694a7143b39b5e027c2058db3262a36fc1d98db9213236c401f83e7839a) (q (ReplayFast.packedGroup 6 0xb5ca808db504ea36c40d1819f034e09b43268da71b52370431b8dbb098a2e0a52cc2a905a910ae085842b1b86090c11f8db31b5a023ca90442b821600bc79892cd006e36ac1f581971b72369c2fe83911b89076e085820314fe354c0ed823b047e36cc6e1808f14b21b9ca9a83fd0855296608581db04760c4c3818d4d2909076e53f8d530216080c189802f1b5a2f246d982431b863cc4373870314b2076a798c031006e0244215c3eb1b7a3c646dc41db94fe042c6d68bc91b66090c6e18d53062600bc3818d4d1b5610ac9668da70dd603c407587691f86076a6a6c197032a369c7e08da8979329fc6a98313005e05fc04780310dce1dcc3818a590aca36d252cc1990346067c6d58a591b4d159604782a720560e1413a82770ac929fe08580e5048252122b2cdb106a64c420edc5251b7d042e08581db1aa635340758075007d076e08581971b56045c08581971b560234017807b00621bac39282070216065c6d581a51b8200bc0bf80f101d6224c2b381b48217076c798810a83b701d453f856503b529fe6a6831301ca36ac7e88dc51b4e00bc0bf87091b66024c154810514fe039c16a86e10e15076e6a68fd11b8a369c03d8bc91b72076c2e98208979301ec25fc5f10411042e6d3802f02fe354c7e58f57011a2f246df84bf02163d1c92a4fd19b4e00bc7f78fd10212354a7e8cda701ca04146d54f579b5606646da819b1b8200bc7f782f49793354c017810317923fbc6e24bc99aa63d4c081802f1e6202340bf8bc9006200048e94bc99f960094017817f011a3cc48248fa11b520ad40cf8db4897f354c0178dbf1fa212fc6e081a1033636a46d5808d1e62412253fc4bb0e1a36e42628dc1034e36d43f2c35d25bd1c3603e83ce805f0844386802f002636b411783b11b851c3607e870d1aa6004c6d6822f044e511c6e1470d9eae08443f2870d1aa6042401747e584223532386c70d0ba6084403a87e50bd617c46e28db903b6159607e803e83b7115400a8db7062603946d58a7f1b7a004c6d6856503b636d253fc455073e02541ec8bc9078a36d43c3819f034e3d1c8c8908b1b811f9606d8dc30e1208d611a8db28e1b084403d82088cff11546e2402f80f6354c80d8dc3005e414433f402fa036370c2f58dc5005e108e6d381a3034a1f92017d01b1b8617ac6e285f11b7211546a98d4d005e37040d3819b14fe36aa017cdb9098a37142e9817f0626039c386878b08460f2c017800500121d4c15a838f1b69406e11c8d529fdf01ec10485eb1b864df46dc8fef2036354c1f5888ea0d306940d3819b1b4e10ac6d5501b9b860054009859f2b4a22627f7cdc300f6081c0758da7203613146e081a7033636ac7f7842aa03701ec10380eb1b4e370c189817f01ce3d1c375901b1aa60fac01b501b80f6081c0758fef8e1252227edc197023636aa7e8cdbf234604640cb8daa9f97045c6d581971f8f04246d34f579b4e065c7aac1171b553d4e22a845708a236e442fcdc12aea36ea211c4c507910e4610884230332067c0d38dab1b5237041c8804302060cd46a94423842236d415a842301ca09046d58db3020a024c18c82d50e9e3f247e08da90da6217a37bc6e70e06431a211cd53021236d42118dab03365702211c1ab0856370c121839c8723067c0d38da91b82010c1c8833588ae09046d982a901260cd491d4391834e370422b819f1b5246440bf807b1aa6023437b82a90722108a798c3131a9b01ec1034a7f9aa629fc33f4bc982fe0ad422a8bbd098a37040d08da92322010c3a94bbda5223f2c02280051b620f2c2e991d494ff10ac6e18d53011a01ec92290511b72174c2f58dc508aa1e76869878e8857354c11c8db506321e746e28d53011a05fc82480311b521b9c0d087031b8256ec25d84c5085636e252ccfd91b51217e0d08dc08fd7354c11b8db5054e02343bf8dad205609d413b8db11dfa3bbc1368db90ba6192c8708dba8f3b354c046879d1b5206843f2d5c11b691e8614882e48f3b02c46da8d530f3a36b4118831920911e760bf8d530efe0c4c813878f804236da3bfc1ab25ce0e721c8c07d00ea354c03282af056a0aa46d88db51b66487c0d1819f034e36ac6d391911b82040c1c88dad046200c4373870310124acc25d962287234b9c1c88e6c8def010c37b477585660894221846708b611846e08dbd1b760ff404890c1214108ae1578dc5054636cc11596088e570a84395876b8ba6083a398c1a301f51cae032872b1b664b9cafd8dac8e57019487146f18e5636d43988db100e20194150860d0152412c82f845f08b236e46e28dbb0bae0e8c3788d530ea253cc10890e08ea30c946d3810920b51bc612094f30de21c22395c2a7056a1caa398c2a3055e1cae6d98dc50152117c825471b87d608942ee92f28e13090415c82091b86004c00a859f002a36dc00995a51b5a369c0728dab048204141178899026629141f783dd1b7a36e42fe8f150bee371426984cf1b820c7cae346f18482005415c8dc3064608240098dad2b4a0c3c2cf822f144a29ec36283491b7e04a444c43b180260ec233fc22d1b59192605290608c8f111c1fe92cb0dde1e9437387810122191c6e285d708fe467481f8dbb08c6159c6e0464780fa0ff496586ef0f4a1b9c3c0846508d636ec6e0943b097a131425d8dbf1b4e20946d58623824e) (ReplayFast.packedGroup 6 0x11a43238db8898f1bac3b487250dce1dcc0c78103218a176c1a7834d036a155c17f84c68fff174c2fe87ff1b713f1612091d529e617ac3844fb9831e009c1368103099e1b9c7f987810e06038400080091e6237149be8db9088e1ffcb1285d31eaf47546d844cf84da00cc1f283fd07f636e46e18dbf262617c426783d29e63112c15a8fde90a300a4022826d04420c5c82a8ff7237e58946e08185031e36ac6d3961110a242346df410b856e042a6a6c21d283d2f262e985df1b5e090c8ea4a7f81ca36ac6df858b105636cc0c3844904da29fc79e92d30ba617f46e18daf07f2216494b4a7f88d236ec53f8daf0bfa0f4253fc047089209b494b8a0f8ba60f42415c469005e1f9615e961c876736bc0e48db924921cec3c587e50766370425e84c52c090ece6d78db90392492439b8f471fee115415980fd005203946d581db1b7a09b440c8dbf025240846d38fdf06360eca40cc26d1b5e36e40e492490e761e9407295b31b551f96ae295ec8f0702a4126803f03b63704017870d1b8a00546db80131b5a0ec46d781c90f0636e482f82bb2b8d1e0e0ed8dc12b963f149248dbf0e7604a43c58da7098a5712386c2bd1ff517beb128db08a7b023408c803286ff36d4157c26d072a36ac0c38fb90bb5097e15c824305ca09d43329313077e118c2fc8dbb207e1e0c7f28791041217bc3868db1055e18fc40e882b04be0d4c1bf813f1b6a36a429e95768e1b118c6dd903f0f161bbc1f2826d05221c346d645f98ba617e49628dae8e5b090c104470d845a00d22fcc02f0bbe371423582bd010110ae01780e51b5650c46dd8463209658746d782bd0bbe37121c8c013044e36b20edc0a31e550666162839c81cf119c0728dab005e473c1e784bb09a613846df8da701ce36bc2fe85f11b8a370c10c81991b7a028ca5381da8333112c0cc4219805e0a84154821883b7370c01780a3002a004ca1e904b0b3e569450741998306009c136858b07f2038c23f40e7a39e03946d580e71b7a06641c88dc30bd2371415995cb03b50e460cc80e71b7a119c0728dab005e03b40ed82a1054a0866b0e8db283b7473c2e98467079e12ec2708da7030603e46da826d2536470c6d8908f1b5106660738dbd01ca36ac23383cf09c2369c0c184bb239e174c038844b1b8a4b4c6e180ed06361cb207cc31d25ba5532076c21925bd039e0728dab08ce0f3c2708da7030612ec8e785d3005e028c0398dc52a5636d418e808101ce0b0c3858db11f5a48e2039c0e51b56369c0c192f480d34b4c6e1402f874a36f403484451b7611246e080ed1b7200bcaba8dbe805f00bc6d783a51b7a01a42248dc1034e36d40d28da7063a066c6d581a1232209b42c58107202901a61d28dbd04da03e46d580691b6a068c6d38105034e37042c3819f232200bcacc8dae80d30e946de826d03b601a407c8dab01da36e40178daf005205fc03e82b100e61c940cc8da7034a37042c381b5072213641e743919fb636fa0ccc02f1b5e0e946de826d056203b46dc80e909761c32034c3a51b7a09b40768db9005e36bc03e804300d236a40ce819f1b4e36d407484bb079d03e61d28dbd04da00bc6d7817f01f2065c0cc8d531b4e4db46da426d8122025413641db8ba603b46648db881db00bc6d781db1b4e068c6da82b1074a36f40cb8dab012a03b46a983e5088e108c2ef83911b89108e110924e872301f403d961a81db00bc6d78029074a36f40ed8da7032e36ac04a8447033a36a4021817f034636d41588fdf1fee1e14076812908460c4c00a80f71b6e12ec1ec90a281db0e946de81db1b4e065c6d581a51b82161c6df839107c212f447580ed18b50e466df81db1fb6369a0edc3a51b7a111c0178daf005205fc0ed8dab012a0e442628dc1034e06846da8da923220ac418e80431fbe1d4c7fb80fd0206354c211c02f1b5e01d4009803f1b5a084496d4391872236d41d28dbd03b636ac2238095234a354c0178daf002636b410a831b0bf10e461d28dbd03b636ac2238095234a1f946a941db874a36f4223802f1b5e03e40ca819b0332354c6d48dc11b6a0244262881882170a4485a402f805e042c6d580e5032e3f1c6a9410b805e042c0d581db1aa609040828da703460e720edc117005f042c53f8703005e36cc12182411b86354c0ed9069085636d46e086eb0e4a0e446d585db1b7a0e9603e8075090d0e460cb83a51a9900be01780938126023c136cdab01ca354a0edca7f0e06076c08581a31792369c6dc839123323712017ca7f0e0600bc3a78ff30856354c211826d1b71108e07282cd17920e72136c10b03b609b42fe8dc50722108a136c07b041d00be0ed802f04da36e48cc82f594b23712136c26d1aa610ac7f9802514fe1c0c0ed810b005e05fc03d8bc91b6a0a9c16782f5047e083c6e185d320d237042298fdf000a416a17acd53059a29fc3b981db021605fc6d682570aca09dc18c8db11b4e3bbc0d285eb05ea3702136ca7f0e06076c085802f00f6039411e8dab1b5a29646e28b831b623bf46dc802b179236d4833827504da192c6dd8047089a50225e4c17f0346067c0d38da723224ac46e04a7f83b6042c01786e70e9610ac6a980e5048208f46d58db31b5a29fc7778db117070a8c13b906494ff00bc0858245048236cc0728dab012629646e2807b0ba617f42fd8db91046)))) (q (q (ReplayFast.packedGroup 6 0x436e6dc90dd1b5e57842ef8dad21b6492a86ec0e51b560aa4223802b04da0a0c950874f0dc21e1484781291b4e060c42386fca11f111c01f801500ee36dc1ec839f0412174c1e242139b7236bc8478dad0392084c6e2924921b73fdcaf2508f854a00ac13684432bc23714232846b1b76370402395cd211e1f4c37380352bbd423e0c381911b56369c07287091aa64374a1d4213854a0b342328dbb08d63704ae6804704da110c01782131aa656f47ee9073830e36aa833cdb308c236ec02384671b8211a46e28093041e082410882ad204a354c0728dab066a54fc6d3502587fa4092156c19103260ab2812c0470552110c7ee44bf9f863704224826d14c236b425f8dc307fa08c401a86e70dde1c0c3d2847f0b0636fc1e984bb09b2369c0c8820f0626590225fc243097d3f0e2338f57230636fc1fd8467004a00bc6d983d709c2369c8d1908f1fe63ed40408fa7208d3ed613682c5057e0b1c6da8db11b8a063c0228f309eaf00bc058904a8e5b045c168808d06260094017872d1b660ae4b148fc51eae37146de8fc11f6a111c22284491b7e36e46dd8dc10bfa134ca754fc1847208b46e18dad0bd629827abc0a9005e110c825472d859a546a263c35321b508366d993270466045c168831301260c946d390250dc208346d880310dce1bac38187251f823fc495e8da8841b024ca8040b1814a36ac08b80a51b5602a46de802d010602c41068eef0422090c6d880311b86582437783fd1b4e1e9441282dfa1863702058c07701621cb46e140b1815236f40528dab05a20c4c5308dad004a020c017823107fa00e437386eb1fe61dcc392876905be369c1928db51f86176c7fa8dbf1b823cc48118dc52c4202c4b128f5685bf020c0548dbd07fa29846d6823100721b9c38180a51b560c4cb048fc11b6236a426391d51b6a0b7c8c04fc7ac8e36c27d3cdb3046e3e9c375876900ee047410783131f853e9e041853d1b5a29846d9811d2a69175603c85d49ddb0b440da453d810614f401a8dab045202946d94e079fe635325e4c09308fd1e5e6d3818f0f2d01ce0398dae8fd7168c2e7477f8e8236cc6e1845f08de52648cf80a31b56354c3bf8daf054a08cc04986e925991fa62e3824e8eff01dc2f5867c8efb4b4c6dc47519f4e354a3a0c45f0e7b02a4243470d864a571a384c02f097612f407a81271b7d11ee7e380931b6609b46de802f005a03e482f8db908f60fac3c586ef2be118860498db3011a0e6c6d540f99aa6024c6d9826d1b7a020c03f82bd05720adc6e28daf1b6217641128fe30e761e2c07c8db90e0a0e8c1cf8dbb099f36dc241c435090503e66a980931b660ae46d78225057a37142ec82b71b623f8c7df86e7057636d40468dab01f212bc07e81271b7e0ffc01b44af805e3bb207ccda7012636cc15c8daf044a0af46e285d9057636d41368dbd00c6042407c84bb1e2911ee017808304da36f40498db30e1a371482f80811b72116438283a31b75109e15c8207064a369c08484271b7208242e9802f073e11ec6e28fc521a60234834447b8ba600bc2f58dc308f605146de447b84da111c3a844278572081c1928da7063e082418985d3005e4df425f85f71b8a370c3848fc51aa6417c08482391b7a09b41fe84cf20921bb43778da90fd21e943a0862108f636fc2d48421095e36dc21384610a821062257c4af07791b8e14f91808af70e8c2288781078a177c6d785d3287612ec015877d008e1b8c6d8881d0c7e14a42bd92c51b651c4e0aa8da88af71cf4017809304ba1f4c6d6819320a2370403f857a8dc70e8c2288781078a177c6d785d3287612ec0158047179247546d995d50422024c6de87d32c9a1b8c6d5470587d64622371c46f233e1df43c0802f031e064c6d38dc12c2211746df943d07d236c4a1d881d0976381a2f9c02f0dda1b84040904b058e36cc6e28093046e29620a2c0a90e19019e0178067057a1c1a033cdab1aa636cc8db8daf238636d403383131b56354c371806f088600bc2c0857f0be612ec29491911b5256ec382870b0e261de4370814520e60d4c6d8826b04ea08cc83340679aa61b8c081806700e21fac3bf8dc31b5a17ac8158eef2c0117ce22192c91b7611342f98db8a38736ac6a991b71b5e110c8e192c91b7611346dc85fd2111470e01784430b0212ec0818067232220247a386eb046600c28dbc06700de01c483146e3858e0b246d786e31b6946d60848038a34b11ac886519788c65632894d5f51b55438e2ef95e9216943060c89062a16b43aca6c83caa147116c6de50999ffe36a284bc2211b5d425618d8daea123039407381071b55423e0499535208f51246e14f4b844a411c7a5507b8bee0f4278ecf1d1b8141e61108d52a0d30e546d5505b805e087c1128db32c3a354a829c545083d17fe01785808bef17dc2ff869aa0371b8452c4fef81ca028c01e8dab1b7a04141f188f28beb17d48cb4fdb85663714017845f20a53f4625d85830b0e36fc6d584d901ca36e46a983e528751dd62ec82b3044a07dc39d87a50ee93f2e01380292c2a369a7e2c44b08aa36f43ffd05f1b7102c6108802f0486370c7e582e3209500260c78ff3004e09b4b128db10dce1e0406d802f0002002405887d305620a9c6d78db31f8a354c3ff91d514c23bbc10882431b5a370c7e583132096131c0528daa9f97) (q (ReplayFast.packedGroup 6 0x36a478d845d259214a48ca8dbb103a36c2073c2cd01ca0e740018dbd059a01cc469802f014657ac10880e51b560b1437c80811b82117c19a8dc4800708440728dab000636bc08d8da70306041407381b11b71039e04980e51b56039c0da87230e4e3f24370950110460b5c52c8db11b6a09d46e28efd230257bc6d440e781ca36ac2c380e71b8106c60018daf01ca36ac08d8da7020a060c11e8dad012608440398dc32192130c6e28db50362161c6e08fef1e6d06c61f18447036a1ca4a20411b81ca36ac0018daf00e6370c108802f06ba046c07982d1064a36d4153882307221d546dc87a5088e0bea08dc35d01ca36ac0018daf047a36b40398dc30126084407e81291b7e0fe4362811b1b7256cc3cf87a30ece1f9c37083510c4e075c16b411b80e6370c6df83f901ca36ac0738dc10892061c53f885910ae041e7d18dc4800701cc6e1821101ca36ac01782a50006369c1ae806b1b7202cc3aa87a50e2236fc1fc9441104a370427080fb1f7a03d2071c4d901e902ce04982d480d70a9422383e30bba51043cf87851fee4272001c2a5012608440398dc301ca36ac0c180031b72111c1f1954a800703946d58183054a00a40498211000601ac6df9033088a112442f406b800603946d58183054a00a40398dc301260fe479390911b81000e0238dbb008636a40228db100d603946d58183054a024c79d8f3d0976174c00180e906263ffc6da40738236369c0398dbd04da02cc108824d048a092c6d98daf1b5a15a418d903925c102ce0598dc50efa03946d5811b1b4e041408d8da701ca36ac0398dbd01c613146e084bb01663714a188dbb08ca17fa071c0e51b56046c6d380731b7a09b40d88db30ad2111c0c180e32c1a35fa071c1b11b6615a408d8da700e636f422380e51b56060c136929101663714a188dbb08ca01140028db107960b0c32585ec816706c46d9856900e636f413680e51b56046c6d38183004e112c1d88db9016636fc08395b30982038a059cdb900e636f40598daf2bd2436a1d8c0731b7a112c0d88db30ad209b40728dab0236369c0c18027020a039c6e085870e2a1c9c38f86e10fa64a840228001043636c480a8daf062653ca0d8c0e51b5601cc6de826d0236369c0c18027014206c46e2844b002600fc0828dad02660ec46dc96311b5e0c6c15983e725c10ec60398dbd0236369c1df80b30b5e0eca0d8c0731b7a03946d5802f105610ac6dc94311b7501ce312860d0efe371408d8da701ca36ac051810503b6370422b80131b5a060c013802f012615a40d88073048a36bc18d92e108163fdc6da95eb1fbd01ce306877f1b8a046c6d380e51b56041478a963100e506c62b480930c1a1dfc6e2811b1b4e03946d5810503b6370422b81831b72131400a92911b6e57141cf8daf079609142e98bbd0626082a08dc60d076212ec0d88dbd00261dfc6d68dc5023636fc09484d924b253d400a8db91b6609146db95d11b5d046e30681b11b7a1dfc6e280a303b6370429880131b5a03946d5802f023616143e4845b0f0636cc11387150e4e1b845c18db10da646546da47c981ca36ac1d881b11b7a076c6e08585023618343bf8dc508ae14c425d8db9002a36dc92687870e4a189438ac093036914c60728dab030e10c60ed8dc083630ec40728dab0362061c6e084e11b7250c438a8dba83630ec401781b11b6600540508531085610c46e28dc109aa118c2708dbf1e664b7a298c3b101ca36ac6dd94311b7213642988dbe886306c46d980151b6e09341ae83b1086213646df963107da290cae58dae8863112400a8db706ba09b41d884bb1b720f641cf83c30f0a1e7c23f442b88ca1f921d8c02f01ea04a46df87c9107236e46de835d07c20ec46e084bd18b50ec601780fb01ea20e46de80e50f9236e46d594311b7610c40d88db3076236bc00a8db7014209b47de842b08c60a0cae5961d054243aa218cdab030e06042188dc090731f240948dbf0c1a1dfc6e280131b5a00541d88f288f9304a46df80fd01ca36ac0738f3b1b82061c2988f151b7918963c18db28a6336ec23781b11b66093400a8db70876469cb19963483630d742b482cd01ca36ac136802f036236e41c880fd01ce06d46e0871f089214c479d80fb1b7647047e5839c8a6303946d580fd036a1c7c2b482cd01de14c43e980291b5e0e741228f9c8a6301140218db11b523ffc1ce43919b5609b401780f509b213846df8dc10236112441d88391f6d06c60d895ec86bb03946d585870b16585c6e041b1888e00ac2b480e504da00bc1ec839f036204a400980f501e636b425d831307861e243c28fad1fbe089c97088432a7e36ba0d8c3d901ca36aca188dbb088e00ac2b4826d1b7e162c08d81b1036a36bc391871f0436578c3e994df1b8a01142e98624836303946d58dbf0b160f641228391148502ce1df87c90252369c0d88785016636cc1c890da8507111c1ec90848167111c00a801324ae36dc6d6831307b20e7c2d780b3078906c63e481291b4e0a0c0728dab286236ec015802f1f6a06c46d9961d0026495c8c38dad0ba60d742988db483631c8c0728dab0252369c0c180fd088e00ac13682a92c163f7c0d885870086055cb0c8dc08f930a0c0728dab286236ec2239259007e00548478db300ee01e46db87890f0a0aa41ec82090f921e7ca2585d32bb1) (ReplayFast.packedGroup 6 0xf946e280e51b5a0a44792867508ca41aa072c21703924b2c0ec872f0dd902ce01485d3005636bc0358dbd005e3cf40408467016611a46e240b39b8236ec22280470006354c01282b3055e571a035c02f0efe37142ef87fe8057174c0148dc304860ae453091d5053a0b92014c0031aa600bc01485d3005601ac6d78f57016636e42eb8dc5028a046a059c2b90006354c25f90a280d700a401785d90bba37146dc82bd20fd00de7d8958a8053000c6a982390052371430680031aa600bc03580371b5e181415980b3209e02046d880f9057601147f18db51fee3efc37380e5007203f42578da72346063c18e8f531e9503960018d5307fe36fc97f8f53237e370201bc06b005237140018d53005e412c22180e51b720fac0cc8dbd08b211743788dbb1b820e8c382878b0dde06c40c0803708f603f407941b18006354c02383eb055a3f74386847a833309b40c040e58886119c23083cd1b8236ec02380031aa60ae4017905f1b7a0ff4136802525961bbc7f987a5104a11fc6d585831b7e14940938da703223cc4afa406b8006354c01780e51b5e3d5c15c806b030236e482f84bf1b7906060018d5321c236ec22c811b8c8e36f2072c0291b8a000c6a9802f056602cc04080f907a236e422a807281670acc0018d53005e01fc221806b00e636e482f846708c236f46e08dbb07fa42843ba818d032607346d48db51b620d8473681c91b5901ce1f5924e80d7000c3108d52805300bc15e8029010100ae0018d53044a08c46d78a611b5900a601781451b7a000c6a984651b7611a46dc903f0f161bbc3c48fad0f0a011c2358dc108860ff413680291b5e3f0401a40298006354c0178225237e1c6c01c8db50626592483440038006174c0598db900e600ac6e14003816636e40398dc301ca36ac0018daf0bba00a403b807901060284051905b1b6636f403582a5088e0f8c1ae928529bd00a60598db900e6370c0018daf0bba00a46e280e51b5600bc0c0811b1b6506066d780b3005237140398dc3005e087c0c0808108be084c6de418180e6370c10f80b31b7217740148dc501ca36ac16182c91b6236d47f18f4f1045046e0a282bd085636f40408dbb04da111c1f1846b074637041e285870f0a1e7cb034003805237140018cac816702cc01490291b8903b6b1d8da6816701cc6e180291b8a20ac6d985d30bfa36bc152821f01661d3c7fb866e816700a46e2882b1b6601cc6e185fd1b5e087c15280b2805301cc6e180030052174c2eb8db90bb258ac6d7402b802a36dc1ee8003002a01cc6e180131b5a56941178a450b3e291a014c0291b7201cc6e18013002a36b41178326805301cc6e1802908b611846de8dbb0056004c00a8db70876469c2cf95a507de3102015c02900e6370c015800301da461c6d7402b800629f42308dbb08b636f400180731b86004c00a95a50876469c2cf8a52805301cc6e18029046a00a40398dc3005e028482580ed1b5d00a601780291b5e00ac6d980658142412a015c0291b5e03946d580651b8200ac6da818503b636f422580031b7a211c4228fa28057000c0728dab058a1be41038dbd05a23f2c225802a80cb000c0728dab005e115c0c386d31b6a0b14040820701463f2c6de802b908e3e8a014c0291b82571c22b80731b8603946d5802f04de36cc15d961c805308640728dab005201bc0c281811b6a1dec6d44029843200a46d980b30e9e3fdc92592de8053086401780a1209e58746d882bb1b6a0c5c7f187370eee1ccc3c8802f0e6a0e146d4835302aa14a429f8dbb08a20e8440f4003800636cc050802904da36f478f8211000636cc1238dad048236bc01780731b8600a41368dbd028a37142ec924b0e6e1ddc031806501420394015904f2c3a36c415d8db5062e1cd41c28da906a605f40a7402b9b7208440018db3048e36b41208daf005e01cc6e1802904da36f40a28dc50bb2492c39d878b08b211746dd8dc1238e205c25d8da7076603d2014c0031b66091c6d682411b5e0724050821100e6370c0728dab005e00acb0e8443005201b47ed82b305620aac6de8dc51b6a36c4415842b08d642046dc8dbb1b820f8c1d18587078a1e1c3c487c71f5a07e418995f90ae614bc84c402980e6370c01780031b6600acb0e8443048236bc10880e51b5600a46e28145105611ac6de8db91b820f8c2ee818729bd00a60398dc3005e000c6d9802b2c3a110c1208daf0052091c6d6821101ca36ac2ec924b1fee046c7ef81871b82117481084671b7a20646df411b9b8636bc2ec8665008e21b46dd84610c0900ae0018db3048236bc10880731b8603946d582a1057a0aec15b8dc51b6a36c42ec81852536112c22b84311b79000e009811b1b8a000c6de80a3005e00ac22d8081059a08440728dad036206646d741b180e6370c150809301ca36ac2ec81c903ee3d447fb82770e9e36c441182c11b69046e03980031b7a028c017802b08b6020416682c711a5039e263814e8057000c6de8db90056028c0398dc3005e17742eb8daf1b8a0b1c7fd402b9b72039c6d380031b7a028c1088073005e046c0158045008e21b46d88dbb08b20204a1e82c30c09046e2298430805703946d5811b1b6a00ac051809328121d2c52c94991b89046e01580a3012603946d5802f2bd641bc6e282a908aa02cc3a6874b0f221f4c0c381811b82))) (q (ReplayFast.packedGroup 6 0x84c6e28037260236c201bc02b1b5e000c6a98029043a0a94223809307ca493c2e995dd1b8a0efc10980371b6a0b240d881b52166369a0dac191213637020d8c02b1b5e011422380031aa60f9401482a5043a024c7ee4037805636bc0e68036830303d46d340378006354c1f28029005636bc152821d006e07d4071cfbf0dce353201bc02b062e36ba015c0031aa600a401582c71b8a00dc6de80e31b7208cc0a2c0030302354a071c02b00fe51240158029006e36f415f8db10542024c0018d531b860ff40a280e31b59060603586ed0dc24a820a2c22904ee52fa01bc02b057e36c41638dc50052024c0018d53006e370c11b81451b5a1cfc81b86370c7e1d3c6dd8ff32a3243646db4145806e370c071c0290006354c015807f0be643643c74037806e36e42f88f18806f00ac15f8db1008a0b146da82c71b8a0a8401480930006354c012845501c600dc6dd95191e2e18dcaeb80210dfa36b43a1825c806f00ac15f8db1058e371431f80e30052024c16680370042541a071c02b058e37141628db5057e36c415080290126000c6a98db707be05140718dbb0af61b9c1198034828b024c0018d53042208fc01a8dad0dda09dca9140e381c6082c0018d531b6e0f7c01582c71b8a115415f8db1008a0b146da82a100521cb46d582330126000c6a98fdd055a575c78e40e380560b1c6e28455057e01fc01480930006354c2e985e70402038c6dd84831b6e0e7c1ef803721bd038e6e28db1059a000c6a984030c7e195c01b8a4907be36dc0108dad052e09dc5084037800608cc6a9402b8052000c6a9802f005636f47e68dbb01c636e4119803681c700ac6de802f20b900de0158dbd2c3e00ac6de80290006354c017803707d60fa43bf8dbf1b8a038c1568187032236ac6d3812701e5038e15480930006354c01290e90e96296201bc02b1b7a00a404980031aa600bc040845f1b8a406cae9402b8052024c16680031aa60094017802b1b8608dc1fe8081088600dc8338db9219237142358465041e37046dd82ad008e038c6d3832526c236d2071c4c528761e2c377806a806f000c6a98dc307fa00a411b8093005e00dc6dc85fd08ce11841e68dc51b8236ec525820301f6038c81240378ba6000c6a98029046e024c8648dc508ca19c46dd903f0f121b84ab082d71b6209d47b1402b8052000c6a9802b1b7200dc2e985eb1b8a0514119800300d6354a0a2c4470006354c1f280930dce1bbc3c087a504f100de104802b1b7200a416690511b5a000c6a9822900d61bb437096030b123712015c0290126000c6a98025005e17c49228fc31b5a3704114844900563714154820f01f20ab46df8f3d1b76011c7ea81451f4100ae017907e8053000c6a98db30052370c01b81811b7a00ac6d782b90be212fa071c1911b4d00ae0018d53044206046de8db30056000c6a9802f01c636b40d88db11fc63efc37381b501020af415d8dc51b6a112c42841b5855601140c08dbd1b6600dc0018d53004a110c233885106fe37020d8c1b1033236ca071c1811b7a36cc01b802b0006354c01780e2836306046de8db3006e00ac0148dc30006354c01782110492090c6d68daf01c7038c3738fbf0396492c6d88dc508d2413a071c0031aa609b401792cb205e0fec07e810901c636fa0c0cdb31e3e00de01b8487006e00bc0c0904f1b6106060c08dbb1b7236f401b802f0362412c6d741b18056000c6a9903f0f123eb41108fe2830336f401b802f209636bc6dc802b030237140d894331b6106c622380031aa60f9413682ab0845066615b87a08303000c6a982b30442000c6a9826d2bb5042e0019078806f00a40158db9006e01fc08582e50006354c1cd8dab072e08b41108db51b5a36bc14892e70e5a36c2085c02b1b72000c6a9810b1b7a09b41f2818108ca36ec81f878b0dde00e41cd8f54830336e40018d53021636f40c08dbb08c63704035839b0dd636ac39285da8303110c6dc802b0006354c0858dbd07ca09b493986dd1b8a49246d780291b86100c12f846c821700a40158037088601fc6e1802f0efe1c1c22c8dc505ca37046dd8275033236bc0c08dad021636c431f87fc833306643738781201a205c3868da68303492c6f6818083330e8c0018d5303320f2c3c38f47201a0c4c156870d2c8506660018d53098a369c38492cd1b55060613a81c903b202ce2d48634806f01fc6e180031aa600bc1088249048636b46d780371b8a492c39d8fbf0f161b9c9668dab00d636f438384591b8236ec40b91c70e12369a035c3e5259500de0018d53005e1dfc2358dbd1b8209b48ce83e52bf20c4c01b402b805601ac6dc402b8ba600ac78c8dbc8057000c6a980291b8602cc108802b1b5e174c1368a0f0886119c23084691b8236ec6e282b3030236dc1e990cf03320fec6df84d92182369a0ccc04704da000c6a9802f25963f743738191031a064c3c08da71b5236d427184df1fa213640aa835f0966491c34d84210b8a0ef20c0c3f1210d01ae014802b1b5e02cc16d806b1b7a000c6a98dc3049236b410883e50bf24b2c6e086e70dd63efc39293650bb644a20a2c0fd01c7038c6d3411bac9236aa07cc3fb0b0642bc96540b3805636bc2e980b321520b946e2807f0bbe03961e88db8816700a40158daf05b201ac6de82750ba6370c0018d530c5e16a40598db90bbe) (q (ReplayFast.packedGroup 6 0x36e40018d531b6600bc01b80f304660c946da82a700e612ec0148083004a1e0406e8dc307d603b47d38dbf2046370422982ad25ed03b601780f300e612ec0018d530ba6080c002889f2046370206ec02f01e60c946da82a7064601cc35f84bb01ba174c2f380050d3613746e040dd8ee6000c6a9802f01e608cc1928db5054e00a40418077004a41446d680dd1b7e408c6e08453055a540c8e08db11b761b4cb138dc481bb000c6a98233062600a408e85d50aca37141688145233e36aa049c02f006e03cc1918073005201e426f907a806f01cc014808300ee000c6a980ef012636e426c84e11b7e081c6e091990422371422b80f9006d024e03980ef01fa36cc014808300ee000c6a980930dce54846d68207042208fcb1e803881271e0403980ef1b6612ec0018d530126370422980dd05520a8c6e2963f1b61037601480770ed6001622987810052020c0018d53004a0f241e583e5000a467c83987d2812701cc25d802900ee000c861919f2b9a083c22385d3079101ce01480830006354c01780fb01ea03f40398db9012636cc11980310dce466c01480790bfd024e0398db9005e03ec07a962101fa0c4c01480830006354c0548dbd07ca024c6da83251b5e088401c86e71f7e4bcc014807900ee177cb0d8dc4812700a40528dab015236f40398db9005e03ec07a962101fa0c4c04180031aa600940c280931b5e0ac485c8dad01ba174c2ef85dd1b8a370c12480ed1b6e11e49a78dbb1fe64b8c2f740ed8b8e18ba06ec0290106000c6a982b121721e746d64093805202946d5818500e636e40018d53015236f41f2802f01f603d407e83130106009405885d321a236eca0b86790dce3fcc6e287731fea3cc2039c02900f20f3a01bd19f027100a60018d53005e00a401b8db901ba36f4083809308ce11a46e08dc5030e06446d58da701da01cc3118dbf07f6160cadf4073820e00dc6dc809308ce37040c880731b4d03b608380371b72024c2338dc10322369c0018d53005e03f408e80f509b236fa049c093006e588a049c0dd1b7a00dc6dc80031aa600a40158daf043a024c01780ed1b6a46546d881810ba63f8c7df86e7036213646df811d211906c60018d53005200ac6d7821d01ba36f401780371b7203b46da91951b6206042e98fe31f7e1b9c0748db7020e369c0c88dc109a653ec0404181806e0392039c0dd1b7a01cc01b8db9005636bc01480031aa613642708dbf1b820fec2c18e070f3e2f22076c107006e36e40c7819301d9041e0838db101ba36f401b8db9005200bc0c083d1232a02041e78db5058611f20c0c0031aa600940148093005636bc15280371b7211846dd821d08ce37048e08fec820f03746de8073006e36e4014802b1b5e0a940018d53043a024c01280452536174c814810681d30fc496540dd80e600dc6dc8029005636bc15280031aa60874049802f08b6037404082c31b6203a494d85d31e3103a606e80371b72116c0178081059203a206ec0371b72116c50780dc827f060c6d540dd81ba36ec6e280371b72116c017818101d246546d8863f005636bc0e6807300520a940018d53043a3f8c3998fe50f2209841a9848508421034294813f0e250606014802b1b5e0a9404980dd1b76000c6a980251b8a43a43a5821d14b103a66da845b005e063c0c98da71b8213842c040dd806e36e479e85d31b8a03746da80371b723cec0398029012600ac6d782a5097603a4ae18da681c7000c08e8d5281bb00dc6dc845b00e6000c6a98029005636bc10e8093005e46546d88f151e7a174c2418fe3197e36dc7df86e71a9a0fd46df84d92aea369c0c88dc080e701cc0c08dbc80e7038c6e08029005636bc15280930006354c10e807301ba1e5c6da844b1e6e37120c0c02f030237142288dbb2c963f320c0c0e31b8200a40158daf054a024c0018d53043a01cc06e87971e6e36d2071c029005636bc15280930006354c10e807301ba1e5c6da802f0892115c2278dbd1b8a36ec1648fcc81bb110c06e8dc108923e9206ec03725fe36e2039c0371b72000c6a98029005636bc10e802f00e603cc07a831309b213846df8dc10892115c2278dbd1b8a36ec3bf8fcd07fe0b0c6d880e320a901ce01b8db90006354c014802b1b5e0874049802f01fa588407d84d909c236fc6e0844908ae113c6de8dc51b761dfc7e683ff2a6a41bc16186e71b6a429c6d84037805e00dc03781b1036a12ec07a962101f500de0158daf006e36f40e48029054a000c6a9821d012600bc92783e91b7e072c039831301ba369c07d80f309aa049c8398dc081bb01cc015909480e7072c01b8dbd0006354c0148093005636bc152821d039201cc3bf8dc5249e0f7c6db81d901ba4d6c6dd84590905037607e802f097603740c041d9805636bc01b8dbd0392000c6a98029043a0a940fd8fbf0dce024c01841cb805636bc01b8dbd039200a415280031aa60874049802f036206d425d80fb01ea0c4c07e92ee8393177c0e441b5839611342298dbb036a37020e5c0371b7a00a40158daf054a000c6a9821d012642d487181c98bba1dfc6e241b5806e36f422e80031aa600bc7e681b507be133a0dac0371b7a00a40158daf054a000c6a9821d01264c346e2877f058617746d880e31fc506c6014802b1b5e000c3a84037877e00a40158daf0006354c10e802f2bba) (ReplayFast.packedGroup 6 0xde0028da70052000c223845508a636f48cf802f9b8a019c6e04025805201dc0018d53042208240128db3046e370c92285eb0cfe36e2012c02900ee00bc0548fc51b7a371422385fd1b71001e10880031aa600841198db7084e36ca000c0031aa600040128daf000e00ce1088233045a36cc6d6800b8042109c6db4007800a369c0018d53021200146d38007027e001c01986ed0dc21b9c3c080051b4e06446e081891b5200040128daf006e002c6d98039063e01146dc80471b5a01ac3718db080d700a40419036808f00a48cf80770006354c0108db707e20a0c1cf85d30786082425d95d5234a3712022c029233e00146d381911b8206246d480031aa63f0c26d85f6807300a400380330dda1b840028da7031236a400080251b5e00dc0058db30106000c6a980391b62591c6d68f9d047e55846e14039838646ea003c001006e001c0144037805201140218db11b5246ec8c0839900a500960018d53000a369c084810b0052020c0128db30dd2042c0148083000600c46a94033805200146d381831b56467c0c88dc10106000c6a980392b9a0fec6dc92ff1b7d00960028da70052020c0018d53014a36ac0c19062801700146d38029014a36ac0c180078106000c6a980251f4100060028da70052020c03c80031aa600946da818f006636cc05480a51b7a36ac08180011b5e0c7485c80071b5900060028da70006354c01480331b6602946d58103001636d40418037104e00c400086f6806f084480640338016011c0028da71b6a063c0018d53004a00a40418fd3001636d40028da70006354c00080331b5a00846db8047006e1b9c3818109218d011e01480770006354c108821d040e36ba01bc0290106000c6a9802f01d200c48cf811a806736d40018d53000a369c08480031aa600040028da7031e00a404183190125002e0028da71b6a063c01480830006354c189800b1b5e00dc00080331b6e00846d680471b7a467c0548dab1b66040c0494047808e36ec01480211b5a010c6d48001062600146d38079000611bc0398db3015600d43738703246e12ec1e78db92116465c6e040358006354c1148029010601e401a95fd00d5024e0708fb32a4101ce0028da70052000c6a980a5016236ac1018103026208b441a4033806e000418980051b4e063c01480830006354c0398db3015202946de8dab07e2040c8e9803280e700dc0218da900020c4c0028da7031e00a40018d53005e01cc8cf8dab0206038480b870b02ae1de40734073862600146d380031aa601cc381810901c101ce0018d530dce08cc0744037862600146d3818f0052020c0018d53004a1f4c7ef871f1f9200dc0028da7031e00a404180031aa600940178dbd233e02a46d58db31fb243546d4962f1fe100de0028da7031e000c6a980371faa36ca035cdb907fa411a01bc0290106000c6a98025000a369c0c78fdf1f920c4c01780a5016236ac10181031fb23ee46d482f32c5a050a003c0370fa63f7c3a986e71fee001c01981fd07ca174c0724037805202a46de80051b4e020c0018d53000203840108f471b6e1bac9a7400b800a07cc19640058052000c6a98005014a36ac08b806b1b5e000c6a9822100d636bc0058fbf006e0c4c82a8db100520014170904d00d636bc01b831300161dcc0148005014a36ac1a983871b6a0614a06406b80e600dc077831300161dcc0148005014a36ac0018d5301620c9419182d1040636d40358353070a0ad46e285fd0bea17ac7e08db909a254a4447406b8006354c0148005014a36ac01b83251b6a1cb46d882e1209900de01b806b1b5d00de01780f3005200140528073000600dc0058781005200140528dab015236f403984bb0106000c6a983e5088e4714a1d83c91b8a36ec2e992e31b620aac5c8818705bd01ae01780f3005201dc10380290006354c00280b10ba602a46de80a500e612ec108919d006f04e426c8db8801700a400280a51b5602a46de80730106000c6a9802f0dce002c6d780371b7e13646dc83e500d64034b248211007101ae0148005015236f40528dab00e600dc6df84d51b82161c0058daf0e3e020c0018d53022e3bb201bc0290006354c00286e7014a36ac0548dbd01060fec08c853d269e1e3c6d6400b8dce000c6a98221005200140528dab015236f403980830006354c0058dbf09b236e41f281170071002e1fd81190071001603980051b7213646df8db3006e36bc0018d53043a00a4041806b07f636f48cf800b1b561c9408c925480d701cc0028db909c2370426c8dbf0006354c6d980371b5e00a40418e070e461e7c0058dbd0892160c23f400b80e600146dc84e11b8213646df8db30006354c01480a71b5604640c385850e2900166d980371b5e0a940018d53043a01cc25d806b0dce1e047df8005012607240fb800b078d024e03984bb00d61b9c3c080051b6600dc6d782a50006354c014821d1f7e00bc6de80ab088e0f0c00581f506261bfa002c06b0dce36cc01b8daf054a01cc25d80031aa60f941f48dbd1b7e072426a80051b8101ae0018d531b6600dc6d7821d00e612ec014808300d6370426a8dbf07d2038c01c406b854a000c6a9821d0052114c035818701b901ae01480830006354c85a81c900d636f201bcdb30052020c0018d530466024c6dc80370dce00c408b80dd9b5601ac8cf40378126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafca1e86bd04120b8c1ce81c302a107260d0941a836306c40dac03f0d7e44e427482f3034205520d8cf17000204ec201831303623c8c20c95310ff6110c47488f511d620dc47389110a9633d4a8f8def239606bc76d8d9d1c5e061415a8091295d06c678b8437004200fc2598001080646842e581b1036a0cc435e94eb0ff623bc47688e911ea23ac472860f1ee106d6179839b02fa054a0d8c32d04ae0e740ca81810d7a0cc40c9c2f302a9060e57f81830cc6064c0c4c1892a4e24120c9c923119624341b9803683131424480418391ee23ec28488fe830347548bb8154828b051470d81091ad9051608b81051ac904fe1a388c880030cb400082f302aa054c03a807d032a0e7412184870c6a4ce420c41139e9a160201fc6910d320cc2000c03f00024e14196803504860e74083c19502a100d68ea917702a5000601f8157000244e4198832d0d2218cc1088243047e09141ce816f02e214942bc84b317fe35744888d9d1bc643b40264001807e18ac0ab819d2082055425d86bf1a4245dc15f91d520a208441218245073a05bc0e18171274a02044de84430b4648b434d85cf17fe149c26e84df0772120401a92e3000236046ea8e911d2a041c749400182260a9c00041139bae3aa46c28ea5020e3a9a000c13f1bc637746ed80011bae35540c9809707ca044c5c8413fa076396c6b88e591cae041e1f28424806b00d474f8e651bce557c7584035806a377474a8e5b055240ea01ac0351b023a6c6ff8e8b1d22374c0c98113056a247201ac09705524a843a78ff31caa04fc81d9057006900fe35e8331033a041c0aa803f2709041e35e8331065e179c8529040807f45dc35e8331033a410419785e7245a17ac25d85f1040a080c2e9814b0d3618d426e8107073a070c0b8803f010205149988f62828b149c5ff864f08b204fc0a2815f9dbe3aa43698eda828b057c0c086d31d4a051474541819d9a051474d415f9d3e3b440a2c233233904fe6ce8da10da6361208dcd6b07e2364208cd3972465041e8bb86bd0736041c03c82e1015226f499c810b8832193a083c2e5033201647809286820716942d1862a81f306540e340ed9ac63582074c4990d4e452425b84f1074e5682073c2eb0cb20dd40eb835b04b64bf40af830681cb125cab240e38a3644aa06ec3770cc64f9a058c3770cc6012c2ae93e881271994a1140738922243a038c25b05da0dec1b7835680df0dbc59e406d891a0ebc2ac84a680d727cc09840698c32170a033c1a70b01014e1338654808f105432a4045985a156c2ab8ce0807353fca778ce0806f1a84478403398a61b52017c6970d1e0cba014c1e128c900966ae810d023a3562005cc79235e322a004c93312724f9449740078cea19f42328654800b104c86b400380120c4c0198daf000a369c000802900064b9c6d6822b1b620b8ca79400380120c4c0198daf005e00146d380031aa6001c6d58103000201c401480831b6602ac15482a3004a37146d88db90efe3bbc395860d0ba617ec6dd90d30c9a573a004c02f000a369c0018d53000e36ac08180010052020c0048db301560aa415182a7004a37146d88db51b721dfc1f59535006e1b9c83b8da8801300cc6d78001000a369c01480031aa600246da80391b6208ac6d6823b001500e60048db5005e00146d380031aa6001c6d581030052020c01b90491b51002601480a91b7a00bc0028da70006354c0038dab02060004038806d01060ad46e280310dce00249414037a376014c8c04033800e000415882ab1b6a36c40198da902fa46ea019c0051b4e0c6c014802f0006354c0038dab0206020c824402f8006354c84b80010006354c0178db5054e0ad46d98fc11b8900be00180331aa5001e00080290006354c0528db3054a0a9c6d78db5005e08a40038dac805f000401480a51b660a9c6da82a31b620aa46e282a51b5e01c403680051b4e000c6a980251b7200bc3739645097613148d28dc0805f00a48cf80031aa602946d980251b720f940028da7010646d2012c001054e36d41518db1055237141528daf00e201b40028da70052020c03c80031aa617f41eb8109097600c4b2286e6800300146d380290106000c6a9800100de00940178045233d00960338db30006354c10e80251b5d00be000800300ce00a4055802f1b7636ac01b8db9000a369c6a980391b5e011c37387031f7e3cec79e84bb0ba61e6c404402f800a369c0018451089e00ba023cdab000a369c0018d53020600a40418030807300146d380031aa6040c0338db3008e000401b8db90052020c03b80691b5a49148cc8dc31b8a3d4c01c8dbf0e9e0ffc83a4069800a369c0018d530206019c6d98029010654847e386ed0dc2019c6d98047000200dc6dc802901063bf417a402580ce36cc00080031aa600941694067800201bc0028da70052020c0018d53015236f4022c0452c71011e00080371b7201bc0028da70052020c03c80770006354c18980471b5e019c2258dc500d602946d581030e72416c034406b80020c4c0238daf00ce11246e0846f006e36e403780051b4e00a404180031aa636cc055821d0fee1ce426991a280cf00146d380290006354c6de919f015236ac4028db2808f00a40018d53008a36f48cf80a9041a36aa022c0371b72000c6a98449089637046e285fd1f8500e6014808314b1) (ReplayFast.packedGroup 6 0x15a67af8865222d12fe25f8f348acb14342848ac88a7b14f4722858329d114fe18d8e248a7b1614a74453786da255a29ac49b09d114ce0158885017e2322298c07b00ea0b9225dc4bb19ea31dc27f88f48a5f33d448c8c650a2a340a295c6930d2e180a287c43d003610e227ac6610cbe2b72273c6110b2e550a271c3cf0c151386ab286952241137e332842689bb18cc87d44db8d5e158c36c44d58d3e514a268c76f0f7a0d643458efa817702ec40644cf8aa2319a263c0cd01c5131628492948427158c10944c384b255ea260cc210cbe30d225fd1cf251112be33990d6842704f42a88212810b00fc162835c8063021401840bb8f524a5205cc4af2b0202ec05c8b70895f243444380bf1195121661985571345120e1db8b428013002449c447f8aaa15744f74433a7722e820b1d5410f9a1a841d484730a0e081c2c98163086511f62a9897888af126c22b854288f73ff42af93d688f3300432c8c06852f090c991829688af126c8af90cd09cd0b1e777820f058e508a22ac4ad0f6209da229c7b1060d114626a90cd22bd113e5ca93ad1a8911369da89f4888f4ccc1b683751341111659685131645110e34b86932646551c3014437a66e25e499b8371167910c61bd900088570dec7c042d58cbe0b52187c4f5061d109e3589428884b1534885442387c656c2206c6a929990f0e1b983c28817113493d43eb852653121f4c51b2ab9041e0b7810687cf06740aa43d78d4237421e5c6a124050f2624d917a878f1a748fd43c58d46545a1e1c66125f90ece2a98c8c87630cf457443a38a9a476a1d0cc590ace319a1c8c0d9003e4562157c26b055e01fc28783d086ff14fc79c435f87ba56da1aec69125d5046e08d8d6b07d20f841ed8d888237046c1ae83f507da363a1aeceb307f6361a08dc11b1d690b462cb860f09ee0b421adc555075e1424ab743578a2608943e687cf0fae203c9cd9220866b163498f8532865f4f5487f43278ace459a18ec56706f63faa168c2d124d9057680c815d2295066e2459345007d044e0cd8112861f154c40842fb8d42442217ac66b0d8d0bbe2a8813d0a550b7e24791e7154e14d216bc5a122410b562ac944485a71a7c30885970cbe3d04aa142d1a72616ea164c6bd2b45046e08d8ec685830b749f142bf84c23bbc1b242bb817e4eea15bc1d722e10ace2de91f504ed0ac66a486671a950abe138826b0b4a01fc1e84187830e061441442ada2f6105c67c42ab86ee012c2ae8f07051d0a8e34f86a118a10a862d282728507195432782c30cf909e62d0947284ef0bac1b6830684df155ca5c426d866235dc1994261858a083a12fc00f026109760b2858e849b155c4ad4247870e0bcc88f424581de024211ec2ed100508ee24d9116824304841ce42398cc2075c3eb8759293e16f211bc0470d2a449211ac6a30aa6142c05e82350d46154c05e875a8283199c0a042358d164422118c63927ed08be0178602839b096c879406d89e601b20e5c1cd039508aea928c5507563252112c5552915088e24c821f882a4b5a10cc51308e215ac7ad42178fd6006490a42139f1220b43b787bd17ea0d62106c37706e22afa103c6a122a507f60a781530342150a0fcc1f914a6293c0fc83a9148907e665c8a4e824b049419641f7803a00640bd41f5838a3e4a0edc1ff071a2fba0ecc501078250947c541cd844635ba005c00b039a186430a8d3e839b231c6a241cb9ade088410a8d7480d301a430c94868393175c26441b584ce0a720d8c65923c5064624b91aa831f0ebc9604189876e12da0c1c2ef216d0606068830e81230074046c0130269022e7b183368083156c4d5402b805602ec05e89808057274c05c8b6e804f118c8d9400993fe02e45d04001865a00240468181004a000415c824104121af419882f30326054c0ca818e800302340048181004a0244000832d007e0e742598195013e064c0a881550662055c0b891770d7a072415f943d23aa53aca2895f70886084469380271b8e3884711955f1c39009e080802b0082009c7088e031c16384c6ff819101164d820c0c0910a4902b6652865f1a4502460469139036a02440c9408d80120044046816f01da034c293408d802200240a88153032a0bcc05680ec806b538468d4009801204ec201832d007e00d40a8815300fa0654179839d22720cc448886bd14c242dc00b892101b2007c258841909e211042379355125100d60048011065a055c0b78173073a0ae4069801f006a082435e8331032601d403e8b43083100d6964832d040600d48f98f22806b084401f913b122214846938d9d1d5a43147234009811a00d40c78009032a064c89c4035865a06041ce8241006a1af48ad815283030654ab3400980020234488813b08060cb401f91a11f06063c0ca81c302e2064c19886bd030209040ff823d01020a7c2e5892102aa00340c48413096602dc0c180090a6d063e007817c811b0234048818880131efc4078008831306240aa409180fa0654048815303130bcc056d1390a49024601f817d1f7612dc293408d807e06c425a81b500020c4c0e489110122072c0bf8195011a0624495890d09e62462046cd9d1c5e3b047088ee51c8e02b404690268123110c232845908c21fec69388371b3a38bc7568ee71c223b6c056818f056a02443a941cb865a055417991770662)) (q (ReplayFast.packedGroup 6 0x14ba18ac0410c390b56020808906da2d52044c6ff0083322c62a938b062a315416a8041011230643538c7d136a156c5df82ed054616b42d58c6309160cd438d821f0ed50cd61bd881b1fd61db423d431598aa010416a80892716306463e8c5523f220343b786a70e762efc7fe9555027609644da8c472a8208dc3b542d581120a8c60c82d518aa17e45df83350fee0d0c47981c1018e05dc09d8ffd0ee21b442a98c7485ab0c5460c804101120a8c63e8c55177e1a9c8fc873b06f6203462388290ede157c7fe9555027609643a9854481130b5464580890bf230641b78acf066b03442c1408980823064044831589e22ffc0e080c7062205f40bb80131925022663e8c5523f21a9c1b786cf0d9a1cec5df837b1052157c5678c470e9231d2020cc8b011201041518315066a30645df8c550d4e0bb43a18c6b091e4e2c2d5474386f631a43f3900b18dd0cd618a8089066a4e2c62a433585462efc3568c1905da47e41bd880d0ede544c3f38c550a5a31aa18ac08905ab30641b889b4811302242fc8c19177e0dec16a833518ae31b43ff848f0a9a0dbc56888170b060c5441643358d660bb41518c55066a31f43ee8c6a866b0dbc1a18acf184a23ca044cc8b01120b541518bbf06820d0c19a91f9101a1dbc3a18c0f11ca3ff40e080c72a291d0e8fc880d0ede1ab460c82ed06f63ff409d852d11d207043a1452d905247e440687a90a9a4afc29685b1078d0cd66288c69148a23b42a68c250fee0f1a044c2d501122f0460d8c6d06f60dbc5688817101220b216ac4f117fe070406387fc81132efc35683410d8e203440588151dee1f44402833506de0b54408808885ab281451f879b05aa070406391751479205e9158c769013315c2478c7f0d9e1b343d487bd228e4a541d3880901bd20465df837b066b1ef436786cd181e304c8a382d5091e0e9c6068c150ac60cd2044c36f0d9e1b344088c4d158e451c16e81dd22aa0222408c8112456313a408c7a9252a02d42c1922b1591202605a8732900b305c5dc8c6906f648ac63747e7a78631a2020c0410fce269a3ffc2a318ae31fc5e08c6d05da1acc3eec48f0fb91ff60bb83e702651fde3ad8c7c8fcf156c2a88c4c8fcb19c43efc67301011f762a685aa8fa719c4921846121ad1e1e3c3872d16691f2606481c102fa05dc00783e702611f1e54f8a888f6307fc16547a58a4a45223d1c259008d1e860eb82768f3f0b8c16d80808f3b0d24479479b8f360d0c1a0888e8f37233c1a58a2a867f0cfc5e04797874e3d0a3c7c5510aba30f23bac54f1349033e0678f82883f107c2ae8557187d107e4d6855513490426a34841e820304240808d5e8e371c6c3ba8c408dfb1bf40bd478ba29212e436e801b0df91e266cf81091c611e1e1b6837315611e162a58f5c8f0733240794781802a094a3bfcc7109fa317a0c8c69503211df6128961d04a5138e34a84e28ef70dd41bb8a888ef3026c0304777a0820cc23bac65f188d1dae32c8c868eb7198456742d1875e0b423aac1d7056516d60a785468b5b1aac24682ed0eaa16ae2d685ab0b6a0f2a3aac6ab091a4044363880d0f5208f42d8926c8ea708dc2458c870b3208f23a8cf9716951d36a848b508e97165493f474980be203488087d7228e122c34383a70a8616f493e8411039e1cf414f4743818e05da0c7c687031d0d6e2ac83af06b61a0434187dd25811cee16a932a8e730de49ff473586920cf446746ff8dfe2e8a399c05f26f205ec2018dde8e5f169490340418a9a0102396c36f06da2a22395c36d27891ca602f829c8e4f02a49e44725867a2d2a38fc60b1e46193a38dc65f18f91c56133947d00a51c4e1db92148e23006c00b84b68e1b006c00c87ea8e134f4c4d943618e120d84892470b88d640c2384c415008e194c2d2909a8e0f445c98586950e0b105402391bb0a8d037e62b80df18fd1c0e28d91488a5f0cf45a744bb897614ba049c25901251bfe19e8b348dfb44c40be439f873e501237cc39b02611bde24682fa8de307ac67142df86f24f7a0dbc6b306f645a20d9c5530ac60b7a031c1b700c606ca06ac0d5096d1bbe29484188ddb035425c435b8cbe0d6a2d6c5ad229d1ba62a682de86330c6418b8e1e8a7f14fc73746e7a4fe1a5488b46e3845235f2370c1c316ed1b7600f8bcc8dab1f543ef876d0e921d8407346d38932054233fc96706ea2a6218ec6b9063919e61b7837112d119be1618ad88cd7219c18844238846366c9fd8ec88c9b159c244464b872a04c2303c6970d26181c9c486008c8f2bc42808ac88587193c32a82c304d519067ba8699019e190425b4423a35a108c6c94641819e18e6010831084bf461412f462f876a4aaa2f9c3750be5189e91391570c81189653994a48c472d54310c33d177d18765a9833d1771181693c8d4a8ad72dcc2b58b7e8bff112c7d145fb951a0db455945f98c3a22dc63e861f14f1162e725858b1dc117de69e938b19bd0f761ee95ae8beb3b0c76783d91db917ce15d80bf08a514ee29d953081ff377470580ff1c8517be27b850914d112be2d184af050517b600e801f0b9d179e029846521f9176e0f094650b464e7a2eacb8f04ee30ca2e2c37106da260a2d7c01504ad162669885671a0d161e29294708b0b0d245ca458383ba0c422bdd36b1a7115ce23f89c30aae32ba2b5c56f16e9) (q (ReplayFast.packedGroup 6 0x22de1d48cb4913f0d0c49748878bf221b42d680cf008218643028c011626339461a91fd1a6121b606788658a5a1864067849490bf0d1c5a9464ba9f2272c2a68afa8413475410443bf803234720dcc1b902f90ae62d093f884db0efc4b9855716d1094634b826c845f31d430f8a7483930bdc1b9867e81c315547f38426819f038406783bb0572033c0f3860d0ba1038606782b90c960384128822f0391211e30a8ace85f322d433188fc845f033c30680e12156094417c8615045e3bcc1d386a718ea318c2a9856724da3db43d385d7106f3bdc21342f9845e3bcc1d386a71a1a34d44238567106d0946067860d0572168c11791aa81c30d2417b82b901c20db41ba885104a2242c61389d3070e0b74a2e425181c2094411782f70572033c3068ef310a20784ab485d10b2a0e9c17c861518ea318c643936f060245ca17cc6cf0d4e343424682f90795038612880e1039333a430a8c5481c308bc779825110be185435382b9019e0c4c63a8c63190e03840e4865d0cb626d45678c4700be4dca42fc22f1de61a9c15c80cf062618346868d35108e159c07087ad03c217441d388379906329c1f18f6c84a30ae4067860d0d7a080ca619261231a482c2348081057a183410181e704a11e765cc861516a908be06782b9045e192e41b864b0c2a51845aa464ba8c22e62117c2b9019e192c41b822f0c2a1e7242cc9350cba22d242bc85719be155464a48578aa62b4a428c37306da19fc0068abc8c97033c15c81e70c1a0ae406785cb01de468430685d10076007c3258256906f079ca3242b9906e185a104c20905720a62426c3471731211e67485531a69211653a855314c9210e509865d15011eb66a3865d162d185e3d68a4b0c2e320a3d6c61f0c2a29f22f7c5ef0f5920ee2d091ec86470c8c09a47df8fbe29922fbc5130bed20e60f685ca906f033c306928b0b4244b241ad18d2931056e6f18e3702b6391a3c7c38f0f1d209e34b8826905702d410348278d1e09b2412c60d284118be066862e81cb146c072482386ea02fc17d481f8a2e13f448941c98ace07221c8c391229120761bc9122903341041964817a5b2118cab848118ab233620a4c1bb0292485a404c49b19ed201613586528fbb1f741b9836d14051ffe0988015096d1ff6a548c728fef126c2bb8b808fcf24441a4856a8fbf154c2ac8a508fbb28641b78a00810f01d4043408b85e60e1c9f69177270a022a264c4990d350d7e9c8882c81c3154c2b3869d103620847f592051dee1ecc3d78185084e54f4246926d0926132426580e11e920d7a3d6ca5b09fa297a3c7c0eb06591dde34c832309dd1dd607a83308ed703341db84b88d8316040d085488c470bcc3bb836685370a6400c829a8a5701640be447d952a2e72226c0d102f910ceaab84b2877f156c23e40cf801617e406786c10c321874219879d040618340ed8f8f17de1a5c29592f100760e3c31183cd231a0202117c3491265033e00586c10c3217e406788f30c3a0d2421940cf8d8218643538c750bf2080c63186bd0d3a18341df8c550eea1134067843306ea510c60c822f0eb61dac16e85a50c461f4ca448603007a1f7a3bac60d18ea318c10183bf18aa06440648475038209f2117c5670aae1af4a2b8feb105a0de411784268ea70bcc1c3938727d90efe246856709fa1af41df8697005e0ccc1bc80db0f590efe35386bd22f2180c1df86650992401c94042ab8cc60aaa3a4c2e3073916162c2892e8d8334c436087491f0e24bc30e834b14f11d265ca8749068e29e23a4c00b172a1b0434e86a70e920d244974749972a510c61a82eb04061af430681c10e9231f4683875319ca03240c8884c8ea7123418788330d1a109c2ca9008845f1994117474981de03143a1c03b02611c962aa855319211b063608a79068e1d4a360c7430e49072636086c5017e12348b787a71dee1ecc0e492808e87510c00547258bf2002c69889f50aae30d41b887250d3a18343a18749125e0d243a9c18317291d2601d85f88e87080c6a095a704a60b3416e81cf162652d47d54725801617e42d2861d172a0d24497803b0c47183435e82032b4e180c16d82e30ce2188c1c7808088a7123405f84530951188e3068255065a0b8c07580808c3b078c85b4569874e15a22d5c9cd0ab627a2296c61d177e16ac02085f90b5a14b230ec61d0c451c6ea7b833d1769187630e87f70d4e01045df8acf068623cc3208f7f18aa26d42ad83772716404237fc78f0eea26aa30ec041177e0cf41a08b55260e292a2d5c041177216ac2fc833d16a616b617887c08b572ee43538041067a0d041a18b53148a23b4178931b0c8245843fb8acb18a226bc2ad83772b0a4042268c37106f648ac2b1813d09a220b2109c371042514be1d1914d02b24a5223dc65927510e861b7933c866b0e842b1856f18b50c5602f81788083010464542a386f63bdc3b68f810abe0a8ca8942d58ac649ba151c13b25b101060208622847b0cf45aa4041977e01043209594846f0b74044d4cb27490106645804101121c945d8408981120b540208315177e0cd429682a308f60dec35391f90e7620a4406855f0ede3ff4aaa813b04b21514245823d0b320cf45a4823717390cd60208bbf062a0cd4296c33d08650cd602082d501122efc18a833508f70cf4a7b433586f60bb435382a30a5a) (ReplayFast.packedGroup 6 0x50ba4cfc55322010abe98882ae8c2b14a475c41d98c2a076206ec55d01b90f5e1d483d6855b126c1564965a2d63862047c08f205515962b28cd0905707bc41544958c5212522b2cac30aca144c572429792020a5a28cc52715cd0a5e2d68519052e28f2221c44306ee0dbc4cf444395760dc44b24297a60e0b742c181dd052e110a341d4070d06480253fc6290b3d146628c81dd1e8a29fa54ec0572af10f7e7628ed307be368a53fc51903ba29fc2c182dd052f005c0088297049d205eab8841b00fa053c40b4a7f88861466ad485189343157c77c451992da060c54e86a7039a16b429685190d8e20343b78a7f0aae24044d089fb132601c44b34a9da96a16b429686a7039a1a74808881b0a261db453f4a9597f2155c4c94a7f961a34e45fc8071186129ce5fc855317b9296e490854b1251274666e855713a1262e4c5855b0a9a26324c5cbd30aa2262a527d45b149d296606b8a5583c60c42529ce87210639fa527ccd319b928ae1a08a2a94930dbc1b98b44914b0db41a488a490a300344284733874e1cca523c6cf27d5290e521899d06ee2ae2521c36f06e2258a428c851147f2d141b78a98947b28f44d0836f12cd28f61b88377157901ae0e0806a94732e2c2a98b6c94574efc59847f18fe2129a50cca2b06862862515ca350696236a50cc3411139285e248856f05dd068e9a881a3026d25b60f191bc8c2f185c4a9836f12d9283e50785530ab627aa507ccdb0aae273a501c9ef13f313f44ed49f3817e54f227bc50909ee2dd24f4c375132527362ab89cb93260cf44c049ad935a274c2ab8cde833b0ba45d64173833a05cc0984281829a272c2a386990501272e0a685489367083c12a494d929a28440258a54935f1a0c35686a917b22f2ca2c8bfc90231aa44d747258e4a204465445ab8b560cf44b8493d927a0dd41b9893a927b24f41bb8a00833f067c0a749a5934a0dbc1b68a84934b2a741b98b2093132d645b4855916b923c64788bc70ab22f52480c1e3105523c62aa85531785211e34c8ae69057034418845ab8b56155c2ae8bc6904b23c45ea855713151dee2ab85551285185e1bb8371150d16ae4c48555131d14364e685ab19b108be480916314bd073630681cd0ef6002c37881cd0a1a26943bd800b0c2e20941179594904b143448e89b51056211c28681cd0ef62094623850d0ef60734005861703ca18347ca89cb0d2e315477f89b2904b002c4128616905714340e6877b13d2002a286c1cd00161dec30686f1039a18543bd800b0c2e14340678c03045e0d0c499450d8c2a073430b800b0ef614344e58ce88a1b18540e68b1713f21dec00586170f5a209465d855d06ee079428683a9105520960f2882493d3033c3068bbb068247dc52349af8d561ab45f349ab8a9e155468b479d80b20a7a3bdc1cd0f3a26ac0e6879d039a1854067833d180508f63329558839b07343bd80cf0a5a08f44e586410f3508f60e6823d039a26960678bbe921f04ec0b5489f913e2b0432d8acc913f19743318c448c3f2b042a78ac6892b16848dc41cd8c3e033c3068495039a00a4ab5890e845f07945f241cd8c1a12543bd85a123721a740e6800d045e0fcc1fc8513161a227c657422f839a003430684950ef616848dc861f0d3a269432089cb045e227452b8a13135e253c0d68dcc934b033c46a81cd001a183424a877b0b4246e42b980cf2a5a1dec06781c90b221a7441087d113d20cf454c8b61130211cc11292130ace158c1d38b7b134a2e124f4caad179e264c23982252426159c2b183a717d22fcc4d2c51b22b1146628c8513125107360e684950ef6187c06789a5139628d41a1889c9397035c89a49a5839a033c46ac8d5067a2e7a46ac8d51661073630684950ef616848dc869d039a0fcc28083f90a2634045868caf1eee227e90989ee839b1dec320860d092a1dec2d091b9019e073412fcf77019207040be825f02ed07362c8869d039215cc3fa881b0f9a1db444f81cd17f1227e34e881b0eda0cf4446cb9d153201c45a241cd980e2ab45988993179e2eb40e68225027604f42af92d917e5125630c80cf18021dec44f86410929222e957928f1b0e0fbc6c7486d90da0cf41a1888a90db285c1a4888c907715dc0a747c7a7ee20b23bdc86d0ef600a4306956b297a26ac067861f2a091dee3bd8c5510da1dec30f8a650c1a26943bd80cf17ba0cf45b7477b819e20ec5df87c710da1dec0f28341149526ce2ac8377271620aa41dc83b001a1f1c436861f019e1dec0f28a75142628d454091fd147120ee41d89ad8ab6154c4f7483b8c1a21b43e382f70c3e20ec778928a9077187c3e3886d135a20ec0f289af929e0ddc50949ad8a1a21b430681ef0b3e0e9c415c82b062126960f2928a8f8f1b143e3491d990e197456747c78ef621b42d080cf123a1f1c4d289ab173a2c8c0068b8d23fa2cd24d5c0cf0c41269606781cf0c1a17241d389a516a924763bd886d03ce24724d2c9a5067a1a2c6038aad13261974411c55b1045256619e8b608ef720ec436467f8ef625641b9896e839319fc0e489a786ee26024d2c33d0be6264a48ec0cf0c3e243e51a833d297924062ad85531291114e1ba845291e3156ca1348ef86ee0dcc4b648ed8c321252443c00f04ad21b6443886d0c1a17e4221c1dd260e0c2c22194d091a7033c463c6190a59)))) (q (q (ReplayFast.packedGroup 6 0x9544d982610a4512ee2f5824e886b13e4494433f9e7646c488c41998f3629343cd88f50f360cfa076c0ed033224620cfc19f09750666010843501da035c0cc452397a60e72281d36f190d13e623988fc886b03b4114c6410a49067e67a850283333c2c25a40ed81da10d444540ed833e03b40cc8229086a2e0c12b87eb0c5508a60cf80ed033210d41858f450622095c12786930be217ac00b93a50e5d067e076819f03320b7416d8435216e2e0c1858f450fd61a5c82684f90452083c315825284530b6c1718523008208a408d44f99e764ef432b443583c603b2190c52d11e908a61d287411f9a435a0cfc96d01d9056e0ad8d7b07ea39c20adc3fb07da35e2076cbc501d9043e6618cf1165e34f2076c15b01da043c85b94e70a46066487d85f904523d145c18a1700823b0c44883ad1131056e07681990c6a2e0c3f5410fa37a03b65f380ec800f001c32840f79e7617a488c40ed83de03b2052c0a523fd03b65e480ed29ce14742fc8d9f142e227411982211d3a39fc0c192e681db03b428e81bd003a13e2076cbc9033214745c880f729ce03b408786f10b4642ac190839d033e3d9483594231e76006cad68465008e10d4033815a86432f240cc85a31cda424c83582e51e7602a43fd88f2821f14745c880f701da2f24a7385f91b3e3924190839d1d3a0de40cf82331c72225c4498891021e4592190c2f71cda060c9738321044239fa28fc42300810ff67618ebb07fa362a10ec51f24d635c410e8e528a3f39ac3718e4c82b724443fd815b10f1086e10d8d7c89f33e0c41a421b9ce60fc473b41dd83ba086c1108d8083bb35f41198e6a83470b749ed41998332222c00981998346066427c81dd0a3e24d20eec1dd170606648a886e4834725b40d146e594a6352a0eec1a303ca294c0ee94b5039e18340cc89d11a86344c6778b9f1911068e0cc851d034613e450c88830dc908a66cf8e63221e08a48068e9c91072f1c5ec46e5942e24dc44189151212226c2ad848d0d560d04372911311b12f1e0cc81a309f214745e48935926a28660e68d4a926b24d450bc0f70f110f565d3839c834746f41ea851d0306068c0de801d106b03ec09a43d583d246f21cfc371142d06665e28199178e539c29181cd14320e7c14b80f70f1218e4a73852311e63b0c6cf8d1f07e20f5476e439f978e20d40cc94e7039a148c50c8bed216e2e0c731859f1d86082c33a83d31cfe443c7748ecf1a3e0e7a5f6c1ef106b06645e394e7039a148c50c8835216e14b45c18bcb9b3e3b0c5e58d1e906b20d45f3c2f129c92f2e1f88f151db920d60cc8a19178e539c29181cd030600842968d9f1d86347c1f88edd106a2e9c5d28cc4943306645298a1903ca2f2c89a4bd98622007c9434a1983322f1c0c18a1897a701dc5e94ba7974e0e947cf848697a701ec0e34bc7a37a004c5e991bc8347068c5e3839c97a72e4428e81bd030603ec0484b918a3a007409c4a538c560a5c31a419997a6066418590b71e8a0c4434b8a530a4603dc00f80110b9a2e42529c19923790c867188e7f0636294a0cccbc5033224e407b8523003a009207bc18301ed06660f781e317a617e419081bd038a004c77a851d1b3e066474e8233150506662fc8395033243d40a78c9f18710c860098320977b3bd428e82b10cea3ba2190c5f917a62f641ce8ef50a3a01141908d9f1d3a02d41198a67149a2ef453d4bd997a617e40c192e71dea14746cf8e7f04422a0a5eac45b0e792f4e5ec8311003e45445ec831117a6004400f90b701ee148c7a28b91808224e40768f4d17222f525e9c96d17a52f660f18bd297ab0f3c08d4bd38c6a2f241888bcb803e45425e4c1ef0c692f1e298935086430c34190813086a30d448ee8bc69117004418844239116108a31cc01f0c712f1e6e9803120ae000a48cc0d70621140e281851509f62462281c92b0a06340a5e2c0111787004c1884035a9c200d25dec3ad27c248a25ddc9191a0606b44ee4bab84b62bb25d4c473198500d6680856f00692e9e03f8fce974b119c1e74ba3a9ca0c2a5cfc3ad27fa4d225c8cf4d270107ae93181eb1707007c1884b818d42201c3ed83ad0b761a1c8a74b77a71617dc62a4b758776034c8a249bb993215444dd499b96ea266a4d5c9ab1942152c65549df8aaa153c2ae89de96eb0ed400c8d2a897b166c333944f097a17825b9cb7312ee15344b94b738ab615445b34a5194a215744a449eb93d6154468b4b659292154453741d98d5607625acd155004249f25a5c6ab09fa40424c7c98f0aa22fb25a4c0cd13352d0e2d086290b912cb65e29370935f26bc8084b23974e2ea45d5835b174927b65938b2d06b62c924e8c9d10aa6156c4f643058da21dc4692418f831e0c124cfc48d133d1cce94a92bf016a1cca58bcd190a592b760f58adc95d3146c85f4add86161a5ca0c4ad98a26140467e4ad3951a154c54944f789ee2d9427e8b6883b3166c0ec4acd8932341496c49d993b215446794ac98aae156c4824ac38aa2246a55dd2870ba12ace2398b60954b43c40108f0e954700a40f08ab28a672a8c94a8aa4805714cc015890a95731974acf4ab385320a7c553ceef299512fe2d084be953f1a8c9d547778d261dda1adc50906b508e61b9823886af18641ab478589fa1e12477c36f11dd0c861908730860b1a8c1824a3d8d46) (q (ReplayFast.packedGroup 6 0x12ec12b42978cbe330a129c253052e339a157d1a90c090a5e1d483ad196d094e1d583ad192d09266158e8115f108a62a9887a8443165c100421b9a6e159c687420d91fa197c497420b875a3902100c69f279907e61e890291e7a01fc40241ef8bd619420f5d45f05f5079669d85671a25078e0f18b1f06ee27fa0f1cd4b279e3512019c92d0065069e13580068333118432b41839a5a15120bac417219d056e1d78cf082470e6c0bc410189ea2c4c3318cb481e70e2c97440af815e22d2076c007296903563308d4481a3314c77540c7963e352c61c8d3d181647f467840af8cc224ba020cbc50306010441580ae808302bc06880af0082070406393b317c9010617886930d3202bc07680f302021464020863901aa116c2439381013a1132068c0d1061904060808634823b0dbc182410d916e3392080c901015d03ce55280ae81af158c21240af830602ba065c679041a268a057c0d70cd602bc0798f3d1e32032c1888639003210ea079c0af01e6035c33580ed079a04041888f7d061a1a6434b863903c607bc0f480190c6a010408e83cd08760fe429384d909a604c40de944d038a414c3f282af0ca1040606b80f30cd6040400e80ed079a3d14086811da7020f52080c01d04ae17c412740f381ae19ac5ea80f306223df431c81e303de18d402083f90332149a079c66b01ae0404065c01d01da0c2c34c8693019603ca080c0d70cd603b41e6873d02020074086cf450c722aec06586350245040606b80ed079a0b6c17182dd0102005c3e080ed0b5a02bcad4804101ae19ac34b863904d610ec4b6852707f217a48c9857708ad035e33580d7015e03b40808633021a008400e81ef03d23df418680410d321a4c2118519023a03b45d3815b073a48d49c0415b81da2e9c790821b073904761fe873c821b19ac076831106161a6408641018cd62e8c07686990d2625b428c40d78cd6035ca72866b0202035c5e48606821f1ab496a41018cd6078c06bc0ed0d760472057c183015e035c16d810103c6043c31c91510c5503ce29391cf07a203cc274410d8d260432087c20f04a5040606b80af0902040452c810f03c616b4188801f14fe032c091c3ff0081043e52c82db0b5a0b7424082490c5217949698311077a0104065826b0a4e194414b810e8203035c2d680af0902040409195a9077a147a091c0ed0d76092408ec31106161a64086c0cb0a31040652c80d7815e035c0ad8101062204340918310821b07bc0864101815e056c06b801d020104361de811c820318cc18581010d2e172c086415b81ae02bc07686bb02b60c4418692e70d2e07e40ba86030c0e0af42348199026a192409c419981da136437c417597920c420adc01d02ea056c00f859e82b703b435d80af061640340ba80d701963d14240852717fe007c0f588470fd6005c1fe904d25a6106c0cc815b034e08541108d70834f0c8476f8ddd1d063b5c31f894c82eb035c0578635021a0074080d00d0395035e057810101ae0c440ba812383d2048a0bac0d702020c440f784ec82470ff41e84101815e190480680ed0ba6035c188830d0b9a181c0f78f7d090217e40208639226e13643728101086a383c73d92ed1b3502be24082f70cd626e40578211024605d41888f7d061a44d42c181cf00821a5c1de800b0c56006421183f504aa13e479e919901fa19bc32781a706a20ac46d241a7935e1a9c2214175890205d418481e5077a18ac4d98255058a0afc1ce80411e5a0fe20bac24f0196069a091c0af0cd62954240801d01da16b435d830b04ae093c34c8629040217c41de80410a46046c1ce8527024605d427740af8cd60fec18880af0c66082c14381ef021902be1fd830d1efa0c4433580ed03f207bc34b84810c6a17e41de8041021a181c1fa83f7050e0f3426c84d329e617f40988651289a006420d8229015e0fc41198e8e815f36346af8d691b2a355c0578da284533a641198d9a83f3149c5ff81ef0451043624085f9077a07e408683211d7d0fee06583fa8a473cb483684ea87f703b4335852717fe007c114801d250e0fea0d3c2610a46083a0bac1a702e919ae06b80ed092e19aa2e6c31101da125c31a85c7096d13b6010811c8437086c18686990d26403a10dd06d1e5a13b20adc15b0435035606a83ff8a4e0fe2114c63504510cbe269832e81ab125c06a43fd80fe01e417243fb8b9a167c1fe43f987f60fdc1ff83f307f23622372c6e51acd08a624083bd045118c620c8282823b18c4240842302391bc62d295aa87f70fdc1fac3fb07ea0fb46cd43fb9b1a0fec75f46ed879a11b230ec6330b950ff634a868f097e1e0c57340f380fa03ca1c9c65914f10c8653a847314ad08a61fb811c821b14b452640ed81da03445e1810c82eb42dc7a28392821b0434114851c821b18e4086882b01d9043607686ed07fa043477a83f703060472086c0ed074a04347c381c126a1043607686ed1dea0ff43788d1f074a120423783211f0603d4086861d0bf1043677a81571b3e38c4a97810d1c9223d447288eb11ce05d44cf91f886433bd4296832118ca31dc5e08c57091a154c2b3925c8de3120479d845b087e015424343fd8c6a240407643f787fa0fdc1f783f11b3d0fde6cb83f71db9110e2218bfb14851b9671683f11c4d04762968c8a821b1e2408e810d1acd1b8e135865489f3) (ReplayFast.packedGroup 6 0x25c0559093014a0b9404d8f00815701ac87d8041012e18cc35e87eb074e168c42380ab016e111417983870d36517424581188157025c3f581dd0a4e007c0e080aa83bb025c03590fb0b460104319854102921fac4238015003e02ac0e187e528464c4410e87df0be21f741e340ab84fa1faa04bc7eb0b4643ec0358041108e007c38684dd0d7a12040558541012e424c1728397209a01d4a11814f0cca17ac5eb89a10a8902ae2d1844505e64fb434d8f0302a1025e35e85a30fd643ec2a080970a3a149c24d9489029e0b0c2a280152aea02ac39781c50fc9025e87d85a30a821fac31b83cf002a02ac5e9826b284609ec2f58e0903ba37fc7058df71bfa025c39f40aba90a0e740558f650fca508a1e7d0fb0b46150435e87eb291220ac0e280150fca04d4327872f01de105c1e7482b8fd6005409c45418d7a0bcc1c393ed25f21a6c2f585410c9d1b8e35f8c8f2271167650c83470be104fe09f889c888b168c319882b0ce219cc20c86e280d701ac020899f135d0d0616e8aa2821f01649d2406b911601044238341021e2234222800d134a1674035488d821e2ed44458341001a010408789a511e2167442383c6821f222c1a08041108e0d0c19e810f14d21ab4363880d0ede0cf4006888c821f0d04020888b001a0cf454b8847021d233e5118a1f0fba4b52222c44517660d247bb86690a26233a1a0c911068101ae5988349078e2cb424c806b0cd21554468434186822ed442380410682195c47886a714aa26941e34a55908e010444583410cae23c459886c7101a1ea41e38a5506020dcc2994a6991663ddc4a0d4d711890d06488894100820cf41a08a2728ca0b1c47549418082222c19e86ad0fd60e9c42389410d8e295452c406b81923ddc79f82f100d529361dd8a4c94bb1b742e74a43948615542a58ad494b320343d48a3091d751942d187eb034e0b6c4754a558fd6052c36e4a53874e29fa528ca19170a4c845b04a4d81a64e3a521cafb15ae3dec9904a3f80b24a7a51ac809242205d4156932d04ca0a62518d50d16dd043e51f810e945f2da45ae8b510752441a515c37b245501be0378a9294332a643318b60942f28bc5934941808253da45bc94312820ea445b4a09808226be51589ae92ef2a441bb8976930b0dd41b6898492ab0dd41b989548e571cac59a49dd8036005c9c7488b8082222c4ee8a09068e2cc2504c88b146a2776020833d0682289a4ddd3631462288a4d9c341164926be51a833d144d222e445899fa74a0b0401482dd154d266e5b792951709043e5b78b8d021e2cc248ac91512f126464c8837506e6256a4c8ca8d06ee25ca445c88b12db25340208959867a25224a6cbf90a262efa4a4cb8d10eb144c5aa487390ea0dd41b9887290eb22841bb8874928f19fc2898945922a25841b98978922b0ddc48a4919973a0dd448c46ff9376140437f488b9116164402088470ae624d60e483c6923352ac5ce491586ea2a4a445c04112221c6c02087eb122226e41d388470d3a47e440687a903921fd437286571116198c4ac491187761faa480c14f030523ae00a824e91cf3d94826839c916722cc28994ce8b6b105493f8053050611ac03e85b480a3014401848e5803606d245bc947257e251244dcc470a2632ba44ccb0d0a262b3a448c41524fe0a0c22f850e91172a6415d8966910733a466683c118a921ee00d929e90f3197c3308aa0908f183487d81cc906b13fc4c8482ba8464464135807f083120664ee8c2b09a22faa3fdcb0d0aa62baa3e0ca0d0aa6281a17ac6ab05e90e4e1c98a808f37146c89b4185830a3cc23c4c5a52b351e0e20980808ef714743198e9c8e832824a9e8a0685a329e41688a568dcb32543318aea809b367c0268de48c0b181453c46b79862308461a835b184d19e64a58949128a0d6c4a1466f94ba4b54537466b880641aa32bcaad0cc62f3a320c77b14a118e634a864e85a3299453582d114f9181e32f8bce815b02b4a2b46058cbe295a301c60317d61ad460246038d6e1ae468745fda282266a2facd131a7613cc67745f19426198c52b45058a0a145c27e88928a0b29a428288968bcb152c4a345e18c1a42ac0e645cd89762c7a2e0c9fd0aae34ea2d6cd4b0cb235122cfc9ff0aae34f22c1c9690aae2c3a291c56515da2e0458a430d8a0e081a129c3c10619037e12980de8a3f1a7c83e4519834e01fc31844f983fe069a1ebccc319e2322c1eb8d3c82b7056c66144f59042201c3d787db0b821a1c2cb84ab19d513be3088d3689db13fc7c844e9963a135458a44d38832195225dc6631985118600b81b488b734c432f8cae886b10d447944578d8e20343eb85c317f645c4640440d87821032226c81906cd110e1548fae88771a04100441b88d60a0a1ffc66115590ff61a886610a122baa1fdcc350cc22af21fcc8af0aae21ca1fbc69f23c90fd691a841505050fc62af86650dcd0fb62ac945887c73cf4814864e87c3035458f43dd8cc626fa1edd2d908310f5627890bf033d0d463308b0c855f0abc2e14311a79210fa186c5970bc245b42de43098612154c2bd430b99de2eac6144309a6d233b2182c2971a890bee4038207229e1f6c90c42f1801e04bc0be42bf8236092c15f42c5ab0a560c99742bf858a51fc15f8ebf07c23ada162c5f507ba3aec1f18eb4857f0fb41ed8ec8857b))) (q (ReplayFast.packedGroup 6 0x22c03580ff004a023c16e8abb002a0eec0ee408f811613c407f802500d60f545ff8ef503ba45fc1cb8bee804b03fc045802500d6023c16e8abb003600540af86172526393c319838704f5023e04584f1011e04b467a8497021d04b6012808b0082251c04780ff09e201ac25f82e305b604b4240867523a2090c40b8579064202043c780eb037a090409b432187a610742364243859a45dc12c857306421a7412144bf804a022c020808f01fe13c40358531097e146645983471496144c53a44bf81de174425f948281ff023c07f808b09e20f5625883bb07a912c606481c12afa4dea07fc08f0a32023c04584f101fe04960ca8cf4821f0eec25840ff811e022c278802500d60104a44894701fe0c842e8857d066e120433a80970af204941bc839d083a071408781ff01020f4c23640978932025a311c499120117461f4822727aa55c22bec52b011d0c865858513113d03fea4482f327da0c84369918e811f2ddc045c08b01fe174404780ff011600940358041108e1a742c8800d0afa2dd4096885123f2203440787ef0fea1a944d58c1d16b6199c2cd91eb148504b635e812c8bd7034c37e457d801a2dd43e485eb0036034c952857c8bd714c40068155024503fe047802501fe17ac51f45f1838204e22f5c08f00d6009404580ff09020bcc1c393ed028e1024996841d0be2168435e928b256a4be437185eb0dd917c616e82090c6609ee01785ca825b18a410185f1057103fe096808f811e09ec07f86178b424d0207fc27b011e16842e7808b00360a7400a82d904ea01ac35e80250626007c13982f3070e4fb43048527073603fc31190a5270918261cd81388be31af4314820329860b6c93083cd0cf5023e045808f04f6174616e852a889b0bcc1c389bd088a1a3c916444585e60e1c8bb8f63089909ee0208025108e15cc2c88934811f022c012806b011e0b7416c84450c660a7472785cb04e61a3ca56408f9372010404784dd004a211c2c883c6827304e49338130811f022c012806b123e45da045c08b0f3a01ac047833715760eec13d457d81a61e2a13dc08f0c12023c0128591011601ac0208847001a09c419b857d0382006c293827b043a0f1c3ee834b068e228210ec21d0fbd15f600d8f008a7703140be408b811e1684045829f0036173a045c06b011e0cdc55d83bb00d6023c02080250b42022c26e8591108e14de4dc83c689bb185c47783750a6d0cde314954481171af4179838722ee4fb40458f63214a1bcc19b408f89ba2934047452b87762aea26ec08f09ba14664ee829e89bb01ac01283210082211c2c884358ae60f8a190c387137a10d435f832085e325c41a38640844f125c28d86bf01de4fd20cac4970865023e047879d011e04b60128041108e164434e91f9101a214442b87f481f304b417840998692286a047c02500d603e428e822704ea0a6414f800f09021114127867526460e1c9f6839d003602640ca81c707a603f408d85031d3e3ac46d08e65054e023a222c01b1575089e07c89b9004a01ac0208847044e16441f1832185e60e1c8bb8f63089a043e087824e844f03e428e802500d6211c21a84810c661dec2e88e631dba006c1388227064209ec5024435870e26f4347861c81f3009403580f9086a0a6414f9323001e093c43d8aba886b01ac0128847008203e42c889b907c7111c1e343cf81de005409a40f985e60e1c9f69305053e447c1ce809901f10cae127828baa1604c2012c7eb07760092121c8070e8e226444d828b0096280a0b4c9df0dfd04962b980351fd1043e092839c812f25940c140258b4601ac04b946507c600942788bff1dea03bcaad8d27093600fc29d929d223100963f5809700d651942d190fb004a05a4318807d021e0b74121851900360bcc1c38d2103823c02087c097004a043c3f5809728ca01ac01285a302d2055c2408211074e0104423851900360e1ca2e852723f229641a484351d2a3aa46ee955f1cb505a6087840928ca168c27c88ea804b1fac04b946521f601ac0208847003e0cac012801504860b742d19093034e0bcc1c393ed214a1134196813b0a3a1a9c09c86490d8e06ac20b880b22323bdc332816913de109c4ed416993720724363880d0e3240440b486e5017e2862195d4650fd60cac2d186310a3201f404d40258fd6025c012832b80364e92012c7eb002a025c03587eb0b4651941e7851d0082007c4dc83a7108e093c0ff832b0d4e069c9f69041004a21cc17c9010865726e409a832306561a6c353848b0d8e20343d484a70dca264480843cfa14a0bcc00d93a5002a13e4127421d868e26220eec4f117fe3bd40d2c1c12991025e04b87eb00d600540afc4f117fe3bd400f955282334c445eb40a5a2ee4fb48ea93850659026e0a893ec812f1fac04b80a501360e6c00f852a815706eca4240a580d643ec02080970fd600541d385a3108e007c472809b00360a74052815307364d746e48139246647e44068a590f520d1c45b40a585c2006c00f863304ea0e9c05280ab0a3a149c07786f88157424c2408633062602ac08c8f4d0afa4184012832d086a17ac0af4119937203fc866923323f220543d784a709164b5c2a28417034a020207fc4811ab610d407f8e2a814b0e3c05291948157424c09c8135037a1924052c7e5082e193a04dc7eb00360a7a04bc7eb0b46) (q (ReplayFast.packedGroup 6 0x7243fa46c58d9e1b345a7921b16cd1adeaac8241241d0d8620a80530e2a1a541b0464192ee0dd44bb837312bd05b64c2816c8c0b27a4598447f931e155c23f45e596ca155c2f2457d8afa152c2a889ee8afb346c2ab89e48abb15742a5855112c1157657d855712bd139e586855712cd13164c08b85171a1344aac922b09ce2d1223fc54b13190a8e4e48981170a2dbc5c68509098a158c1d181590b1d08365a282a3291d01a62d48041041a01a419e8bce875f1b54946420d841a01a64638068833b0bac0ce406988fe157432f8089039e1a740348375067a526c7a18201100213c41d383af07561a247b48307016a12e45d840698a5a02240e78069171911fe04481cf08fe0cf44f78069130d11fe04481cf12f225bc034c6a70cbe0eac2898068883f100c12c865486af02fc05dc0bb23f10226012808906ae107c85b847f0a0a28941ba894a8a0b0d1c5ca4357811211fc20f90b706ae14141a38b608a0b28741ba894286af107c85b80890a0a0d1c1a5857d0c0a0e1c179813f223e2dec2b3835716a9181620f847f216e111a2bfc97306e22ce22bec347216e2e32282c41f08fe02242828375129d141685b8a2689830d1c45e447f8112009420f90b707bb10b4178845b07ba0d1c0678949078d0f7606783dd078d116e53a8347171910b63fe83470c0910a637e8347067a28b220fc08914110f762898a4a8443157c5af416d96420dc44b540ad8d522e62044c089019e00940208864811302240208025015a10a45ca40ad804a022465a8025011202b40b68221004a116c2898c7c82db0f7416e80ad004a0224a35816d078e47e4719880b274a4b1c007842d0406093a1eec0ad0d4e0094044946b02024044110c92509e20094044946b02da08845a5851318ba14b488883e90406119c3c794710afd088601280891a6102b6012841f004a02240b68041015a2494110851309fa2d4c62e833d23a22ee2110c925171231bc19e850117ee474467d40ad804a0224a35816d078e47e433183dd102a2c1c3e88acb18c208940d685630ace22c457e8af30a3651c2044c0ad0d8a11fc05684c10a26088416e8025011214b2260c22105ba141426080ad02da0cf42788c7517f21404a4486e51a01141623f84c104420b7433480898406022223fc221004a107e31581a2844302b402089470982009405684f102da0d24282851309fa11fc47181011582107c35b81d70442310a23fc0ad0a0a13f428984c1004a13c40b6847f0afa190435bc1010d3a14b410194430f1e1adc56286e5a8e2089a35bc8010fb2075c93b8201074e1a1c8ac82271352316419a82ef182119062be802502021a7423f88010fb202b428284c10a260094080862b0dca018444c81d70dda45c44d8457d815a05b4092c4f102491416657802502021a7423f88010fb213044f78505004a040405684f102da2c3434e81d724ee0aac05883a707560b3412c91590a5a52248bb8c67044e30541cf8c5a8a0b0d24457956d24ed13060568041129102b605684c10e0e0732260c0ad09820dd44f789c306ea47e440a87d110261e3440687950fae10044da44c180822d848fc880d015a01043838504841b01045b040ad815a186406780250a59063e0eb949a815b15cc8fc880d0ede063c0b680250d3a0f1c32f81011c66270c16e92c70532130412c834921e615f4106813b027a52240568499098e060a2c9c34911f5063e0208971008219041e3416d804a063c0b68537019e010419e88ed177114de0208b9482db063c01282c5031e009429b816d08530dd44fa416d8a6e063c4dc8025078e0404719845b274a0b74963804905321adc12c91f9101a205438c876f0f521f447b58379073a06ac2c98429192205b44df4429885227d415d8ce48a6f063c02080251729063e01288d316ee209c020802510560b7429b837523f2270c406818f13a514de0128041105614dc0128e330cbe116c96391f9192a270c610880d017e1d643d493530b7209da415c9b9020224d2413c04127720104271470780821c1a3fec64117291f7e3f28650856f24cc15b88b48f17583ca48477b80221cfe00a914487bb0f744b14707839251ec22346ff946650fa37ec9b314391be6547837712e91bce02088d48ba317444bd46ed83ae012c6e746e5807a0b8c12b46e3a65221b41a588b88da7198432f886310f112fe36784be80df3dec03744759eee11d2352c54d18f5058e2ac81628c1f183c51e469b8b42209a177c37105dd1856210861482e705c40b9467b90a20722229c55b08a50d861b08706895f01fc25743278d620c9a29ec55f0a79138e2718b608c83197c5b0463186ea0db449f41b580b206d20c7c559031d118613388e508c2451430b869727a2446a30bc0530bce10620c7c65f0fae063a2e8c37506da26722bec6cd0c0e555426045058fae2e745548b5489cf0de4332938c89c72e341ad8b6e885b3bdc366845b098230041518c011456348a207cac5156201cc56344018cbe139c2aa8513044a11cc1d58aa90ac6159c216840f0801063e1d7818e897f264490d867e88db144c11243d587764562190c465278d09f603c918d09c509ee06d82f48487031413e42418cca500a0eeccff0ff9057e8ac9145019a1492096ca8d24da2a3a087c8c1068e141207fc34b1175023e9618bee80d7164426e87f4804b) (ReplayFast.packedGroup 6 0xa1c16c8a6105220a543c7917726f6053c1b8839717ae00bc0c18007072634ac1d385c30faa1f6c77b87e110261b1c459877f03ba0d1c25e8a6a850f0a1c1eec1c1077d0a1e36283dd0026033c05981cf0d4e1b1c40687d710163bdc40a87d106e2115c1d385a9050e0f7c8b895870725115e2df85c30b2e1b2c32f43df8d4e1b1c40a87d110163bdc40687d70b520f4c0e7828722e20e4c1118579006a0f7c6d18ea10466292a143c65f0536057c8ea82870bc90f7636281cf06e213c43b543718d4e033c2d4842d05e20f742b9845706e2561c318c3470c611b1605982dd03be00ec12b461981de3e3c1ae9495239e556a12ec7a90d3e283c400861904b9197e69a86c51a1915ce2b98089039e226c459877f0cbe165c100837514051dfe56c877e8047077c011486584122fba431c441087e104c39e45eb80b217aa011c03b0045209e33285e91ff24e547cd40b3904e02ca09fc13f06960d24513452f8f521ef43e8852f14610f8e1c983e2845f08bc1a3826c87270e4c1a393168a5f0d1c29746799372073c06785a9085a1314a4d84e3068e0dd433c48278b52209a275c1f510c613aa1f4c1db01de146c1f481f510c70f34040485180be077c9d2482fa8863c4c4124827900618aa412c39d2b725242401c2030f07077c11b473b8d7a1694ab9869908651c6e3f287888e33077c02e93a4886f007409c443583be2a720b4c5a91c6610d404481cf116605a40ee93cf086e0dd44fc470b83be0222369c499019a0622011c05d019a0edc011422984da0d24564822910fd186617f861889431ea43ac87d70d3e16fc9c182fd0942200a362c5672002546c2c7425d97162de45b6897d0ace09748b74371819e1b1c40687d722e24cd45fd897d06e22e74ac38b408c331ea43eb91710b7a4cd43438375060212a44e745ef803e5472299c01f22e9106e20d864e8a5b50dc5b44281a24e1a541404429a86e50b45b4415d808202de0ae80b6855b017c9d282651a3902de46a80b700d20ab41adc05926f50ab615684e3055a1c6c19e86a717ba1cec5e742ad816e01a40e089af00be05e416e852d0bdd02de46a806904be1c6c05b420d9002528410040b7885201a4385835b03821b4c30c820d073a0b6c17182ad016e47e41e3880d0a66138a106c70b041a01a40e083790e321c2c36980b723f20f1c406880b1dee14cc4f687a9145e48ac362461980d2031430c4719818a4992299c3010a6508368fc820d101910a6034870b001a0834406871b23f10836271833d04190d6e4dd882506b610a230cc1c10c3205da27bc1c109ed11e62d284788e1701a438581c111a91c4ea16848888bf117c21c470b91aa13dc0344707901248d43cf45338f520cf411c85328ce7034ca8e4619a30a47ba132c1c30376017c16e93a5241a0994040841300424de2303c01f1a5517be16e839c8a5b3ffc90644798fca11e227bc0c52a3912fe33886730fca439425f8154898b17bc1a384f6897f01540be801f242911fe2098b2888f3194432794550f050a0620a927f2616052c140870a87ff2cf459c81b31675084e5848b28841b181c34f85a911e22c8c1b687f482db2cf42008b3680d301a40aec6190b5214b2034c04100d225641ff406982da0ffc19e8b9d00d2523c109820d0d4e47e41e395a1101a20541d387bd0fa223545c68981170a2ba40ae8b7a87ff2534034847f097e084e0b685a90cb22e7419e847882db0104106806902da0cf410983ff09e2065445943ff867a523c8fc83c710163bdc26281c8842705b419e80690cc22a64262882f101e25248fc416d80d21a7c109894d08fe05b44d74213929a084c1ff8713135d084e8fc88150fa201a45fc83ff135e2fcc4c98bad229a0b74a8d821282db0f1c413871302d908361068a088a5f29945388a750a5e253a106c71900821c6c03489c9041a01048fc880d10161ef477b87130e0e0cf437283c70c8225144c8848f0d6e1a5c523471385ba077c96347078d3e0ffc413420d80821c6c034804123f208344058ef70e0e0cf42624707a3f220343de8069175a2fe45f98bdd1326181609e83a2841b47e440680690d4e1374106833d16e61b94808420d89ba0ffc4c5933480d301044d780410c0a0cf44a4820d008216a4034809d0c0a0cf45ce80e9262e1a9c34f91f92b42203440583a711aa26045c68ab91dee456457484e702562dec16e946320011816034820d013a253430286cf10c5027624c91170e0e3cac04e8712904b285c19e958e841b083438cc719067a01045ce86a70b522c5c5b74719904a2edc302c5a908f2010425fc6a70c0a4042106c069041a0104428833d04da1c64a0e836186c21a9c8fc9011097e2032428c069041a0d8434f882507fe2edc413c0410d4e47e4808880d12aa25144b5959f150908362d4804110a20cf4413931710ca25241f186cf04192196020826d29ee0f8a413c069082a55c40348851067a01045a2941d104d2146020816d10a22534431c5a908f21a9c54a901090a301a4111804102da21445988993033a2f745db80bf23f220343ac87a9060e16e415d4851904a2ed41e3420d8d4e47e4808820d101520ae93b84a50471209e1bd83f19f360fc441447198cc20d8454c412d95122a341d6812c8e0f0edc7af46fd80ba0a7a376c1cf28f51b963308a988dab546c24444e789ce))))) (q (q (q (ReplayFast.packedGroup 6 0x33c8fc880d0fae01441a387c124ee08e42528a648183018c0e0937b03961f241c3917707d60e72031c1dd00a2033c35380630d9a1b2c33086e507fa2bac8fc880d024216e42d884a080c7077403184f11dea00ec0d2406383ba018c06280ef038217c407c813280c7033c8fc880d0f7a1ea43eb81c103ba084407e805100c60f1c060817f040a082c2b586e91521082e17f8301243908165708b930bf62b8c248818b85e62c020bfc579019e47e440687bd0f521a9c0e080fd0626059c1d0834d0ad61d8c77c88290ee60ad41c2817f030e062c3898e3507fe2dfc5b481930d49030606783c723f2202c3d986a702ae0144189840900de02442fd8205069a2a3c3b293470ace1c0424980c0840b0db418093471569024652483c680c7033c0e081dd00a2018c325851d19aa14b48fc880d0fae075c11c92770b7a02d4252868702662e4c13d8cc680c7077402887fb03ba033c8fc880d0fae1a9c0e0821102ae03f402883130a3a215c102834d01221d9c3918b6f0aa62d44031820a840b1b3c06791f910163bdc40687450fae1a9c0e081d7047249dc5fd85bd016a12942ca817d00920a341478259059a011ca2e8ccb22ba33720f9c203012d07760ab80fd00a2033c7bb86a7096213c48fc880b1dee0774365866106a21d6c57b884b109208648008567084e12247ad82b52981077602880cf096213c48fc85a90396077410284f726f63ddc0e087c90902003c1a9944305e6090c0f9840e840b014425884f103ba072c06791f9102a1f444068f77042203f4189816707420d342b587631df220a43b982b5070a061c2c78b8c83bb16a40e581dd26f63ddc0e0803b00b6090c30f87c90902510c0f9c3d30c56108a0eec1cb019e47e4406874526f603243678049038200ec02d83bf06562d6c16690028397070406481a9848645120c7c66113c505a63eb823928de49da0b3c66106e6063a09cc4972761049e3eb823924ee02d41d392a7225504863eb87a9094e12b4343927481670a040064097819e40042b3837916560bd2048c3a72b4216ec5ce8595082a0a04161408fa63a2e72028c04100a2023c16e813e811f014409f808f053e02cc443408f80a2077c09f408d873a0e34a42808111ae542c18f8189245a007c2d391f3082653c489d405180a201640e0853a80af0e5c3ce4051811e02cc02880ef00ae022404682470dfa024488f8bef012e048499683cd0c0211ac3bb4121837a0e94098800f002a110204bc01f002e218c94f409181121bf412380ef0d7a0de41c78395265a0f343e980910262003c94f409189e203bc06793df227a0d7400b93230539023607786fd011a06f41ca932d007e0f34aad408d81de56d4a6440578d8a023c0288057045e03bc06781cf003a0234278809705c20a440099177026202440de87e52af5025e36280b3011e014402b80ef003a023427881cf045e1af4a448097038a048488f8bef05e60a6c10282730fa650f2090c6bd019e0e1c1c681cb0121025e0098138812316a41c9949b0c621cac4bf86830afd015e02b8089076e2ba202bc51b0489014636280fd016609d4067869f00ae08bc26280910112108428e8e6300ba37940288d9f002a00447618e130b720c0c8fc880d102a1fd40b3897512de25cc187897880a308b402840918d8a015c262822f011e03f40598275019e007433c84210a3a00840468091012e004c14a8d9f179647646f240979d5e3a7400982a71b3e2f2c11994c681231af405980cf0b520e1c19293f90b4a0f8a02bc08f0d7a02cc048808900ae0e5c04b932d0fa6033402e83b7228a34aa04bc0eb037a00fc06687fe80af1daca44829f0532015c09086bd070e0e348ca87d304e5024604786bd0166024404b8291052a45dc3698397073615e40a981a9265a1f4c1db8d2a812f02cc04780910ed61af4a448121070e0e3404b81c523160a8406693f900260a2a090c39d0256049c01f8188812f02cc04785a90d8a02443b584f1039e1af4067838d012e1b4c04087d3072615f4a4d4091811e1af405980cf01220a448bb946902d216943e984d281231b1417885a9085a073c067809109e2526c04b839d0256049c01f8866812f0e1c2234091a9121b1417880b30b5210b40678091070e025c2bc85191dca0f1c318856a8123024409080210971072e3e98080811f1b140e5821503ba1e741cb808e83bb08540e581dd0d8a033c117808910ca0e1c1c786fd265a48d416884f1050e07cc22386a9245e404440688150b7214ba168d1870c3108560e581dd0d8a033c0e7824509e207ce1438597245e20343eb85bf03e60d1c5aa83ad16dd07ce52583ad14c9072e0ee86c50166033c77a83dd042a070435386c7050e0b44409880b0b2e1ca48ba87e31dee1ecc00881f323aa072a10ac1dd1dea02cc28e80cf07ba398c362822f0d4e1b1c40688130f521f8c1438371068e08545aa840d16f50f760ee851d1dea1b1405980cf07a600847678ec307ba033c3538ef50d8e20343d4822f06e2220c1a3883c85a316a410e842d09c60d1c1684371929e289c53589f314c907768e8835b03ba1b1406780890d4e1464363881310161f8c77b87b3050e165c0f9834716aa2dec9a68c09173a2e14ac3822283e729ac5258a75078240042b385e306f213340f98b2a850f213453e41dd8d8a033c2d481cf0d4e) (ReplayFast.packedGroup 6 0x348fc880d0fae03b424b94830b2a034ca3b85ba81db00fc06787e720823be48d080010cca193a048c063019e00fc0768b5b012103b61a48373078e23e42c9854f123503a607488a106962802074c34706922222031c49900c613c421940739282145c5c64065831e2e72031c03f027e00fc02880cf00c601cc07484dd078e088c07683f906920192076c0cf23f220343f7849902d22e7496b840321de096c5a240e9813a1132039c06300df12649d8406380c651a40444063807e0144067840923f2203440988150fae1e543c687d100c60f1c0378073114a2a2c54384010e5901ce8fc88150fa2204c3c6880d0f2a1f5c1b9836f02da1e1a031c0cf23f220343b787d700a2102424c803f0d9e02840b4807300c6034ca348149019e03a48a28b9d074e2f340ba85bb02761e7c344835906f20e740e1933b002a07fc12740a181420d245498555151502864578555115101ce01f80d30f49018e59e8555166d00fe020806300a200fc03980a10cc215943308051019e47e440687bd01da091c07c812d15222a344a98a930c0a2a1a096c347140e282c1ab893a81f3033c02880ed048e47e440a87d1101a198432c822f0b5207c4044849b01f211f488b883b224903e61a38a07142228342b4812081db47e440687a90cc208bc0968347026a1d02050c03f00c601cc1178051019e0284262824709ba03b4a7b869f10361eec99a882d0d860d1c07c866f06064f3c7a18201094616543438a630d6e297a076c051098a091c26e80ef0d7e1b0c278822f0b5207c404480cf0d3e14d42af8b5f1fd2201c33283790fb6468493f94f7068e03e40768135940e02fc49d40ed868e03e493b8adb0946298a050c03f00c601cc1178051019e028412380ec814300fc0318073045e014406780a10d4e0f1c49e8991068e2a3c4a98a93268e059432640a1807e018c039822f01fa014406786a723f20f1c0b3880b13220ddc37c89150f664d1c2b38f5b0912124c04a81870e4101ce028803f014201ca099c1d7018101ce01f8073098e1462039c051098e00fc03180cf23f204cc07583c709ba24f432082f3068e01cc37c413380c601442d4803f03e21b4c04440ed89ba0f1a075c5e5068e523a032c9530aae2a4a01fc051007e1984032856500ca00fc06791f9101a014433086cb0dca2bac3ad83ad0241019601f866100a2131c0328d0b0c8d019602884c7007e1984365806301fa033c07591f900ca0bcc57b8073160501968fc880d0f7a198436580ed00c9041e36a882881db19842d4835107f62bdca008b0281d700fc02885a902020274a5a40e780f61e3c1c780eb04064c448d080ec80cb25844ab884112ba20fc0e5403f807e0194a7b806509e20144031803f01ce3bd408380b5048e13744e480cf0182075c2b241078076554a073c4f11dea1afc07781db0a6a07d42ba85770101019601f806300a2033c8fc806513920f1c26e8991128a1904179824726ea1a92032c0cf23f220343eb86a700a2019412384dd078e09b407381d7020e27bc2ad8ae4820f154c12640e793722fec2de89d10b2a02a620a82c280cb033c8fc88150fa2202c77b880d0fde1f5c407805100ca510c179825d22e245f40e78089135a0f1c1b0891880cb47e4406876f0eb21d143eb84dd078e09b44dc899700ca27bc2ad8ae503ae08e407385bd02c227442ca87a321e501964dc91f910163bdc40687d70d4e154c2ab89c712b6109c0eb866517f616f43a589d0807f018c01f84f10152041c9f6806500261dac044410780a2131c031803f01521a7c26e8133020e22ca099cd0b13de2bec55b839f15e1041e27880cf03ae041c7a18b1b0181041e08389d913de140426741078aae152c27e89d6815313c4a384065a70a04dc0838134807f01442638063019e019401f948f126900fe06791f9101a1ef4054838727da04ec9c2803f02d215741e38375128a190480c895c8153033c8fc880d0ede1f5c26e93350aba26640eb8169047245c42458699015227bc4f581610e724012054c0cf23f2202c77b85570a96275c0f989e080cb033c8fc880d0fde014403180650152510c8bb825928d2022404e8b9d263a4dda054c0cf09ba0f1c369897080cb126406791f9101a014434f816909cd018e031805100ca028633086e5068e284a032c0630382014406780a109e21b0c25884c501de091c09980b500ca02a4a7b80f98b520d1c3ee80c10c4a075c2848a0681831a7c10640a981520d1c21440a98d9e19bc2a5854d14bd01960e084f101de04cc05a81a50d7e202429a855f0aea01941bc86d9105a53dc11c856480cb0e740328bee8143018c0e08051019e030435391f9101a1f5c3d487bd01f208141e3820b01422a4454681b315250286067805123f220343eb87a90d4e08141e3820b0f7a1d142d481f10382055c07e836f07fe0e1c8bb8247001a0e7412c82690ad615e40bf82cd05ca02840e99209051202a46b990591cb9082e1a383730416281a102c64b08521b3c3eb834724ee08e433784a529f903e606791f9101a03040318051081203e41e387dd068e024454681dda4361e1a0e5d1f9102a1f444058ef70d4e40042b3842706fa12242c694d5287103e620480cf23f220343eb86a70182018c0e08051043a03e44678ad303a62f8430985bd173a28e42ca804724fe12fc988878e81f3)) (q (ReplayFast.packedGroup 6 0x1045d08d3d02d230e407c82970b5a13dc4ff814f057644943d38d2f0f7618120c5c18b1ca1043e01f8031024a00fc01885a90186062c69e803f19e23bd402085a9174205a408785ad01f104962d4800b0c5604920c5c4f70089030e24083bd0a3a030a0bfc35f084d05ce30883ad07ed05b60e78a9c82d32bd467841618b2e00fc6788d3d0aa62e8434f85a91dea345424686b524da1e9c3d78a9f18720bcc0b083e10b5a1a3487c82fd24e1058601f80f91741049e6a486af09b61b64697855f244904966a48d3d191633c4283851d1a2a0f041e98ece821f080c35e8553191634543c48f590cca20dc3d340f98d3e081c18182fa81d3141c24685671f0903462b38b5e81971a7c40388010fb61eac5d093a319e1030e06f8ef502ca3aea039c00b00e502863158ee080c7080c02095a702c2093a018c0cd006200fc07e821106260d3c3b18fbf01f216a403182dd004652241088313090205940b385d30406510c1f4814f159a15e46298e791d2e0a940fd4063807e16a401885ad01fa0844189834f0eca1e4407c8041018610840718063001618ac33a82b107a63b540688529228a102c1d3862712321704039406381c616a42d6944301961b4c4f38c530d3e080c071818917ae018c1bc86850d620922018c0e9004600fc2d483e101d2038c07e821106260d3c3b486eb01f20104087800b0c5604942bc8c531c2e028473380310076368a018c031003237a2092c499222e10540438f2b0a1d043e07186bd0406510c2d291ab02d21e3c3c480cb0c1a279c62986710fca1e7c0e2803d0e920cac087812681d303e406182dd007e03f41088313069e1da437585a909020594074800b0c56068c74c86770026366a074c2dd2912561c07e821106260d3c3b486eb0d7a080c1f4862318a61c6c2bc8e0d010600f482b8d98818703e4240803f0b52059406180e9024a002c3158c530af23b82074c0fd04220c4c1a787631f7e174c10194430f1e089c62985791cf2554482a8eab1eca3a12061c03f02ca12042d4810101fa0844189834f0eca1c0424f80410e0605a4005862b01d2383c6e58301018505a610194430f1e188a0b3c6750902002c31582b11dc6059669e8ba9191503462bc80d082c318340e793cf01822e7209bc59903ae1b2c24c92d7090a100c175825b28f24d2a09ad11724fe011c892808703424c0a050c5a90016073c18180a11535019626a85a900ca13a2096c5a900160142076c69f100e1f6c8b880c11735014603980ed00a1049628d83cf0f3503b634f88070fb601cc8b8812515be0eac56840e9938a1a7c3819149228a13c41d38807104201cc3ed87d101da03a4308859716ae52ec5684127839e1a7c25b81910c1a10ec03140738d3e01cc8f28b18824b075c2d98b632a862d5a087c69f100e1f6c1bc83a70b761a047f540ff8932060a07cd37b003203240e0817726f6003c0b9803f01fa0844189834f0eca1c047bb8157093e16a400d847502be45ac2bc8c53288618ac0058e671c2e0c0c06140ed89de31da074ccbd0436089464240af98662e3c1758358814315e42d48c530c5615c47334091a22e105420d40738d3e063c8f28b9a80c71a64a0a900480a332141d58cbc807f010402880630dca014401f80630b520d24057406380c600fc2888063007e01440678073045224d2039c073171a018c039809100a200fc21480a1019e47e440687a9102a1f441e380e906de03b49f6813b0f7a2dbc1d18b8481d32a340748a9081db2ce459d80e9a3d204448a640a1819e22fc46180a123f2123c2b1818a812301cc2048091019e47e4406806300a203a4546921b151103a68fc880d078e0dbc0ee8b388143228445d836f078d02460398b8d00e6018c5d7407380c600fc02880cf069201cc0488167115622b41e383010175024632581d70d4e47e45fd880d1016293c3eb87bd04723bdc93b85bd094a165434389030d6e2412039c063007e0144067840900e6059c45283c680e70d2402880731156154c45740738692033c0eb8073120a47e440687d7105501ce02880cf0aa6155447b86a723f22fec40689090fae10542de85950585018e01f80ed00e603b40488063007e01441a48873014203a41a4834709e2033c0eb818f01820e9c05a860f096a44dc34886991b0603e44938203021d03e627e881f0406224a050c0a1158627ba076c09100c600fc02880cf01da523c07c812501fe2a444a986a70ac606b42444125922a0f1a07fc0630122033c028803f01da523c4d383c681f321cc1e340ed869221cc07c80ed0aba0f1a07cc9ef123615441e340ed82ce152c2ab887c81d322bc28988a68123024401f81248143144c2a588e88123018c01f8051019e024407491f9101a028407680f9024e152c1e383a101fe1f72093c8c50696288a07cca210696230a076c34706920dcc1e388950a96225a050c2f3070e45dc9f6800d028e34848ea86bd0de21dd2048c063007e0144067809101422a641a488ad115e152c2b18f5b08de524a050c09100c600fc06791f9102a1f44050949308de2e145c6854b1f31028606791f910161ecc40687d70d4e0d240eb812702d245c43f386910d2a1a64414957306f2080c0cd8912812300fc02880cf012202848fc83c7101a1f5c54c803f00a2033c1a488a528860ada048c06300a2033c048838727da) (q (ReplayFast.packedGroup 6 0xedc0c480171a5501461018041246a51a4028838d071e1df4040879f0c1a093c032800f01463e32028c041292211441c8402f805e200c0288203011a16a424b85ad086601cc25b80b500220e5c031408d80820e9c01080650c1a1e02039c5a90082524426c82c90c1a190c0f14051902e072a004c03100a20022019c2b10065014609c820a8013000401f8009005f16a40b34009806200fc004838f292203c40a481ca8013000401f80310012072c24b82030d7a00bc199819301a500be24b83e701a500262d48009034a00ba004c203040a08cc09b400180de00c4020803f00a2002404e808d05e60e1c9f6944321f24e1400091a10c9e01cc22f8282811b023404d838f00f6042c24b80f12342069c0ef8189002e4e92085c08d013a026c2d480a798a615e405340f5a40a34f2057cb8f161e075c2ea40a7801618ac04fc525033e3b9204dc38f00fa080ca488bd701e220941db8189002e1cf4220408d813a16a404d837907320e5c04f80af014e125c31584350119029e05388330fa234f449c8d15106a27fa057c0410d3e16a41f080730fea20b405392a3001618ac05a80ed039e08e2053cc5303a5027e1cb86bd04061694ab98699100616947b286510312004400e82bc8137026c16e839d086a071a04dc09b008216a41f0807303424a8c005862b016a03b40e792a30022095c00b948d0f3d01ce2d483e1074e01ca04dc6bd0406524407a80ff073a0edc5e98f4d038e439c053844080130144018803f015e002403e838f01364fb4a21938523420004141409b81360e3c03e807b0cfa027c16e9485032e4684085409f80fa01ec33e84191009026e1c7949101e2072a004c0af00a2026c057805100de00c401f809f025a045c14b80410b52002c31581a3039e0024076412d8396125c40185a506521afc0ba82c3253a3c8c89d409f807e00c40378051015e072c04f812c8493100c161409f892e1afc10180ff052e0e740e3809f04aa093c30681cf003a1e5c25b41d3925a1b620d0c1a109f253720d0c0f5234102be0188051015e01bc01f812d822e16a431581df0345045e14b8041025902be24c820328861cec96b9469082e1dec127879f071e161c228949080a301bc018803f034201441cc867280a300fc018806f03420e3c1c380af03a61a7c01f82970fea20b41bc8041042216a4189848102ca002c31584d700a209d416e83991d32391415490650e9e1d9c1a78111022e03b46cd81cf27b1074e35e82030b4a55cc0aa869901a7034c36e84b6839715e4629848102ca067c2928eda8343068409c820b034302bc0d08297008216a400580512b0e17aa0d0c6bd0406510ca4883e7034206ec90b41a18b4a03d407f839d03861f9438f41758b4a0b0c791872e81ff1694171879f0fca54da057c499276206841c6869f0b520a5c40d876d015e07cc07f9469146903fe20481a7020605d2057c38f06f2102435e82030b4a55cc17381cb008203fc102813b0cca02bc1ac8c2b01c2308a0d0c4992762052414b80410b5206840f9800b00a2077c51a41a1839604da037c031007e074c0378e51008a21440d0424383be45520d0c0450072102472885a9034248d4383880900b608741c68081038601540be8d1d0c5608e60088256843b0e7433a81c304e21ec4040405b90121c1c91a8203043a02041c6805a843b070c02a817d1a3a0044127405b84062024383923509361afc204839d038609c4243808111ae149c16585e909ca016c81681710879016e1bf805b0dba11020d0c045007210243658041043a08e488a8aed16e233ac667892d03ae068462b42398aa62e3c69d8c33161e340c175892d0de908761018137071e08cc102c203043a1af4102860a843b1a549db90410305081679d8205043908cea99846b08ca08762a180f506b904de10194910f162f5c820854480df00fc10681d3043a00c4020806f045e1c6435f803f28da1704a0981370b0508be29283908453002c3158ee8843b00fc0fa41a589320cbc219402fa8d2059c10181a50406202417182db072e1e7c1e4802f0641074e01f81d304390896005862b1c25087601c8e51008a086e1568409082a016c1619215087a1a542f79071222d074e01f803103a6086c24b93b103e905d640481750f3e034ca3485af2289074e0e9821b93ce02744e241d383a616a410581f2842b2e1c6948c2f160a165c3aa420d9a7a152c697420b8a4a0642102c4670b0107d669e8555198507ce315800b0a4a067c24081651db9074e10186bd0b4a55cc34c944302e6074c0eed3b10446279a0e9d4a3138a20240e5c1750f3e080ca3481a581a61cfc127417384061af42928172834318441294191876e034c25c417388661a646c141258f3e42c404040f983ae0eba018c031024a03e20b4c37513fd04960b9803f0b5204940b49587048e18ac0058bbc831717145a38375134504960b98041007e0484123812482e700fca2181698082049e61c836d174104860908a9b06de2d1a090c37306da2afa087cb5718362b444db81d7017e09da07cc03f0062043c07c818b007e33c42d4800b048e03bc0208d49174234f464581691872165c169850702e6048417586af19860f842d6882d07960b74093848f06f234bca2e91a10b6903e601f8031021e091c0ed86bf01de3c14101878f09d613c42d4818b19e2) (ReplayFast.packedGroup 6 0x34f42a98cf081e329dc2a98a6680934f3c34f80c1100e08047a18801104202d43a385950f561f0c69e8d4b19e2056c251817d0366012469787a30785032e01f85a907c22c3c57685530195034e004803f01e2011400080d281e3372ca4e40d3920e16a41f0933f0181032e2918ad0801300fc5d0803f0002241c2d481f1015e00248bb838701a6032c9bd83eb28b9034ea0986bd0c5a19d41588e6881970e1c065862d014a02740b284811cbd032e17986bd0b4a13243a94009815e03c4069803f024200040578009120e03e409085a907c207c431a80ca81f312142e080f913fd034e05780d301e303249bd81c102ee003c09881a907cd034e01f8121000216a40f880af01a60022076cc3901b727fc1778d2e81a7241c2d486350b520f8406589e7138a12640ee40cb8266063c05a83a7228a1e6c2bc8c531ccd002648385a907c21a7c2c180c11e8602d41d3879b228a0022057c0af007e0232057c001007e2a0a051d27d17e20e9c2018bda81370dd4137408d97420d1449c407386ea0db44a88409147501be5d78b8c80c71a7c17d405186221202021c38f01e20cb2019c5a50fca02040cc860a8007077c0da4001808200fc5d080010066010c01f836d00060e1c61c400386ea0c041b682dd04ea084401f839d18724fb4a2182b10cea05a40b781711c02381400182a71f51010e020803f174200041b680332b0e00fc61c40338002010401f8ba1006300fc984400980122c12016d4130d7e1112004c969157e0e7c57c4001805a0024000806f006200fc34f85a900660b742d688010fb20144a218043039e018c6788073022a128c8d4893680e71a7c40087d92432010417d83ed0486564405e88fe80c7073c34f88011ed201042ea805b00e6142c031931880e71a7c4008f6910421ebc02082072706090cac8405b96e209dc614404385ba45540214051801200fc016806f0b5216b401982dd000200c462480510082016a028c0410196014407681cf22aa056a019c02d001200040378031008200fc039803300b7026c6784033801a16a4a5a869f10023da441087af008202bc019916f0b522ffc02184ad252a0eb4636805b18c901ce2d482b10cea01965ff85270451018e13b88e080672dc461487a115d900b6000804100620364004806f007e1a7c2d485ad017200cc13a82dd10421c3c032852700c600b45ff82030ba608441898df91bfe0a940fd87371fee1da43a7834f20ca047c6fa80db07325242028c08d19e100ce004800100de00c401f80332886010429380b901b22ffc039830b04e237f2019c03f00620192004c001006200fc2d480330012086c0214009800200c401f85a90012010e5ff852701be0ef40b284811d750026019806f0002002401f803100821a7c2d482ad07c220843e880510086026c4868cd719c2044408a914c813755fc5d04051a8861694028838f02aa3d9c3f287df000a4652028d44304061afca4880f107ce03fc7f081f7049d010e0378001006600fc2d4804100620ab41f0869f00a2026c1d380cb09ea010c5d0409ba7da051c8bb8269070e00bc00b816f088210fc3a48fcc80a316a41f08cf100a23124046cba10d3e20047b488210f5e032c2db9382806700240008031007e00cc02080b901b216a40469443005d023602080b90936036410f808c80670004020803101b20024037803f017200cc046cbff0a4e013e0b284811c1500ce02080b90d7e1d4c06c803300ca080c5ff85271bea013c3c180738d3e16a41f08801040e3da41d6810e80cb010405c80d90b5200ba028c69f10023da405788210f5e03b410a92952632010e0eb8afe8067010405c80d90066080c5ff85270f061afc3a985a5289a37cc02182031bf23d349c08e0b0ba62f4c0d5804104221a7c2d483e110023da405792050abe0634224806529220144797864904a90196189838f072a071c6ff8083255901465ef82c304d64b4c8c940339e9a2f4c02080b90d7e1d4c33e87190d3e16a41f08cf1100a2084400840317421f0c7b480af26be248c58281d7046900be5ff85270449002601f80010b52030c017821b001100be01f80310002148402080b901b2539c0178df5009e2eec0378033052e1bda027c90d19c206b44ea40338062000401f8521008202e406c94e7005e37d45dd800900de00cc02780672ac6536c1d381611a91013ea7385a9073a0b741f086f719e100ce20a91170a8e1a4434a869920821c14198402f80623d345e98001007e00242d4811301861b9c1cd8399104a19f2004c00100621484a73806f007e1a7c2d480090af2314c0178e470396013c15683e110421ebc3dc87c30066243466781050d62132a019c6e903d60444491402f8012314c34f85a9039606aca73826507c203d2004c52129ce010406c80b90af2314c708400180de00fc000800922ee510c12c82b10362352a004c00100de00c401f800900a200cc028802f032a13c42d4800b0b5a1a7c15888210fa2019403984d524620e9c20192a3002e10fa039cd3b126e4d647c889fc80cb16a402882b1005e002c31586750d3e16b43fa882d032a125c35f871908a24b5c138922308060dfc744855f246238f436d8355186d00ce018803f0b5216b434f82b110421fd43e8882d0066126496b8403246234ec49b8d1303ca13b44fe4051805e05cc4018051092e)))) (q (q (ReplayFast.packedGroup 6 0x15e401a8cd51dca163406580f701fd032e28986a70d8e205433d80cb202103fe76683d907ca3b0400a8d9c81b7000400e8097013a023406785130d4e1b1c09f88150fa2034c01a846d01b62d841a38a5681b700d406786a70d8e20543e884f705ae0ed42be858d08de0064220409d8a0a29e2046c01d012e033c09f8633011a0274052901301fd029631794690049027628986a70d8e20543e8880b0f6615e401a846d1dca0294317851c812f007404e86bd0406025c31482b8812f080c06785130d4e1b1c40a87d110163bdc0008d070b122e54187809708da0d246728491196a24bc3698d22813b007404680cf0a261a9c3638815013a036c28e810f01fe0cfc074802509020afc2e38edd1d9e11cc1e08c9a81ff144c35386c7102a043c33d80fe821f34341878ce881ff144c35386c7102a032c1e392d5061233340ec8cec8197032ca76830f15ed03a62d1889081b7035c05ec1e70049027600e808d019e144c35386c7102a1f4440587b3101a1ea42bc803508da027405280c119aa14742c680bd07a63b32065c65d19da0c3c68840bd91060f643f840a59976326c6048ca4813b144c35386c7102a1f4401a846d101a1ea4292809100e63354244809d069204444cd409d922e0c3c485409196c20d2447e408d819e144c35386c7102a1f4440587b310261f8c0008d3f1a0e1624187934d181211b46728d411a46027465a401d803a34f2024c59b2209007600e8ba0805b1ac4a27883126990076351801d005a00046a2808d163e0dcc0e880bd009203bc1238c3905d6131c05281c111ce02442d080db286a352c12d91cd01963c2206dc04720d6173420183d681231afc6a480910562488c3579435044102966788507163e0dcc35189ff267e029413b845519861d841d386d1042e50d205ec08d000235142a981f501d233c2024cd1509f62c7c1b9808d00023514351804901d202f2018c0bf01b50076106802d04222e840468d2f0ac600c467885070766330c00e8247187213dc67889ff267e036e3028f73252900760008d451a5e158c0168211041a02345d0803119e2141c58f81d106e60d14351887110de15e468a851d061e011473088331042352421394350d7a12740098665231e00741918788806300245d08b1f06e634bc2b186a3044e345427d8491017a13dc4ff815127da30e4018943501b500b60168001041a154c6a2859f16ea33c2016c02d174103d632e8b9c805b00b454140a98b4602a2052c66302c500b6052802d01e203d43518b1f06e62c7c35f80431a920244a1a8d4b2826043a048c49b0b46024485285cd05e609241eb40f581e2012677a86a3163e345407a8cf106e60c3c4198821084e0124a1a402d814a03c435180ff07aa146c089867b008600b2089c1e7122100b66a48b1f286a352c016810f8562166c8f08c3881ff03fc27d8d1481ff029407880d701eb1a8c58f8d1506e602f206bc3b502bd02f60b285cd206902965d08a83017a03c4052850709f6010c67891d11a29029605e831301fa0d3c07887670d462c7c1b9886f10e234bc0218d490d5e035c25d94350b4603046788045014a345206bc563208a03d45af82d508ee061205ec0f1017a145449c40bd963e03fc69785631272010c25d94351a921abc0828cf10c7a02f406b810b8f4e100c77b9143223104162d181e7224103fe58f83730d4603fc6978563208a11bc99c816481ff1a8c69787f50f9a158c49c8f9113fd03c60008d4481db2d2401240e9a8d22d22071c0cf07e204d402383790231034e2d094692242022a01cc04323a206542788497019e0ed489f803923e648d489987f70f3e00b40a7839d05be4b62065c379059a5172060c1e7169102be1dc87ea80871af431485a12986080c8bc8469015e1e7c02182b8815f079c19b40a583b6091c0d3407383ce138202dc0cf1eb5012633285a324fd01162838567061e03a492f88330f6a1edc23b8471084e40043d487cf0cda45bc2c780bf028500fe2d2931103dd00e67a6938128e900060208000801314c4a444001801200042d485f880630bac3588557027a12440d794010cca1efc3e287f90ee21654a054009807e2e840048031015e070401c9177070e5174149853a807302bc018803f007213dc14b4039815e0024018835b0382000401f80451ca200e4078805f22ea075405a805b0aa630cc2ea82b30eba16643ed80491a75016e614805b05661d742cc87db19de01262e183a724290116057800900620d6c01f81c100022a0c61c81d506da3d0c06093a102b500c60048001007e16a40188045052e16b45418d3d13fe33c499f958703aa30e413b87570ebe1eec3d7916f1a2a1814697849b043d0116018803f001202bc0008049048e0e1cac380a500e607540b4804504024f3c34389fd0bea208c6774073808a25440398a67247e29b405f86f6809300fc01880450002062c541933f03aa0302018c03f001202bc00080490b3e00c2024c5a90d9a0a5c2d68a832b0e07541118c3905d627fc69e8d2f027a158c0248757060e02d407186350af2054c71d40498f7640642638d148063000401f803102d21a7c06082011e8602d434383a7228a01241c380a5814a1af43a940498f36451462980ec8063000401f81d51505002601f8ba1001202bc0698031007e070400089070b520f84065804901f3) (q (ReplayFast.packedGroup 6 0x2ffc05c852701b2382a00bd3730582078435f891104e60eec3a980172289008e8aa80248027002401181e100263454016c0350049004e009851d1dea0024011802903c200b4012848102ca352464583c107a63b1a016c009006a008a009c0130012008c0f08b49004a34540f08b49006618340128029005e34f46a48c8b1a96159c016403383c2068a017c5a32681008e0118013001200040178d311a0e31f465a8d4509f6155423982dd28ba1aac2c4837922cd00be000802328d634c46838c7d196a35142c4847309fa016a011c01309ee002400980fd00020b74a4480231dea00cc0179443007a348c6988ce5172a27d40188c34807b510c35e8203029e060c7828bd704fa0e348598411215a143a019c2dd291203f4000802f0d7a080c38d8a9d038a00f421b402f8a1a34c46838ce518fa21ac4348b95008a34fa011c0090046004e0048013005e01649b94013805e0024000819f05ba02ac0098033104a0de401f80cf1f3620a433282050fcd00fe65b8d331a1205942aa8326806716140f9401380120b740cf8525005e055c108827500be48348aa8191055a20bc33a80130c56002c032804d00d60ac2017c009005e00cc29080d929ce00fc0f080250172013a01fc00126ce00e41828d331a1227dc5cb89310ace13fc04d403980021612019c02f00121c2c11781ca805f00cc00482dd04ea00bc01ac05d26e500bea7380d90a4208440008313110200bc6ff85d3040620946fc838f054a07ec7fb874f059e41940419268806701cc00085850012200c11780a68057092c2e7401d8f8e1b5a007c00f0ef2006412b400980660074021802b00f2011c3a680090aa6131c3a84009803a00cc0158079008e00240218247000200d4042891d0b3a00fc3198038810b00ac353801d0066010c03c8047048e1e1c3a68001006a033c1e392d509e2091401284e11f2e53da03cc34b0131011e260888e80870074019802b0e9a00ac00e803300f213f409f80430a96154c2aa80470ea2000400e8033006a034c07584f71879011e02185550a960074019802b027e000401a863301fe18bc0528c3c808700ac00e803300f21aac06784fd0d8e202c3d98001006a010c02387870cfe0bcc1c38409231e0cd40cd40478d56011c567407994820d1c5a64043806600740158001006a033c319807900861e1c33f9013001901e6809891c80871a9c28c9010806b217c52240338066007463a4033803a2d5403c8035008600ac00e83490066154c47991d118a900ce4798acf048e47441b98b770d4e033c363880b1dee00cc48e83c680f300d4015801d0d4e033c567808500f20dcc5aa40858086152c2a98555010a316462580d71875021606784fd0ace3be42818c6b01d2311a03ccc63008f13f42b38b4b10523be42448f5b0cc60ad40c380950896216c42e903c806b000400e8c7c8057322c00ec01d0056116c015801d000234c45c683491252010c69a8b0d019e00d412391d118622ddc917880d10161fbc77b80331a7215eca408c1e806b010c69a86a9019e3404280922f1026202c3f187b3269a302469c8d1b01d202f2015c01d019e144c01591f9101a04fc01a869d048e01e402380850fea131c07f408590860d1c07a8a98808f00740158035027e091c03c8009008e000404e8513019e1a748fc803f101a00942ce82450fea146c42b40798fba29241a38a98807f03bc0679013007e0d745f780a906f23d944139422808f000400e802b013a00d409f8513019e1a74319828723a248bc07f880d202619ec3fa803981de1afc128859d07721722019c0ef0b46069c27c84af010a2fbc79e881d227900ae0198035003a144c01580390d7e0034a5685a3225e08fc057808a80730074067851323f220340158033008600d434e8039008e19ec03c85910fea155442b8f77012101e640480cf23f2202c77b880d0ede48d4383821d06f20e347c48f9b21ca157c047813b244a0d249ff88de808f126c067851323f2202c77b9133017900e600e8033017a0074067851323f220343de87a9005600cc0218035007219ec02391d1038233541e394b1036653b2023c67b23f2202c77b804700f20f1a035c349011d011e2a58a5b06922e1201cc1e7015d001e2d18006805700cc01a801d0a2600ac05e849b019e47e44058ef70d4e010c91a8039135a0f443fb93dd0f3e011a015c01d019e144c8fc880f101a07240198043006a1afc34e87530afa0f1c0158a5100d60d242d181a703b60be2015c1c9003a144c067857d078e00d435f875323f220543e8880b1dee20343de8033008600ac07781db23a20234a5887ad29da4534aac866701760e8c0ac89fa8057072400e8513019e15f41e391f910163bdc015807990b252c43d683492ab2199c5ce402b803a033c8fc88150fa220343de87a9020a149c151802b01b2054c1a48df31242221409e88de808f157c0834033806a1afc00e8513019e00045898b950d4e47e41a48373101624bc77b80ef048e076c263826b19ca4b5408094b501ce02341018f05292200cc2d2837900f2011c3288827024902360d381f90d2a468440e913a80e714940394035803a144c0678001012e023404e80db0a3a00d407f80cb01c60094809848101ee171c009811a81ff154c422834716dd038e2d090130a82038a01ac0cf0a261a9c36388150fa2) (ReplayFast.packedGroup 6 0x159c80084f301d60c72056c041015901160008bdd1806214c02240ad842202b410880e4808b033c0224101800252da076c1e101d9027604e81011271039601780e501dd02de350909e814702dc05187cd2205041e5b1898300962a6a082c65d028100fe0f0803e819f00044388041109e0cf442a40b98bce099c109408d8172033c49c405980b2023206cc397053102367bb808d092e519c14f408d85ba023205dc5ad25f600b4a1a409789f6011a026c37301b100d605d80410202013404b8001006a034c451404d8d4e18dc0e6880d0d8e144c02640978ede04140388096820b000434e8ab904ea18dc0808877001a2332080c33d02010136026810180822322077c04101dd03c62a780f081ff153485d40f99022180a017c02f17410016338800481eb16a415740f18cb64fca077c0ad150503ae8eb882d0b624e4205bc7a90f7a02da06ec0b1083e0372074c37b2a3d039e865939c81cb000419c8c0a81c7166428f40db80021bca046c041006b023401a40d98cc62002046c0fd0082023206bc0fd019d034e0008340819f027419d834300822e82065c001125619a402088c4817b0a1418340bb808202e6000815d070102760208001013a2354599409d812e0d2404e40978002236a046c0010dc63f5c00080968113073c529403580021b8c46583b111b900be05c8a9901122d1401a8b6f005e2e142a680bb0d3a0004598837b05da47345ce8b8d283a168c3538013011a01a436340b981122d1405d803501722e740e68001135e2cc4014837b283a4f0205cc0ad005e02ec01a85db03c200a41d388471732252452c922e811300d4a0e8b8d017602245ce85a316de00bc5c2848f00022cc435680b9101a20b436385e1074e28c43d387bb0d6d02e60008b310d5a00d4a0e8b8d017602245ce85a3005e2e145b787a914620e9c2f080130d8d022601a869d0c6e07345c6941d00022cc435686c7101a022454c800d15722602044c035283a18dc0e6800116621ab436388150fa220343de87a9135e00bc05d8023054500be05d802f004a00040f389ae80d30e9c2f0402f805e02ec1dc8216805f00d45b7938b039a2e7405d869d00d202244c08b8d23f2203455c802f153102ce131838906d100be0f6805d268600bc9d285a10c65022601680b280d32e7405d803516de2d140008b3100d200b454c91fd171901a65a2800116620bb40e68b9d006a09b422391f9078e0dec40682311f35004e2478012806b02ec01a80b9011201a40f080ac80d301a4056c001135d01a602380b9130200d45b08a99009607240448019143201a45c685550a2611cc2408de10c5202b48084069806a02e40448981171a2d8434e80cf00d22e542f083a716aa52f423981e124262a6205cc00104be02e201ac0350177026c5ca4035876a2e3406580bb042e2e1401a80bc819713dc05c40bb8bfa260405d80bd96f6039405c40bb971a21d41da85e10d561b1c40a87d1106a033446440358d560ed42f08785006a11bc2018f608173000446a40b7891e1cca057c53d0b1653a2055ce7b1dc6177c76440a99cfa177476540a78d8215e2037c00114e603e4020833d00dd029600080b70dfd02760008c0a8137000405b4099a67e2e82016c1ed16d645541cd9175062a017c2998607029600b204bc6e31505025624883c481231acc1bd82d4811f158c9af824116bd02366f5922a811709643358538810b0dd4ace40838002113a03cc3190a7d01ce60580b7180101ae1f7804680cb14a42bc405b83860202027ca15009e54e44838a9a809f29eca9c8b14809b000439a800117820cec47a4047808e01045aa4047991600043104043892215bc85e403f91ca1faa011c2dd03c2008a01cc37b064d00d627e93ca80672ca41b34031a2361a5c0294017a0d612bc13540158d460dd44034013901a202c3de8ef70d6d002623586fa8003010401c80310012000400a801301de1a6c41c401580260054943800903da000200ac039002e00c400a8f77006500c60048001007e00c42d085c9005e00d201fc0090026000401f81ed250d00fe00080170012171c01f80358776007c01a403f8a660e6c8aa4033818a17c200bc0170002004c0048033007e007c0f6801b002a182414f4033802e036400080330012004c01a803f83da2aea01ac52717fe002400981ed006900f62d09342807300cc00080310b42005c77a851d007100d62408034807300042f684810012004c0f68abb006b009400a81651c16396c6cb8303045a28a2019c031000216849a180088063002400080130c6607b455d90fb0b96082400d868f295a4a7a017c1ed2841005e00480010026005a016c7eb253d005e0f6852a8003004c000809d01e1004e00b8009002607840164013802e0004009802f00663ddc1628031077a1c9424080cf0422002413a82dd038251741bc8d3110d621a463e8cb51f3620a4086821908e615b474684431c7d00ce01880170112073c000946b005e033c0098247098e174416283c70ffa30d463e8ce513ea0bac08685f2806300bc27b8013005e131c000850d002e0b14067800905ba52240ed82470ba234c45ca8c3519ca27d405f803123f2348c40692350eb21ea4040816d270500be01c80178012004c07882c126e6005c0ed824704e6006c2ed4017806a4dcc240816500b2078411b81ff002e))) (q (ReplayFast.packedGroup 6 0xdcc8ef4027a42e070408b401f80060034013801f036606940dc846b0c71009ea2a836b06d21a5c80e401fa42e06ec02d4003803e011402b80830006050c2cc801f02961a7c05993ed0dc201440df802706f2010c0d281b90abe122c34c91d7023200bc17481408087009c00f814b01661b8402880571652118c06d80c2804f007c0a583670d32009a00fc0590172050c00f81e300b205bc02193ed0281010e0c084070ac6015c04185990d3e1acc021868b05ce483c1b387c306f220cc915401f80b2007a05cc26722360da434b80b880b305bc02b80830d3e04ec0008041005e000c0a1859900b2053c2b1814102aa1acc174848f1ede544202cc1430a96158c0a086b305d2010e0c08407217a010c247818900b20552001c04100060392051c54b039a028a013c0b30dc206e4080802708c605e459493af06d101460d680ff0201007e02f817b0dc2048c5ac801f00a103c62b1816e80af03c40a581c70396118c0dc869906ce07b402b41cb838e052c05986e101fe443490b40ff835e06c404040f1805a05940168b11028607cc0e5806500b22c44016855f028606040aa80cb01fe43dc07841cb9622050c01681ef00b212040b2818f0302101c0e58ed883eb006c9b941f3880e06020f7c02d02ca2c440a181f3074e07bc0c041f382ca12040a1818102aa032c30a41ef880e03c43c987bb02de4d7c0aa41c78296040434a81ed14b906960a581c6830b1eec77b85a502de06240d2840309be193a09cc48d0955040e08186508113022409c416982d2012c0c240f581ea020a0f5c5990136147a0d2c16f17c60622012c1bf004a067436f8491034a061a0f4c13b0371079e09a84b283cb117495d41e38a96153c0be41df836a0b0a0eec12d2425076e09a80ec83b306d40e3404787b2011a0e9c3f3008d07461e08046839b141c02341cb8a521072080c5450201071e2a381008373152408041b7882204020dac415020106ce20b8100829b053408041b18aea04020d7c5770201052e0a58100835b126c08040438d62010a042c6a3010905fe279817e8057168c01541a98bde0ef20bfc55302fd04ce13392c70bce04cc30b41078d46041c6a741a78fd60e9c186804682cf05d42ab816e82c3158c0db415b82b6059c18e816081a7101402340138026034a012c0130049069600988188227004c08941078026041a088c0130221039600980e4824f004c09340bb802602ea0d1c01303e9026600980988343004c6a4412180260482061c0130185066e009933e82cb004c0b240df8026037a0ccc0130b99065e00983048327004c1f040c78026031a06ac01301a9064600982b0831f004ca4b418d802616b20c5c01310dd06260098d14830f004c681418580262f420c1c013193906060098cc282fb004c6584177802627c20bac01313fd05ce0098a7682e3004c587416f802634f20b6c013187105a60098aae82cf004c51d416380262be20b0c01314d9057e0098a9a82bb004c4c1415b802628da0acc013132905560098cf082a7004c97d41518f763bdc5778f80829f01040168ca30119052600994348287004c6a541418026302a09fc013163d022635188010f563da41038089270504e60098d45014a081a09bc7e904a904d624c810080ef169403b807b04d21f7a099c2e1265a2ca40a683688263157c092c23b0201004e00080128237451408040f7887e1c9c22040ed8a86040206dd2d90201034eac4898281970ea402340739e22410c5af4069a71a099c329918b08fd013609d825902464832022c05f020204940a580b30dc20c54040839908221c2201ac11b008d00965c68983168e50045be402381ee0cfa009c0410026008ca598b9c80470104011833d005d008e009802500e6047c35380d3008225b4099802310c2404406d8bf909ee2732011c67b004600bc1ba89ca804b004c08f804100e600940f08035001a07240208073023e004c012803503c200342d585910266011c02683c6806b010408f801300e601140998047006a01362898b8d067a253201ac02503c201342c880d700d20f1c2d5825f019600d446c406981ae1ab419e90111192097c2d5404d81ae269426e833d04be2322022c01300e6047c01281e10b2204cc020804700de17dc33d83c68027010403985a30266047c06b804701b600bc19e86a7129a1b1c40680690bb61724556862906e6004c060825f0cae16aca694013901e0cf45fc869d00de2f74022804d00262fa45e783f5020101a635386c710163bdc40687a9005e0cf45fc83a700d201bc5ee813126a60aec25381010602264c24583c7004644cc32b4069805e0cf45fc80db0d3a03b41da825f155a2f3c2d581c900d104ce039860d20260732034c069139504c65ed92bf08061e9c88c8ef70479020e020808280e704c4020833d00e504c60ae8536825b0eac023412583764e62080cd2f020201045c240698cc611cc9098069078d026e04d8642823f02b407740a5875a011a027c0a5009d04660f481808147158c05140c989021a8c0648d50821f12341e240c9821e2e32055c0c9037102a605480aa805700ac855411781ae0272054c0a90bb2175c73a40cf819e17fa08ac46b00cd044e6608adf04b6308a088cd5b026224e2045c5510eda1eec09e808b21e5043e5598046821b010401740eb86f60bb434f86b3091a) (q (ReplayFast.packedGroup 6 0x440b782750d421fd441686d10ee2050417486b3007606b400b816d00ae00240e78012802f3ff400b842a8023055400181810ab2010406580110106026c0248062802305540c085590d42000c41087af0046010401780cb002205b400081410d661b443b8837b2aaa024c0214011803e01640ba80110311008e020818102aa008c04180030d42156440387db045620843d7802f00924e8a011c14302aa06042ac86a1000602b402080ef00460b040148044804700bc0aa86a1000606042ac88210f5e201c3f986d10ee2200409f8037034200040168141039e01c40118012806f04fc2cd810504b2096c0b6805922ee06240878140805b04fc0aa81810ab2000453f8141074e01c40b6805903123bd4936402b836a07640dc8695083500760da85a521ae19543328259003900662618142802f04ec2af81008007000c0cc80ad02a6065c07781f50bb5004605f8138800700440418659028605540c980a5008200bc024801702da000c000817502820ba42f986ed01c9005e00880830cb2050c0c9804902de01040178155014a1b2c366801902ea028c02f81b5087a11bc01a816f06f61acc00b813122cd006617582bb0be61e9c00080e5039e1db40a082dd274e555200bc1b5031205bc075816d00d2014c38a8695022a03b2008c01702ea055400c86cb0d9a010401780990022016409f814902da168c17581df091e04f404587170eae02f40b5401196d60004020801100520392008c141002e010404c802f0cea064407281e105820b740248eef00a2027412780111c2a37ec094831b1be1005e011802d003e055405d816f0056158c01b935f0806005a01bc7c3106610ac01ac001028100ae2d181de8047007c0b640198032062477a802302da02ec0ba8155091a05bc0a1865d027e1b2400081410d724474017809905d245bc22987a7039e1eec36f80090c76483a011c0190286197409f818915ba02ec0b78155013245bc3d380011dee10c40a04019831205540b78023036a44643328019074e05fa00cc1b50b46173c00c843e804700ac0b781890ac23bd40aa85a30d96147401b83a70b92008c31981850f9616340238074805705bc0c485611dea05542d186cb0a3a00dc1d385c900562d0c01181a1006a07441d281e51d9900de0b781890ac249b43d38185006d01d60c780651d9901260b781cd02a900ce0fe81b8803705f40b281dc802b12040b281d11bb1004e0ba81410302055404c837505d24fc405b40098012053403a807d00661a6400982dd07160da4133814304b203cc01786970006059c0dc8403053e006c2e78014802700241c5814d06d2099c0a1807d167e0964079802f00ea00cc34b86930d324fb403d800302ce06e408080ff0806004c00ac0770105004e30e8ba52551002600482d904c60a62004cf45005e000c00a869705e60214099804900121a5c04281330d320a641b1809e8013054c34b86930d320b74170932d201a004c04186a302ce03b42af961301fe002404440138106050c0b3840326fe4f5430581910c5a186c0099230813f06e4555810080ef01dc992408981f20644316861b16be004e73483750025021634c86fd00ba4cb414e81b706c606e2024c6970b9e01240fa861c802b3d1401786a30006059c044814302ea05bc1ba80ab010602cc0a98015010a1fcc416917d0342027c0c4816501a502ce37e8397265a0d940db8293077210fa055c02f000605d41ba81430d46059c32c88010f5602ac0c4805502aa026405281cd095902ae0018167005e05d40a18659010a20b41ba86a30ace40041bc80e505ba025c659839c813f06b413c408984ce036487c4059803e016201dc48f00763c3202cc16f021a00040a082e902ea04fc02a815503360bdc0e486a302ce039404f88011ed20c1c00680ab00b2073404440598286208438e81a1004e016413f890e81571a8c4008f69060e073c0d3409f80020504359816f027e01540aa810d0336059c06a8149013e123c2b181cd084a042c254409f832606642d18125036a06bc0d8903120d6106c35d80e6811f038c0a1408d82be484c0ae407786ea05d202dc16902b101560ca851b022d014619d814080935194072404584b2009a006c00d0106026c01793ef02810036090800d039100de0d086b503a23db2013c1a10092050a00fc0450006066400f805102aa015c013810d02760dcc07880368093064402440518002013a01dc8210f860142006c003001a015c04186610d3e00ec0868373003e0154005816f030a152c40d405580b6007c01d818f00ca023c02a84f7013d0156001800d0002043417b808300ae075c02d803b003e01940c783730cc2009c09d803702aa02348c28147049618ac23c800500ee070c02a80ab028a0272047c05b003e015c08683730076063c0418661004e04ec01b8155028e019400181d7001a399c3158479000a01dc02a80ab033e1494730408d83e217e431a8e66809f035c027405b80020504086803b00020cec061804f84be027201dc041011a013c108800102ae03f47bb81c1008a031401d81110352059424080df218638fc75e901f1b11013e001811709ee05942fc804e80b3199c35780492822477a027c0410c6a120402781f11cbd015e001813e80a31654340808e808b00040868141067613dc04e401f8296007a021c13f005e) (ReplayFast.packedGroup 6 0xc02a8189001600140048001008200bc003816f0282152c04b84d102c203a400781ab02760c540ba400780120004020812100160014003816f0d4605040488023067203ba005c00902d900160048001000e0104001800b024200440b3800d000a050c0a4802f033a004c1d383b503d6020a009c167000600140a486a30da21d8408d80b5060e073c16b808303ae04fa006c01102ce0024020800b0242000c09a819909020594388810700190046000804f0005002e02080130022002a009c1670346053c001400b8012000400380030016003c01e80050319003e001805502ca05bc0b681890282025c01c400b80120004020802f0d46001c005808300520082005c041005e1a8c00581650019002e003800300160016002800e8017010401786a30012206c3f686d10ee22004000819d000604d40a1859928f2073c0ea801d05ba0a6412c864502da100c0f490f28013000400380410006015400f8167001600bc00a80170026006400d800903b6073c0438f2b1ec210e4041818d074e023a00dc14300061a8c00f816700360b5c041818d0b3220040018055031202540a0401b800601540c78143003e059c0e781ed0106063404793cf03a605bc03590448033000c003800b002a005c1db805d088203dc22c8109053d005e2d282670bce462c02e8482802b010400880150016001c020802f0d46503c3328003003e118402a818902de060407081ed032d0056020802f0d46007c0b3800300aa050c0a98013103600543dd81890302270409a401582a6050c020800b005e1a8c00f81670002000c02a86d11002206c3b087d90f7606240a082e9002a27040c04015808200bc00380030012073c18380b501ca12dc01483a701e9003600180550312034c0b7400b80820004003811f0046005c9b3801f0392059c3688761001602d4006400b80820004003811f0046005c9b3800b0006007c0e483b7003e059c40d800300aa12dc08d848b0d32063c0a881408017005c08f801f0082001c011808326ce059c0e4801b02ca006400a800b0b4a04b40ba809b01b9006e0209367010605c400d81768033059c001805501a6058a00bc11f000e000c24a80230422010400f81c902ce015400081bf031205bc0c5802f027e05040ba81810ace1a8ca328b5f0cca001c0e780b1002e0062011c003033212540c94021815a0076001805502b605ca00bc04b10422d7c7f580b105561e641c1863f019e10ba00ac167001604b404781d70119002e00180550306034c0be4007822e001c33a819100160054003800b02a6005c0c88675000601540d086af003e059c08f8041019200041a081c9031203440b7400b8006047c0608017000e064400f81670286047c020808326ce0634005801d05ba11ec0088806803b059c0e4809b279d005e08f80070082005c00e808326ce063400084f70322000c02a81a10286166c0b384471042206c91887c30806009409a8032803b030400140178006001c0c88675023e010402a8153002e032400083410242097c0b3802702260624070816e802f001c0c88675002b12040b2800b0c563b8a007c055026a06d4053800e800f045c000811f0006001c060805507a618ac00581a10006015400b818f00ca005200bc00300aa04d401581b50282003c8c280a7002e11ac329820f1ffe01e200ac01d1da5003e0da81da800f00040b28481023e000c02a83d300460104003860d00160d040c4816f0022068c0cc825f001e041c0694007800601541e98023023e068400382dd05c6097c0308035002a04fc0c0804b02e9001e001805502ca120408f83d300460684010807f005a0704018862b06821c340038eef006a074400a8e7500b60c6c18b8e290e623a8a01ac00300aa0622018c165090206840018055006100b608f800300aa0f4c016802280630074764402d80fa000c02a80cd01f61d0a010c1650902000c02a83d3034200b4010839d2112019c0188eef1ffe02a406d862b0dde4462018c1a1020609840544021823e000c02a83d3004607140de812b025e44340408031023600d4315802104ad00d61638136805b000c02a83d3004600b40e281bd221a020401881352aae079a018c1650902000c02a86ef031e12bc050402d82ca1204001805507a606841ce8067005a02bc76481d1030d00b684480030c56040c88c8fff07b5008e0d0800300aa14940cf848102ca3b1c00ec1d10311005e03d8f788007000c009c041002300bc093837506e6015c0ba40038022007c0b7806f02aa1a8400188210f5e004c0c4916f016a3df404c401382aa1a84037800302de206c3dd801100b200040a086b30026158c247935f07460544201813b05ce00c403981428027004402c8001028201bc0aa86a100061b443b0801f0012073c020802f01324fba008c10d02da0554008817502de1a84037800310361eec30288210f5e1fd441686d10ee2066c8b78001031205040d68016802305b4037801102aa1a8400186d10ee2004c02f8001028255540268ffc802705b40098001018d004e09f81550d42000c037816f002200d4176837b0d66024408e801d027600aa008c11f0022008c0aa81810ab21a84001816f005a000401f8141002605b418e8188805b000c0aa81810ab205bc35088210f5e020c03681890002004e001804102aa06042ac802f0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40222 : (runProg 6 (evenMask 217) (s40222,get4 s40222 0) p40222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h56 h63 h64 h66 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40222 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,Z5057,Z950,Z950⟩,⟨Z1839,(R (R Z5496 u56 56) u120 120),Z1839,Z1839⟩,⟨Z2660,Z7127,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4745,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1088,(R (R Z5187 u56 56) u120 120),Z1088,Z1088⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5698 u100 100),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2939 57),Z7639,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4859,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1300 28),Z5288,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2250,(R (R (R Z5799 u56 56) u112 112) u120 120),Z2250,Z2250⟩,Z3413⟩,⟨⟨(R u7 Z707 7),(R (R Z4949 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1571 63),Z5391,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6835,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3876,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u28 Z978 28),Z5080,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R (R Z5539 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2689 u56 56),Z7244,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4768,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨Z2145,Z5727,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7730,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z573,(R (R Z4880 u56 56) u120 120),Z573,Z573⟩,⟨Z1379,Z5313,Z1379,Z1379⟩,⟨(R (R Z2291 u112 112) u124 124),Z5824,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3470⟩,⟨⟨(R u71 Z746 71),(R (R Z4976 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5415 u56 56) u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6880,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1002,(R Z5129 u100 100),Z1002,Z1002⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5657 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2740 u61 61),Z7464,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z461 u2 2),Z4790,(R Z461 u2 2),(R Z461 u2 2)⟩,⟨(R u71 Z1169 71),(R Z5247 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z5748 u124 124),Z2198,Z2198⟩,⟨(R u28 Z3080 28),Z7812,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z620,(R Z4909 u100 100),Z620,Z620⟩,⟨(R u28 Z1403 28),Z5335,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2339,(R (R Z5857 u56 56) u120 120),Z2339,Z2339⟩,Z3521⟩,⟨⟨(R u96 Z796 96),Z5008,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1773,(R (R Z5452 u100 100) u124 124),Z1773,Z1773⟩,⟨Z2585,Z6898,Z2585,Z2585⟩,Z3738⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4637 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1049,Z5151,Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5676 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),Z7561,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z514,(R Z4824 u124 124),Z514,Z514⟩,⟨(R u96 Z1222 96),Z5268,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,(R (R Z5772 u112 112) u124 124),Z2233,Z2233⟩,⟨Z3326,Z7846,Z3326,Z3326⟩⟩,⟨⟨Z659,(R Z4930 u112 112),Z659,Z659⟩,⟨Z1487,(R (R Z5370 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2402,Z6749,Z2402,Z2402⟩,Z3570⟩,⟨⟨Z903,Z5031,Z903,Z903⟩,⟨Z1823,Z5473,Z1823,Z1823⟩,⟨Z2634,Z7029,Z2634,Z2634⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u81 81),Z5064,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1885,(R Z5504 u124 124),Z1885,Z1885⟩,⟨Z2664,Z7158,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z337 7),Z4751,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1099,(R Z5196 u100 100),Z1099,Z1099⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5703 u100 100) u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2946 57),Z7687,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4864,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1322,(R Z5293 u112 112),Z1322,Z1322⟩,⟨Z2254,(R Z5805 u124 124),Z2254,Z2254⟩,Z3427⟩,⟨⟨(R u7 Z716 7),Z4955,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1581 96),(R Z5397 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2469,Z6858,Z2469,Z2469⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z5086 u124 124),Z982,Z982⟩,⟨Z1936,(R Z5549 u124 124),Z1936,Z1936⟩,⟨Z2696,Z7273,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z370 71),Z4773,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R Z5732 u112 112),Z2159,Z2159⟩,⟨(R u57 Z3020 57),Z7787,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,(R (R (R Z4886 u56 56) u112 112) u120 120),Z581,Z581⟩,⟨Z1386,Z5318,Z1386,Z1386⟩,⟨Z2295,(R Z5830 u124 124),Z2295,Z2295⟩,Z3475⟩,⟨⟨Z754,(R Z4993 u100 100),Z754,Z754⟩,⟨Z1723,(R Z5424 u112 112),Z1723,Z1723⟩,⟨Z2560,Z6885,Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨Z247,(R (R Z4241 u56 56) u120 120),Z247,Z247⟩,⟨Z1009,(R Z5134 u100 100),Z1009,Z1009⟩,⟨(R u7 Z1986 7),(R (R Z5661 u100 100) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2758,Z7484,Z2758,Z2758⟩⟩,⟨⟨Z479,(R (R Z4796 u56 56) u120 120),Z479,Z479⟩,⟨(R u71 Z1175 71),(R (R Z5251 u100 100) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,Z5755,Z2210,Z2210⟩,⟨(R u62 Z3188 62),Z7825,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z629,(R Z4914 u112 112),Z629,Z629⟩,⟨(R u28 Z1410 28),(R Z5352 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5866 u56 56) u120 120) u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3534⟩,⟨⟨(R u1 Z814 1),Z5013,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z5458,Z1790,Z1790⟩,⟨(R (R Z2607 u118 118) u122 122),Z6928,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4681 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1064,(R Z5158 u112 112),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R Z5681 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2839 63),Z7566,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z519,(R Z4841 u100 100),Z519,Z519⟩,⟨(R u57 Z1239 57),Z5273,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,(R (R Z5780 u56 56) u120 120),Z2238,Z2238⟩,⟨Z3353,Z7851,Z3353,Z3353⟩⟩,⟨⟨Z675,(R Z4935 u124 124),Z675,Z675⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5375 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2408,Z6777,Z2408,Z2408⟩,Z3585⟩,⟨⟨(R u66 Z907 66),(R Z5036 u112 112),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨Z1827,(R (R Z5478 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2645,Z7034,Z2645,Z2645⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3861,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z970,Z5069,Z970,Z970⟩,⟨Z1899,(R Z5523 u100 100),Z1899,Z1899⟩,⟨Z2669,Z7167,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),Z4758,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z5200,Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z5711,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z7714,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4869 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5299,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2258,(R (R Z5811 u56 56) u120 120),Z2258,Z2258⟩,Z3441⟩,⟨⟨(R u7 Z723 7),Z4962,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z5403,Z1591,Z1591⟩,⟨(R Z2478 u64 64),Z6865,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3884,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z986,(R Z5095 u112 112),Z986,Z986⟩,⟨Z1949,(R (R (R Z5569 u56 56) u112 112) u120 120),Z1949,Z1949⟩,⟨(R (R Z2716 u100 100) u124 124),Z7288,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4778,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5223 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5736 u112 112) u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7793,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4892 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1390 u92 92),(R (R Z5324 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,(R (R (R Z5840 u56 56) u112 112) u120 120),Z2313,Z2313⟩,Z3498⟩,⟨⟨(R Z779 u32 32),(R Z4997 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1735 u2 2),(R Z5444 u100 100),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2566,Z6889,Z2566,Z2566⟩,Z3715⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4323 u100 100),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1018 u92 92),(R Z5141 u112 112),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1993 7),(R Z5666 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7508,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u66 Z483 66),Z4802,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R Z1205 u56 56),(R (R Z5256 u100 100) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2219,(R Z5761 u112 112),Z2219,Z2219⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7829,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4919 u124 124),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5356 u100 100) u112 112),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u62 Z2358 62),Z6685,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3548⟩,⟨⟨Z875,Z5017,Z875,Z875⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z5462 u124 124),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6978,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z5169 u56 56) u120 120),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2035,(R (R Z5688 u100 100) u112 112),Z2035,Z2035⟩,⟨Z2863,Z7607,Z2863,Z2863⟩⟩,⟨⟨Z538,(R Z4845 u100 100),Z538,Z538⟩,⟨(R u121 Z1268 121),(R Z5278 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R (R (R Z5786 u56 56) u120 120) u124 124),Z2242,Z2242⟩,Z3372⟩,⟨⟨Z680,Z4941,Z680,Z680⟩,⟨(R u62 Z1510 62),(R Z5380 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2415 63),Z6802,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3596⟩,⟨⟨(R Z912 u81 81),(R (R Z5040 u112 112) u124 124),(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z1831,Z5484,Z1831,Z1831⟩,⟨Z2649,Z7052,Z2649,Z2649⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3868,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z974,Z5074,Z974,Z974⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z5529 u56 56) u100 100) u120 120),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2680,Z7198,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z362 71),Z4762,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5205 u56 56) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5717,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z7725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,(R Z4874 u124 124),Z564,Z564⟩,⟨(R u28 Z1347 28),(R Z5305 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2262,(R Z5819 u112 112),Z2262,Z2262⟩,Z3452⟩,⟨⟨(R u71 Z739 71),Z4971,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5409 u56 56) u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 Z2512 57),Z6875,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩⟩,⟨⟨⟨Z166,(R Z4021 u112 112),Z166,Z166⟩,⟨(R u28 Z990 28),(R (R Z5112 u56 56) u120 120),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z5584 u56 56) u120 120) u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2723,Z7393,Z2723,Z2723⟩⟩,⟨⟨Z452,Z4784,Z452,Z452⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5743,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z3034 57),Z7803,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z598 u92 92),(R (R (R Z4901 u56 56) u120 120) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1396 28),Z5330,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2320 u61 61),(R (R (R Z5847 u56 56) u112 112) u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3505⟩,⟨⟨Z785,Z5002,Z785,Z785⟩,⟨(R u66 Z1757 66),(R Z5448 u100 100),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2579,Z6894,Z2579,Z2579⟩,Z3722⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R Z4487 u100 100) u112 112),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1023,(R Z5146 u124 124),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z5672 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2777 62),Z7553,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z489 u73 73),Z4809,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R u96 Z1210 96),Z5262,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2224,(R Z5768 u112 112),Z2224,Z2224⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7834,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,(R Z4925 u100 100),Z653,Z653⟩,⟨(R Z1470 u61 61),Z5363,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2365 62),Z6731,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3564⟩,⟨⟨(R Z887 u2 2),(R Z5022 u112 112),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1819,Z5468,Z1819,Z1819⟩,⟨Z2620,Z7017,Z2620,Z2620⟩,Z3778⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4739 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,(R (R Z5180 u56 56) u120 120),Z1078,Z1078⟩,⟨Z2052,(R Z5693 u100 100),Z2052,Z2052⟩,⟨(R Z2874 u120 120),Z7624,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z544 u67 67),Z4851,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1289 28),(R Z5283 u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2246,(R Z5794 u124 124),Z2246,Z2246⟩,Z3385⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4945 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1553,Z5385,Z1553,Z1553⟩,⟨(R (R Z2448 u112 112) u127 127),Z6810,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3611⟩,⟨⟨Z941,(R (R Z5048 u56 56) u120 120),Z941,Z941⟩,⟨Z1835,(R (R (R Z5491 u56 56) u112 112) u120 120),Z1835,Z1835⟩,⟨Z2656,Z7103,Z2656,Z2656⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z952,Z5059,Z952,Z952⟩,⟨Z1871,(R (R Z5500 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2661,Z7141,Z2661,Z2661⟩⟩,⟨⟨Z334,Z4747,Z334,Z334⟩,⟨Z1089,(R (R (R Z5190 u56 56) u120 120) u124 124),Z1089,Z1089⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R (R Z5699 u56 56) u100 100) u120 120),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2940 57),Z7678,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z551,Z4860,Z551,Z551⟩,⟨(R u28 Z1302 28),(R (R Z5289 u56 56) u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2251,(R (R Z5800 u112 112) u124 124),Z2251,Z2251⟩,Z3422⟩,⟨⟨(R u7 Z710 7),(R Z4950 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1572 63),Z5393,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2459,Z6837,Z2459,Z2459⟩,Z3644⟩⟩,⟨⟨⟨(R u66 Z87 66),Z3877,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u28 Z979 28),(R Z5081 u112 112),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,(R Z5540 u124 124),Z1925,Z1925⟩,⟨Z2690,Z7261,Z2690,Z2690⟩⟩,⟨⟨(R u71 Z367 71),Z4769,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5728,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7777,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z576,(R Z4881 u124 124),Z576,Z576⟩,⟨Z1381,(R Z5315 u100 100),Z1381,Z1381⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5825 u56 56) u120 120),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3471⟩,⟨⟨(R u71 Z748 71),(R Z4977 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5419 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z6881,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4143 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1003,(R (R Z5131 u100 100) u112 112),Z1003,Z1003⟩,⟨Z1977,(R Z5658 u100 100),Z1977,Z1977⟩,⟨(R Z2741 u61 61),Z7479,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z466 u2 2),Z4791,(R Z466 u2 2),(R Z466 u2 2)⟩,⟨(R u71 Z1171 71),(R Z5248 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R (R (R Z5750 u56 56) u120 120) u124 124),Z2204,Z2204⟩,⟨(R u28 Z3081 28),Z7813,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z621,Z4910,Z621,Z621⟩,⟨(R u28 Z1404 28),Z5336,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5858 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3524⟩,⟨⟨(R u96 Z798 96),(R (R Z5009 u56 56) u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨Z2586,Z6899,Z2586,Z2586⟩,Z3739⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4639 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z5153,Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),Z7562,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z515,(R Z4838 u100 100),Z515,Z515⟩,⟨(R u96 Z1225 96),Z5269,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2235,Z5775,Z2235,Z2235⟩,⟨Z3328,Z7848,Z3328,Z3328⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨Z1490,(R Z5371 u124 124),Z1490,Z1490⟩,⟨(R u63 Z2404 63),Z6760,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3581⟩,⟨⟨(R u66 Z904 66),Z5032,(R u66 Z904 66),(R u66 Z904 66)⟩,⟨Z1824,(R Z5474 u112 112),Z1824,Z1824⟩,⟨Z2637,Z7031,Z2637,Z2637⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u81 81),Z5065,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1893,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1893,Z1893⟩,⟨Z2665,Z7163,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z4752,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1100,Z5197,Z1100,Z1100⟩,⟨Z2083,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7701,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z555,(R (R Z4865 u56 56) u120 120),Z555,Z555⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5294 u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2255,Z5807,Z2255,Z2255⟩,Z3428⟩,⟨⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1582 96),(R Z5398 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2472,Z6859,Z2472,Z2472⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R Z5090 u100 100),Z983,Z983⟩,⟨Z1937,(R Z5557 u124 124),Z1937,Z1937⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7283,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z386,Z4774,Z386,Z386⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,(R Z5733 u112 112),Z2161,Z2161⟩,⟨(R u57 Z3021 57),Z7788,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z585,(R (R Z4887 u112 112) u124 124),Z585,Z585⟩,⟨Z1387,Z5319,Z1387,Z1387⟩,⟨Z2304,(R (R Z5832 u56 56) u120 120),Z2304,Z2304⟩,Z3489⟩,⟨⟨Z758,(R Z4994 u100 100),Z758,Z758⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨Z2561,Z6886,Z2561,Z2561⟩,Z3710⟩⟩,⟨⟨⟨Z267,(R (R Z4243 u56 56) u120 120),Z267,Z267⟩,⟨Z1012,(R (R (R Z5135 u56 56) u100 100) u120 120),Z1012,Z1012⟩,⟨(R u7 Z1987 7),(R Z5663 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2761,Z7486,Z2761,Z2761⟩⟩,⟨⟨(R u66 Z480 66),(R Z4797 u124 124),(R u66 Z480 66),(R u66 Z480 66)⟩,⟨Z1177,(R Z5252 u100 100),Z1177,Z1177⟩,⟨Z2212,Z5757,Z2212,Z2212⟩,⟨(R u62 Z3191 62),Z7826,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z635,Z4915,Z635,Z635⟩,⟨(R u28 Z1414 28),(R Z5353 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2351 62),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3545⟩,⟨⟨(R u1 Z817 1),(R Z5014 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5459,Z1791,Z1791⟩,⟨(R (R Z2608 u118 118) u122 122),Z6942,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4683 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z5162 u56 56) u120 120),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u71 Z2023 71),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2840 63),Z7584,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z525,(R (R Z4842 u100 100) u112 112),Z525,Z525⟩,⟨(R u57 Z1242 57),(R (R Z5274 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z5781 u124 124),Z2239,Z2239⟩,⟨Z3355,Z7852,Z3355,Z3355⟩⟩,⟨⟨Z677,Z4937,Z677,Z677⟩,⟨(R (R Z1498 u94 94) u125 125),Z5376,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2409 63),Z6789,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3586⟩,⟨⟨Z908,(R Z5037 u112 112),Z908,Z908⟩,⟨Z1828,(R Z5479 u124 124),Z1828,Z1828⟩,⟨Z2646,Z7038,Z2646,Z2646⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3862,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z971,(R (R Z5070 u56 56) u120 120),Z971,Z971⟩,⟨Z1900,(R Z5524 u100 100),Z1900,Z1900⟩,⟨Z2670,Z7168,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z342 7),Z4759,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z5201 u112 112),Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z5713,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z7719,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4871,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1341,(R (R Z5300 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2259,(R Z5812 u124 124),Z2259,Z2259⟩,Z3443⟩,⟨⟨(R u7 Z725 7),(R (R Z4963 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),Z5404,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2480 u64 64),Z6867,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3885,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u28 Z987 28),Z5096,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1950,(R (R Z5570 u112 112) u124 124),Z1950,Z1950⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7303,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z401 1),Z4780,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),Z5225,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5739,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7798,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4895 u56 56) u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1391 u92 92),(R Z5325 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2316 u61 61),(R (R Z5841 u112 112) u124 124),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3500⟩,⟨⟨(R Z781 u32 32),(R Z4998 u100 100),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1736 u2 2),(R Z5445 u100 100),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2570,Z6890,Z2570,Z2570⟩,Z3716⟩⟩,⟨⟨⟨Z287,(R (R Z4357 u56 56) u120 120),Z287,Z287⟩,⟨(R Z1020 u92 92),Z5142,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1995 7),(R Z5668 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7518,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u66 Z484 66),Z4803,(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5258,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2220,Z5764,Z2220,Z2220⟩,⟨(R u63 Z3231 63),Z7830,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4921,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1447,(R Z5357 u100 100),Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z6713,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3550⟩,⟨⟨Z877,(R (R Z5018 u56 56) u120 120),Z877,Z877⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z5465,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2613,Z6987,Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4734,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z5172 u112 112),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2041,(R (R Z5689 u100 100) u112 112),Z2041,Z2041⟩,⟨Z2864,Z7608,Z2864,Z2864⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R (R Z4846 u56 56) u100 100) u120 120),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u121 Z1274 121),Z5279,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,(R Z5789 u112 112),Z2243,Z2243⟩,Z3373⟩,⟨⟨Z683,Z4942,Z683,Z683⟩,⟨(R u62 Z1518 62),Z5382,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2423,Z6803,Z2423,Z2423⟩,Z3606⟩,⟨⟨Z917,Z5043,Z917,Z917⟩,⟨Z1832,(R (R Z5485 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2651,Z7064,Z2651,Z2651⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3873,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u28 Z975 28),(R Z5076 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z5530 u100 100) u124 124),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2681,Z7199,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z363 71),Z4764,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5206 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R (R Z5722 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7727,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4876 u112 112),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),(R (R Z5307 u56 56) u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2272,(R (R (R Z5820 u56 56) u112 112) u120 120),Z2272,Z2272⟩,Z3454⟩,⟨⟨(R u71 Z740 71),(R Z4972 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5410 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 Z2518 57),Z6876,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z4023 u112 112),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z997,(R Z5113 u124 124),Z997,Z997⟩,⟨(R Z1973 u118 118),(R Z5654 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2725,Z7395,Z2725,Z2725⟩⟩,⟨⟨Z453,Z4785,Z453,Z453⟩,⟨(R u71 Z1163 71),Z5231,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R (R Z5744 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z7808,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨(R u28 Z1397 28),Z5332,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2332,(R (R Z5848 u112 112) u124 124),Z2332,Z2332⟩,Z3506⟩,⟨⟨(R u96 Z787 96),Z5003,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u66 Z1758 66),(R Z5449 u100 100),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2581,Z6895,Z2581,Z2581⟩,Z3733⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1032,Z5148,Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R (R Z5673 u100 100) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2780 62),Z7557,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z493,(R (R Z4810 u56 56) u120 120),Z493,Z493⟩,⟨(R u96 Z1213 96),Z5264,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2226,(R Z5769 u112 112),Z2226,Z2226⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7843,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨(R Z1472 u61 61),Z5365,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2367 62),Z6733,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3566⟩,⟨⟨(R Z888 u2 2),(R (R Z5026 u56 56) u120 120),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1820,Z5469,Z1820,Z1820⟩,⟨Z2621,Z7018,Z2621,Z2621⟩,Z3780⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4741,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R Z5181 u124 124),Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R Z5694 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7625,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z4852 u112 112),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1290 28),(R Z5285 u112 112),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2247,(R Z5796 u112 112),Z2247,Z2247⟩,Z3386⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4946,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),(R (R Z5387 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2449 u112 112),Z6813,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3613⟩,⟨⟨Z942,(R (R Z5051 u56 56) u120 120),Z942,Z942⟩,⟨Z1836,(R (R Z5492 u112 112) u124 124),Z1836,Z1836⟩,⟨Z2657,Z7106,Z2657,Z2657⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,(R Z5061 u100 100),Z961,Z961⟩,⟨Z1873,(R Z5501 u124 124),Z1873,Z1873⟩,⟨Z2662,Z7144,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4748 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5700 u100 100) u124 124),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2941 57),Z7679,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4861 u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1305,(R Z5290 u124 124),Z1305,Z1305⟩,⟨Z2252,Z5803,Z2252,Z2252⟩,Z3424⟩,⟨⟨(R u7 Z713 7),Z4952,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u32 32),(R (R Z5394 u56 56) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,Z6852,Z2461,Z2461⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5082,Z980,Z980⟩,⟨Z1928,(R Z5544 u112 112),Z1928,Z1928⟩,⟨(R Z2691 u56 56),Z7263,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4770,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2154,(R (R Z5729 u56 56) u120 120),Z2154,Z2154⟩,⟨Z3018,Z7778,Z3018,Z3018⟩⟩,⟨⟨Z577,(R Z4883 u112 112),Z577,Z577⟩,⟨Z1384,Z5316,Z1384,Z1384⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z5828,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3472⟩,⟨⟨(R u71 Z749 71),(R Z4991 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),Z5420,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2544 121),Z6883,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4177 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1006,(R Z5132 u100 100),Z1006,Z1006⟩,⟨(R u7 Z1981 7),(R Z5659 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2744 u61 61),Z7481,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u66 Z477 66),(R Z4792 u112 112),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R u71 Z1172 71),(R Z5249 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z5753,Z2207,Z2207⟩,⟨(R u28 Z3091 28),Z7815,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z625,Z4911,Z625,Z625⟩,⟨(R u28 Z1408 28),(R (R Z5337 u56 56) u120 120),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5860 u56 56) u120 120) u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3528⟩,⟨⟨(R u96 Z801 96),(R Z5010 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1788,Z5456,Z1788,Z1788⟩,⟨Z2589,Z6900,Z2589,Z2589⟩,Z3741⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4665 u112 112) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,(R (R Z5154 u56 56) u120 120),Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R (R Z5678 u100 100) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z7563,Z2825,Z2825⟩⟩,⟨⟨Z517,(R Z4839 u100 100),Z517,Z517⟩,⟨(R Z1231 u120 120),(R Z5270 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2236,(R (R Z5776 u56 56) u120 120),Z2236,Z2236⟩,⟨Z3337,Z7849,Z3337,Z3337⟩⟩,⟨⟨Z664,Z4933,Z664,Z664⟩,⟨(R (R Z1495 u94 94) u125 125),Z5373,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2405,Z6761,Z2405,Z2405⟩,Z3582⟩,⟨⟨Z905,(R (R Z5033 u56 56) u120 120),Z905,Z905⟩,⟨Z1825,Z5475,Z1825,Z1825⟩,⟨Z2642,Z7032,Z2642,Z2642⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3859,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z968 u67 67),(R Z5066 u112 112),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1895,(R Z5521 u100 100),Z1895,Z1895⟩,⟨Z2666,Z7164,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z339 7),Z4753,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1101,Z5198,Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z5709,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7707,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4866 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2256,(R (R Z5808 u56 56) u120 120),Z2256,Z2256⟩,Z3430⟩,⟨⟨(R u7 Z720 7),Z4958,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1584 96),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2475 u64 64),Z6861,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3656⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u28 Z984 28),Z5091,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1945,(R Z5559 u112 112),Z1945,Z1945⟩,⟨(R (R Z2714 u120 120) u124 124),Z7285,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4776,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,(R Z5734 u112 112),Z2162,Z2162⟩,⟨(R u57 Z3022 57),Z7791,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,Z4890,Z587,Z587⟩,⟨(R Z1388 u92 92),(R Z5320 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2308,(R Z5833 u124 124),Z2308,Z2308⟩,Z3491⟩,⟨⟨Z771,(R (R Z4995 u100 100) u112 112),Z771,Z771⟩,⟨Z1726,(R (R Z5428 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2563,Z6887,Z2563,Z2563⟩,Z3712⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z4301 u56 56) u120 120),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1015,(R (R Z5136 u100 100) u124 124),Z1015,Z1015⟩,⟨(R u7 Z1990 7),(R Z5664 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2764,Z7497,Z2764,Z2764⟩⟩,⟨⟨(R u66 Z481 66),Z4799,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨Z1182,(R Z5254 u100 100),Z1182,Z1182⟩,⟨Z2214,(R (R Z5758 u56 56) u120 120),Z2214,Z2214⟩,⟨(R u62 Z3192 62),Z7827,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z641,Z4917,Z641,Z641⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5354 u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2354 62),Z6029,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3546⟩,⟨⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,Z5460,Z1808,Z1808⟩,⟨(R Z2610 u122 122),Z6955,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4699 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5163 u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2024,(R (R Z5685 u100 100) u124 124),Z2024,Z2024⟩,⟨(R u63 Z2843 63),Z7586,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z526,(R Z4843 u100 100),Z526,Z526⟩,⟨(R u57 Z1248 57),(R Z5275 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,(R (R Z5783 u56 56) u120 120),Z2240,Z2240⟩,Z3357⟩,⟨⟨Z678,Z4938,Z678,Z678⟩,⟨(R u62 Z1507 62),Z5377,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2411 63),Z6790,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3589⟩,⟨⟨(R u66 Z909 66),(R Z5038 u112 112),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1829,(R Z5481 u112 112),Z1829,Z1829⟩,⟨Z2647,Z7049,Z2647,Z2647⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3863,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u28 Z972 28),(R Z5071 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1905,(R (R Z5525 u100 100) u112 112),Z1905,Z1905⟩,⟨Z2674,Z7169,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z343 7),Z4760,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5202,Z1114,Z1114⟩,⟨(R u57 Z2102 57),(R (R Z5714 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),Z7723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4872,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1344 28),(R Z5301 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2260,(R (R (R Z5814 u56 56) u120 120) u124 124),Z2260,Z2260⟩,Z3446⟩,⟨⟨(R u71 Z733 71),(R Z4964 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1640 96),(R (R Z5405 u56 56) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,Z6872,Z2507,Z2507⟩,Z3672⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3979,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u28 Z988 28),(R (R Z5099 u56 56) u120 120),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1951,(R (R Z5574 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7304,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z440,(R (R Z4781 u56 56) u120 120),Z440,Z440⟩,⟨(R u7 Z1149 7),Z5226,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),(R (R Z5740 u56 56) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3032 57),Z7799,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4898 u56 56) u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1392 u92 92),(R Z5328 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2318 u61 61),(R (R (R Z5844 u56 56) u112 112) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3501⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4999 u56 56) u100 100) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1755,(R Z5446 u100 100),Z1755,Z1755⟩,⟨Z2572,Z6892,Z2572,Z2572⟩,Z3718⟩⟩,⟨⟨⟨Z288,(R (R Z4359 u56 56) u120 120),Z288,Z288⟩,⟨(R Z1021 u92 92),Z5144,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1996 7),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7535,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z485,(R Z4806 u112 112),Z485,Z485⟩,⟨(R (R Z1207 u32 32) u56 56),Z5260,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2222,(R (R Z5765 u56 56) u120 120),Z2222,Z2222⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7832,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4922,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1461,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z6727,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3551⟩,⟨⟨Z879,(R Z5019 u124 124),Z879,Z879⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5466 u112 112),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2616,Z6988,Z2616,Z2616⟩,Z3775⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4735,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R (R (R Z5175 u56 56) u112 112) u120 120),Z1076,Z1076⟩,⟨Z2045,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z2045,Z2045⟩,⟨(R (R Z2872 u120 120) u127 127),Z7613,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z4847 u100 100) u124 124),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5281,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2244,Z5790,Z2244,Z2244⟩,Z3375⟩,⟨⟨Z689,Z4943,Z689,Z689⟩,⟨(R u62 Z1519 62),(R Z5383 u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2438,Z6804,Z2438,Z2438⟩,Z3609⟩,⟨⟨Z938,(R (R Z5044 u56 56) u120 120),Z938,Z938⟩,⟨Z1833,(R Z5486 u124 124),Z1833,Z1833⟩,⟨Z2652,Z7078,Z2652,Z2652⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3874,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z976,Z5077,Z976,Z976⟩,⟨(R (R Z1922 u69 69) u97 97),Z5534,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2682,Z7211,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4765 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5208,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5723 u124 124),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7728,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4877,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1358,(R Z5308 u124 124),Z1358,Z1358⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5821 u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3456⟩,⟨⟨(R u71 Z742 71),Z4973,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5412 u56 56) u120 120),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u57 Z2524 57),Z6878,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3690⟩⟩,⟨⟨⟨Z184,Z4033,Z184,Z184⟩,⟨Z999,(R Z5127 u100 100),Z999,Z999⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5655 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2731,Z7397,Z2731,Z2731⟩⟩,⟨⟨Z456,(R Z4787 u100 100),Z456,Z456⟩,⟨(R u71 Z1165 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z5745 u124 124),Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z7809,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,Z4905,Z609,Z609⟩,⟨(R u28 Z1398 28),(R Z5333 u112 112),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2334,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z2334,Z2334⟩,Z3517⟩,⟨⟨(R u96 Z790 96),(R Z5005 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z5450 u100 100),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2582,Z6896,Z2582,Z2582⟩,Z3735⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1046,Z5149,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5674 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2781 62),Z7558,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z500,(R Z4811 u124 124),Z500,Z500⟩,⟨(R u96 Z1219 96),(R (R Z5265 u56 56) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2228,(R Z5770 u112 112),Z2228,Z2228⟩,⟨Z3318,Z7844,Z3318,Z3318⟩⟩,⟨⟨Z655,Z4928,Z655,Z655⟩,⟨Z1484,(R Z5366 u112 112),Z1484,Z1484⟩,⟨(R u62 Z2368 62),Z6744,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3568⟩,⟨⟨Z901,(R Z5027 u124 124),Z901,Z901⟩,⟨Z1821,(R (R Z5470 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2623,Z7027,Z2623,Z2623⟩,Z3782⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4743,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1081,(R (R Z5184 u56 56) u120 120),Z1081,Z1081⟩,⟨(R Z2054 u56 56),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7626,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z546,(R (R Z4856 u56 56) u120 120),Z546,Z546⟩,⟨(R u28 Z1291 28),Z5286,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,(R Z5797 u112 112),Z2248,Z2248⟩,Z3388⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4947,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 Z1568 63),(R Z5388 u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6814,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3620⟩,⟨⟨Z943,(R Z5052 u124 124),Z943,Z943⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨Z2658,Z7114,Z2658,Z2658⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u81 81),Z5063,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1879,(R (R Z5503 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2663,Z7155,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z336 7),(R Z4749 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1098,Z5194,Z1098,Z1098⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z5702 u56 56) u100 100) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2945 57),Z7683,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,Z4862,Z553,Z553⟩,⟨Z1313,(R Z5292 u112 112),Z1313,Z1313⟩,⟨Z2253,(R (R Z5804 u56 56) u120 120),Z2253,Z2253⟩,Z3425⟩,⟨⟨(R u7 Z714 7),(R Z4954 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1580 96),(R Z5395 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2463,Z6856,Z2463,Z2463⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5085 u56 56) u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R (R Z5548 u56 56) u120 120),Z1931,Z1931⟩,⟨(R Z2692 u56 56),Z7270,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4772 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R Z5215 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,(R Z5730 u124 124),Z2157,Z2157⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7783,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z579,(R Z4884 u112 112),Z579,Z579⟩,⟨Z1385,Z5317,Z1385,Z1385⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z5829 u56 56) u120 120),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3473⟩,⟨⟨(R u71 Z751 71),(R Z4992 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R (R Z2556 u81 81) u97 97),Z6884,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4179 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1008,(R Z5133 u100 100),Z1008,Z1008⟩,⟨(R u7 Z1984 7),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2757,Z7483,Z2757,Z2757⟩⟩,⟨⟨Z478,Z4793,Z478,Z478⟩,⟨(R u71 Z1174 71),(R Z5250 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,(R Z5754 u112 112),Z2209,Z2209⟩,⟨(R Z3092 u64 64),Z7823,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z628,Z4913,Z628,Z628⟩,⟨(R u28 Z1409 28),(R Z5338 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5863 u56 56) u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R Z806 u112 112),Z5012,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1789,(R Z5457 u112 112),Z1789,Z1789⟩,⟨Z2602,Z6913,Z2602,Z2602⟩,Z3754⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4667 u112 112) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,(R Z5155 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2021 71),(R (R Z5680 u100 100) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2836 63),Z7564,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z518,(R Z4840 u100 100),Z518,Z518⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨Z2237,(R Z5777 u124 124),Z2237,Z2237⟩,⟨Z3351,Z7850,Z3351,Z3351⟩⟩,⟨⟨Z669,(R (R Z4934 u56 56) u120 120),Z669,Z669⟩,⟨(R (R Z1496 u94 94) u125 125),Z5374,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z6762,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3583⟩,⟨⟨(R u66 Z906 66),(R Z5034 u124 124),(R u66 Z906 66),(R u66 Z906 66)⟩,⟨Z1826,Z5476,Z1826,Z1826⟩,⟨Z2643,Z7033,Z2643,Z2643⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3860,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z969 u67 67) u81 81),Z5067,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1897,(R Z5522 u100 100),Z1897,Z1897⟩,⟨Z2668,Z7165,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),(R Z4756 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1102,Z5199,Z1102,Z1102⟩,⟨(R u57 Z2089 57),(R Z5710 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7710,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,Z4868,Z557,Z557⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5296 u112 112) u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2257,(R Z5809 u124 124),Z2257,Z2257⟩,Z3437⟩,⟨⟨(R u7 Z722 7),(R Z4959 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1585 96),(R (R Z5401 u112 112) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2477 u64 64),Z6864,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3661⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,⟨(R u28 Z985 28),Z5092,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1948,(R Z5564 u124 124),Z1948,Z1948⟩,⟨(R (R Z2715 u100 100) u120 120),Z7287,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4777 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z5220 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R (R (R Z5735 u56 56) u112 112) u120 120),Z2164,Z2164⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7792,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z590,(R (R Z4891 u56 56) u120 120),Z590,Z590⟩,⟨(R Z1389 u92 92),Z5321,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,(R (R (R Z5835 u56 56) u120 120) u124 124),Z2310,Z2310⟩,Z3495⟩,⟨⟨Z776,(R Z4996 u100 100),Z776,Z776⟩,⟨Z1729,(R Z5443 u100 100),Z1729,Z1729⟩,⟨Z2564,Z6888,Z2564,Z2564⟩,Z3713⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z4303 u56 56) u120 120),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1017 u92 92),Z5138,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1992 7),(R (R Z5665 u100 100) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7499,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z482,(R Z4801 u100 100),Z482,Z482⟩,⟨(R Z1203 u32 32),(R (R (R Z5255 u56 56) u100 100) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2217,(R Z5759 u124 124),Z2217,Z2217⟩,⟨(R u62 Z3193 62),Z7828,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z4918 u56 56) u120 120),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5355 u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2356 62),Z6081,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3547⟩,⟨⟨Z864,Z5016,Z864,Z864⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R Z5461 u56 56) u120 120),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6957,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z4721 u56 56) u120 120) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u69 69),(R Z5165 u112 112),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2030,(R (R Z5687 u100 100) u112 112),Z2030,Z2030⟩,⟨(R Z2848 u56 56),Z7603,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z529,(R Z4844 u100 100),Z529,Z529⟩,⟨(R u121 Z1265 121),Z5277,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,(R Z5784 u124 124),Z2241,Z2241⟩,Z3359⟩,⟨⟨Z679,(R Z4940 u100 100),Z679,Z679⟩,⟨(R u62 Z1509 62),(R (R Z5379 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2413 63),Z6793,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3591⟩,⟨⟨(R u66 Z910 66),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1830,Z5482,Z1830,Z1830⟩,⟨Z2648,Z7050,Z2648,Z2648⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3866,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z973,Z5073,Z973,Z973⟩,⟨Z1911,(R Z5526 u100 100),Z1911,Z1911⟩,⟨Z2675,Z7170,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z344 7),(R Z4761 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1123 u94 94),Z5204,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5715 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7724,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4873 u56 56) u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),(R (R Z5304 u56 56) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,(R Z5818 u112 112),Z2261,Z2261⟩,Z3451⟩,⟨⟨(R u71 Z736 71),Z4969,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5406 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 Z2509 57),Z6874,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4003 u100 100),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z989,(R Z5100 u124 124),Z989,Z989⟩,⟨Z1957,(R Z5582 u124 124),Z1957,Z1957⟩,⟨Z2719,Z7392,Z2719,Z2719⟩⟩,⟨⟨Z450,(R Z4782 u124 124),Z450,Z450⟩,⟨(R u71 Z1158 71),(R Z5228 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5741 u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3033 57),Z7801,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4899 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1393,Z5329,Z1393,Z1393⟩,⟨(R Z2319 u61 61),(R (R Z5845 u112 112) u124 124),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3503⟩,⟨⟨(R Z784 u32 32),(R (R Z5000 u100 100) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u66 Z1756 66),(R (R Z5447 u100 100) u112 112),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2576,Z6893,Z2576,Z2576⟩,Z3719⟩⟩,⟨⟨⟨Z289,(R (R Z4485 u100 100) u112 112),Z289,Z289⟩,⟨(R Z1022 u92 92),(R (R Z5145 u56 56) u120 120),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1997 7),(R (R Z5670 u100 100) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2771 u125 125),Z7548,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u66 Z486 66),Z4807,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5261 u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2223,(R Z5766 u124 124),Z2223,Z2223⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7833,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4923,Z652,Z652⟩,⟨(R Z1469 u61 61),(R (R Z5361 u100 100) u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2364 62),Z6729,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3563⟩,⟨⟨Z882,Z5021,Z882,Z882⟩,⟨(R (R Z1817 u67 67) u97 97),Z5467,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2619,Z7005,Z2619,Z2619⟩,Z3776⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4736,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R (R Z5176 u112 112) u124 124),Z1077,Z1077⟩,⟨Z2048,(R (R (R Z5691 u100 100) u112 112) u124 124),Z2048,Z2048⟩,⟨(R (R Z2873 u120 120) u127 127),Z7623,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4849,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1288,(R (R Z5282 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2245,(R (R Z5793 u56 56) u120 120),Z2245,Z2245⟩,Z3382⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4944,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),Z5384,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2440,Z6807,Z2440,Z2440⟩,Z3610⟩,⟨⟨Z940,(R Z5045 u124 124),Z940,Z940⟩,⟨Z1834,(R Z5488 u112 112),Z1834,Z1834⟩,⟨Z2655,Z7091,Z2655,Z2655⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3875,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z977,Z5078,Z977,Z977⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5535 u112 112),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2686,Z7225,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z365 71),(R Z4766 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5210 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,(R Z5725 u112 112),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7729,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z568,Z4879,Z568,Z568⟩,⟨Z1378,(R (R (R Z5310 u56 56) u120 120) u124 124),Z1378,Z1378⟩,⟨(R (R Z2290 u100 100) u112 112),Z5823,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),Z4975,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5413 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),Z6879,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4053,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1000,(R Z5128 u100 100),Z1000,Z1000⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5656 u100 100) u112 112),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2735,Z7463,Z2735,Z2735⟩⟩,⟨⟨Z459,Z4789,Z459,Z459⟩,⟨(R u71 Z1167 71),(R Z5233 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R (R Z5747 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u121 Z3060 121),Z7810,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z615,Z4907,Z615,Z615⟩,⟨(R u28 Z1402 28),Z5334,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2336,(R (R Z5854 u56 56) u120 120),Z2336,Z2336⟩,Z3519⟩,⟨⟨Z795,Z5006,Z795,Z795⟩,⟨Z1765,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1765,Z1765⟩,⟨Z2584,Z6897,Z2584,Z2584⟩,Z3737⟩⟩,⟨⟨⟨Z293,(R (R Z4541 u56 56) u120 120),Z293,Z293⟩,⟨Z1047,(R Z5150 u112 112),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R Z5675 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2789 62),Z7559,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z503,(R (R Z4823 u56 56) u120 120),Z503,Z503⟩,⟨Z1220,(R Z5266 u124 124),Z1220,Z1220⟩,⟨Z2230,(R (R (R Z5771 u56 56) u112 112) u120 120),Z2230,Z2230⟩,⟨Z3323,Z7845,Z3323,Z3323⟩⟩,⟨⟨Z657,Z4929,Z657,Z657⟩,⟨Z1485,Z5369,Z1485,Z1485⟩,⟨Z2401,Z6746,Z2401,Z2401⟩,Z3569⟩,⟨⟨(R u66 Z902 66),(R Z5029 u112 112),(R u66 Z902 66),(R u66 Z902 66)⟩,⟨Z1822,(R Z5471 u124 124),Z1822,Z1822⟩,⟨Z2632,Z7028,Z2632,Z2632⟩,Z3783⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4744 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R Z5185 u124 124),Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R (R Z5696 u100 100) u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2877 u127 127),Z7628,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z547,(R Z4857 u124 124),Z547,Z547⟩,⟨(R u28 Z1299 28),Z5287,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2249,(R Z5798 u112 112),Z2249,Z2249⟩,Z3390⟩,⟨⟨Z705,Z4948,Z705,Z705⟩,⟨(R u63 Z1569 63),(R Z5390 u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6816,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3633⟩,⟨⟨Z948,(R (R (R Z5054 u56 56) u120 120) u124 124),Z948,Z948⟩,⟨Z1838,Z5495,Z1838,Z1838⟩,⟨Z2659,Z7124,Z2659,Z2659⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40222 ok40222)
