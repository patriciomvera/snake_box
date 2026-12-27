import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s42490 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131407411994831) (lf 6125057707475405668378) (lf 90117)) (node (lf 990878240020267148) (lf 3408241) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1432179320012783646) (lf 9150638988642703196188) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9076798002144061472918) (lf 9150593983432754987092) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 81000834017446539126980612) (lf 2023543) (lf 8781560015069509140550) (lf 81000834017446539126980612)) (node (lf 3557138469) (lf 123157517230176) (lf 3557138469) (lf 3557138469)) (node (lf 12027736550504854511622) (lf 963870387895713844) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 14832853205) (lf 747680009770287126) (lf 14832853205) (lf 14832853205))) (node (node (lf 12013756563) (lf 3326221) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 963870386016665624) (lf 129205167022243) (lf 129205167022243)) (node (lf 59928820162629) (lf 1035930181091246138) (lf 59928820162629) (lf 59928820162629)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214797333) (lf 3293511) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026328720) (lf 7527082315773431414812) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085556881) (lf 8265105217603160948794) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145191) (lf 8559964871516177481748) (lf 16175145191) (lf 16175145191)))) (node (node (node (lf 1335431) (lf 132507192107217) (lf 8560262115688654241824) (lf 1335431)) (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (node (lf 12819243169) (lf 963870387358842924) (lf 12819243169) (lf 12819243169)) (node (lf 119311441764505) (lf 9150593984532266614870) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 385035) (lf 8121032793) (lf 385035) (lf 385035)) (node (lf 8412526040113556504708) (lf 1117009264881107028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027382921) (lf 8855274923874838855732) (lf 14027382921) (lf 14027382921)) (node (lf 12913148743045081579550) (lf 6124949611188743929864) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 117110136283283) (lf 3244315) (lf 117110136283283) (lf 117110136283283)) (node (lf 90673421238059478307651596) (lf 8043699234030272217112) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 1026937275487649876) (lf 130306155323533) (lf 130306155323533)) (node (lf 9003074085041039229092) (lf 8560181037701221892104) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 119307817394325) (lf 3375445) (lf 119307817394325) (lf 119307817394325)) (node (lf 93091568025196665124454420) (lf 1035927980323160092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 9150611983537613340730) (lf 14430134467) (lf 14430134467)) (node (lf 130307900137643) (lf 6494001592850987663380) (lf 130307900137643) (lf 130307900137643)))) (node (node (node (lf 10000343173) (lf 958515) (lf 8560054953404329705510) (lf 10000343173)) (node (lf 88521357631641) (lf 100065758871563) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235342531) (lf 8412634126500250615852) (lf 15235342531) (lf 15235342531)) (node (lf 1794139) (lf 9150621008329054142554) (lf 1794139) (lf 1794139))) (node (node (lf 927837191354318982) (lf 892989) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7046750245) (lf 1117021358502264843) (lf 7046750245) (lf 7046750245)) (node (lf 1044949476048404616) (lf 8043744285419708792884) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1843297) (lf 6272568599774962565128) (lf 1843297) (lf 1843297))) (node (node (lf 7822230220957885309060) (lf 3260711) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1062946280693858444) (lf 8412679151501408124952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 1080983769551077466) (lf 7449731147) (lf 7449731147)) (node (lf 131407277777095) (lf 7231790286609372577804) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 120407194837147) (lf 3539291) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989974220062870) (lf 8633995046589074866204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307415701) (lf 8265123241897275113548) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194637) (lf 6125039690877872898070) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 1368199) (lf 2023651) (lf 8560262118987189125158) (lf 1368199)) (node (lf 8264866511433774596240) (lf 100067101958188) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377182403) (lf 9150566939844758159404) (lf 125908377182403) (lf 125908377182403)) (node (lf 999920078253867162) (lf 9150639028225121796196) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 14026940553) (lf 3195139) (lf 14026940553) (lf 14026940553)) (node (lf 860169) (lf 7895981166252251250712) (lf 860169) (lf 860169)) (node (lf 129207314784459) (lf 8486529193584326639668) (lf 129207314784459) (lf 129207314784459)) (node (lf 123709890961569) (lf 7969714090555602108424) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7895918115861830975622) (lf 3473723) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 9150620972045170425880) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 1117024661198012528) (lf 62128917192781) (lf 62128917192781)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 33537051025429) (lf 3359079) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911276715) (lf 8412697168098940895260) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441748167) (lf 9150666036628746534988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1957999) (lf 8781397859094644441110) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 155659) (lf 16040911055) (lf 8560054946807259938842) (lf 155659)) (node (lf 2214846487) (lf 3506545) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 66526426882133) (lf 8634112170965712289876) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 112711552868493) (lf 2040055) (lf 8781695123058330501190) (lf 112711552868493)) (node (lf 55528894341157) (lf 128655075369066) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 1035927981933772852) (lf 15503777987) (lf 15503777987)) (node (lf 15101305037) (lf 1103475378200330276) (lf 15101305037) (lf 15101305037))) (node (node (lf 46730922074131) (lf 3260687) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944578930204834) (lf 1035927980054724632) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939107644646129676) (lf 954875283403079756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8634112179769926238370) (lf 6494019600652427411464) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5972893717) (lf 3244363) (lf 5972893717) (lf 5972893717)) (node (lf 12550840499) (lf 8412526031313100505116) (lf 12550840499) (lf 12550840499)) (node (lf 16174948497) (lf 8265123232001670463546) (lf 16174948497) (lf 16174948497)) (node (lf 16712081641) (lf 7305604288900155785236) (lf 16712081641) (lf 16712081641)))) (node (node (node (lf 1597603) (lf 132507057856721) (lf 7231871364596804927524) (lf 1597603)) (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (node (lf 12752126112) (lf 1035927981396901932) (lf 12752126112) (lf 12752126112)) (node (lf 14564384921) (lf 8855491115348650704982) (lf 14564384921) (lf 14564384921))) (node (node (lf 647215) (lf 136905708437736) (lf 647215) (lf 647215)) (node (lf 6912598055) (lf 1117010364392734806) (lf 6912598055) (lf 6912598055)) (node (lf 14564335813) (lf 8265060178308352278580) (lf 14564335813) (lf 14564335813)) (node (lf 123710025195679) (lf 7453115184498247565320) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 99516071190661) (lf 3375389) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318390292621) (lf 8855355973274968883224) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1117009268035223636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1892455) (lf 8191327221019652587528) (lf 1892455) (lf 1892455))) (node (node (lf 972865490711134356) (lf 3490133) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1098977826827436180) (lf 7822257242551085383708) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8043744303020015894674) (lf 8855491099955487916090) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 129207851638955) (lf 8560145015501272629268) (lf 129207851638955) (lf 129207851638955)))) (node (node (node (lf 11074117765) (lf 974899) (lf 7969786164642314584102) (lf 11074117765)) (node (lf 123705863954585) (lf 981868290710913048) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 7896161321232462676012) (lf 1613893) (lf 1613893)) (node (lf 104576584825608357357895706) (lf 8486529217773582450784) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 2214731785) (lf 2007261) (lf 2214731785) (lf 2214731785)) (node (lf 319497) (lf 6862891440528599253016) (lf 319497) (lf 319497)) (node (lf 1663051) (lf 9150548929844295155764) (lf 1663051) (lf 1663051)) (node (lf 53332287299617) (lf 7453160220494521352200) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10256524826167014998022) (lf 3260715) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228259887) (lf 8265123213309972791320) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1053965470321688672) (lf 14027448523) (lf 14027448523)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 120409073901723) (lf 3375457) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120606745) (lf 8043735265026314502172) (lf 8120606745) (lf 8120606745)) (node (lf 9002984002601856041108) (lf 8412724216084984234060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7315497005) (lf 8560009908611962896406) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 9739988966106397196292) (lf 1859763) (lf 8560199070791429079082) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 100067638829108) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 9150593961442522431532) (lf 15369674949) (lf 15369674949)) (node (lf 1810525) (lf 9150666053121420951658) (lf 1810525) (lf 1810525))) (node (node (lf 7674638256168252833928) (lf 3350935) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 58827831894059) (lf 6862999526919656341528) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768067) (lf 8634112153373526245428) (lf 129207314768067) (lf 129207314768067)) (node (lf 1013431976446263456) (lf 6493992579054663139336) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1253401) (lf 3244351) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 6641602571436743295004) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771728) (lf 8265060181606887161914) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7047274597) (lf 7305631306099873546252) (lf 7047274597) (lf 7047274597))) (node (node (lf 85837127663781805736280076) (lf 3309929) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466155454634) (lf 9150566931048665137180) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804250415303) (lf 8855401042256591503444) (lf 135804250415303) (lf 135804250415303)) (node (lf 13503521126143666798638) (lf 7453367393773962166294) (lf 13503521126143666798638) (lf 13503521126143666798638))))) (node (node (node (node (lf 548883) (lf 62129856913489) (lf 8560226083593100328986) (lf 548883)) (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (node (lf 1564855) (lf 8264952087519248678956) (lf 1564855) (lf 1564855)) (node (lf 66526426882073) (lf 9150666041026793046100) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 774704907479523460) (lf 2023655) (lf 8560262142076933308496) (lf 774704907479523460)) (node (lf 99517413499013) (lf 1116994970222804999) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 7527109350565335220276) (lf 127008023044291) (lf 127008023044291)) (node (lf 14832738461) (lf 1103509466014089296) (lf 14832738461) (lf 14832738461))) (node (node (lf 46732801187861) (lf 3162391) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538393350187) (lf 7527109335172172431384) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 1026932877441138764) (lf 114912724082829) (lf 114912724082829)) (node (lf 107598678076773038304280612) (lf 7674638242969750470664) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5972893705) (lf 3457357) (lf 5972893705) (lf 5972893705)) (node (lf 12282388643) (lf 9150395794262824747036) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 9150566947541339553850) (lf 5839167571) (lf 5839167571)) (node (lf 61030076604459) (lf 7305631310497920057364) (lf 61030076604459) (lf 61030076604459)))) (node (node (node (lf 1409359877) (lf 1085498367919587536) (lf 7305676355290286866468) (lf 1409359877)) (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 7527109346167288709164) (lf 5033730115) (lf 5033730115)) (node (lf 16711885013) (lf 8486511200076538052698) (lf 16711885013) (lf 16711885013))) (node (node (lf 1433745) (lf 1007723) (lf 1433745) (lf 1433745)) (node (lf 819750800901554310) (lf 1117015861950873696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564237449) (lf 7896161325630509187124) (lf 14564237449) (lf 14564237449)) (node (lf 122610245099727) (lf 5903624711100845686792) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 117108525670533) (lf 3522845) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318390243469) (lf 8265096191712208519192) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1035945574254035030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 56631493189671) (lf 5534689831825006821388) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269787) (lf 3424599) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 8486340029205837201436) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 8265096220299510841420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1062978719843958954) (lf 7674755343157132083220) (lf 1062978719843958954) (lf 1062978719843958954)))) (node (node (node (lf 13221798021) (lf 811091) (lf 7674728331454972461094) (lf 13221798021)) (node (lf 123705863938201) (lf 1053925884748972056) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042021381) (lf 8855392013067104190508) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610379350219) (lf 8855473106447699329120) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 5436088337) (lf 16577847487) (lf 5436088337) (lf 5436088337)) (node (lf 3288637449) (lf 8264843990133075312664) (lf 3288637449) (lf 3288637449)) (node (lf 99740291179273090748661770) (lf 8634058110177997701172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 12986944727638820388896) (lf 8559964864919107715080) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 10256777031044682629126) (lf 3457325) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7449468971) (lf 8634085116382599184408) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1053967669344944228) (lf 13893198023) (lf 13893198023)) (node (lf 135805726941351) (lf 5682272791614206427148) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 981886983952629915) (lf 3490145) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064422427) (lf 8634031075386093895708) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232775721031) (lf 9150593979034708475980) (lf 52232775721031) (lf 52232775721031)) (node (lf 15906726061) (lf 6494001593950499291158) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 106507) (lf 991349) (lf 8560199074089963962416) (lf 106507)) (node (lf 15235063971) (lf 1035926877187244043) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 8634112148975479734316) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869853) (lf 747672312786239496) (lf 6241869853) (lf 6241869853))) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 8264952076524132401176) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173263995074) (lf 9150639001836842729524) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7181475939) (lf 7969732104954111623176) (lf 7181475939) (lf 7181475939))) (node (node (lf 48929945346069) (lf 3350935) (lf 48929945346069) (lf 48929945346069)) (node (lf 11216124826914795126800) (lf 7895981168451274506268) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595533) (lf 7896161328929044070458) (lf 132505178595533) (lf 132505178595533)) (node (lf 66528037642341) (lf 7453250294686092181516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 88521223397517) (lf 3457387) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 8855446047466539712540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804653068487) (lf 8486484175180238897236) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194347) (lf 8560199059796312801302) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 1204357) (lf 13577312605488510992464) (lf 8560081971703559094304) (lf 1204357)) (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 9150395803058917769260) (lf 12819325103) (lf 12819325103)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 918828892453707908) (lf 16577781943) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 810742502000967812) (lf 1117004866834595916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15637995717) (lf 8264979113515059462196) (lf 15637995717) (lf 15637995717)) (node (lf 53332690034767) (lf 5460866824533992112136) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 99516071190675) (lf 3293463) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538124898317) (lf 8264979098121896673304) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 1117004869988712524) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307766132901) (lf 7453367386077380771848) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 88520954929289) (lf 3211601) (lf 88520954929289) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 963870386285101084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698586323) (lf 9150593969139103825978) (lf 14698586323) (lf 14698586323)) (node (lf 109412288167125515646877738) (lf 7453223277486374420500) (lf 109412288167125515646877738) (lf 109412288167125515646877738)))) (node (node (node (lf 4630618117) (lf 1085497268139327664) (lf 8560262117887677497380) (lf 4630618117)) (node (lf 53328528777233) (lf 117656804573195) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 8486340038001930223660) (lf 14161584323) (lf 14161584323)) (node (lf 15101272217) (lf 8634103167064992415834) (lf 15101272217) (lf 15101272217))) (node (node (lf 1695879) (lf 1007709) (lf 1695879) (lf 1695879)) (node (lf 8486322024707295297670) (lf 1080990361923141643) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077577) (lf 8486457135990288580660) (lf 15638077577) (lf 15638077577)) (node (lf 14967070879) (lf 5682272789415183171592) (lf 14967070879) (lf 14967070879))) (node (node (lf 7822122132367603810436) (lf 3277089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 792728653582860428) (lf 8855392002071987912728) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 1008926175513018458) (lf 6376005711) (lf 6376005711)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 85232590831888008332066826) (lf 3391835) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 7822338307344378200092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311307530389) (lf 9150539935839179931724) (lf 119311307530389) (lf 119311307530389)) (node (lf 7315742821) (lf 6125012669280108625942) (lf 7315742821) (lf 7315742821)))) (node (node (node (lf 319495) (lf 2023669) (lf 8781559997477323096102) (lf 319495)) (node (lf 10805780625) (lf 963856091224653852) (lf 10805780625) (lf 10805780625)) (node (lf 14295802051) (lf 8855401020266358947884) (lf 14295802051) (lf 14295802051)) (node (lf 122610245066907) (lf 9150666047623862812768) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11879456909) (lf 16510730430) (lf 11879456909) (lf 11879456909)) (node (lf 7046733833) (lf 6641602569237720039448) (lf 7046733833) (lf 7046733833)) (node (lf 120410416455883) (lf 8486511179185817124916) (lf 120410416455883) (lf 120410416455883)) (node (lf 123710025179345) (lf 6125039683181291503624) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 118209782161559) (lf 3522869) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 8855464059666025971736) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 1080990366620844134) (lf 16040714439) (lf 16040714439)) (node (lf 9076870068535266394278) (lf 7674521151578461880332) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 18143888236565) (lf 3424613) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665754) (lf 8265105201110486532124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641372183) (lf 8634112166567665778764) (lf 52232641372183) (lf 52232641372183)) (node (lf 15906676941) (lf 7453232285785140805654) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1155085) (lf 2040053) (lf 8560199081786545356862) (lf 1155085)) (node (lf 12013887651) (lf 112162400952396) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 666609718919331852) (lf 6241820749) (lf 6241820749))) (node (node (lf 14161191059) (lf 3178765) (lf 14161191059) (lf 14161191059)) (node (lf 129205167038635) (lf 9150395792063801491480) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 963872587053187130) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772459235) (lf 6494001586253917896712) (lf 15772459235) (lf 15772459235))) (node (node (lf 1677910025) (lf 3162439) (lf 1677910025) (lf 1677910025)) (node (lf 11879686289) (lf 8855211860285916020764) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 8634031091878768312378) (lf 15101206733) (lf 15101206733)) (node (lf 13282196226605860044900) (lf 8560262104693537964044) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 121506572181645) (lf 3260783) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 8855464061865049227292) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 8412724220483030745172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192058063) (lf 8781695096670051434518) (lf 132507192058063) (lf 132507192058063)))))) (node (node (node (node (node (lf 155653) (lf 131407411994799) (lf 6494001596149522546714) (lf 155653)) (node (lf 990879889489035404) (lf 3441009) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 174826577051678) (lf 9150666010240467468316) (lf 174826577051678) (lf 174826577051678)) (node (lf 9076798001593970114710) (lf 8634103163766457532500) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 95117487743109) (lf 8121147495) (lf 8560226107782356140102) (lf 95117487743109)) (node (lf 6778363941) (lf 125356540485732) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768159698950) (lf 981884786405228596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832853197) (lf 909811794976522266) (lf 14832853197) (lf 14832853197))) (node (node (lf 14161240211) (lf 3162383) (lf 14161240211) (lf 14161240211)) (node (lf 837765199746654370) (lf 981884784526180376) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535388872717) (lf 1053944579600760890) (lf 44535388872717) (lf 44535388872717)) (node (lf 15504007331) (lf 8191102041038283653128) (lf 15504007331) (lf 15504007331))) (node (node (lf 48930482233365) (lf 3342663) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466419) (lf 7822230220953321111580) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8412679170193105797178) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712016103) (lf 6051225691885624573972) (lf 16712016103) (lf 16712016103)))) (node (node (node (lf 1597575) (lf 132507192107185) (lf 8781695102167609573408) (lf 1597575)) (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (node (lf 12752126112) (lf 981884785868357676) (lf 12752126112) (lf 12752126112)) (node (lf 15101272279) (lf 8634103164865969160278) (lf 15101272279) (lf 15101272279))) (node (node (lf 385031) (lf 13872496543863466164312) (lf 385031) (lf 385031)) (node (lf 1026919682631049348) (lf 1008923973335646294) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15638143175) (lf 9150422829054728552500) (lf 15638143175) (lf 15638143175)) (node (lf 123710025195735) (lf 6272523563778688778248) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 86321931657349) (lf 3277083) (lf 86321931657349) (lf 86321931657349)) (node (lf 90673421238057828838834188) (lf 8265060162915189489688) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 1035944474742407252) (lf 121509793800333) (lf 121509793800333)) (node (lf 9003056068993060733092) (lf 7674755336560062316552) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 119307817394313) (lf 3391829) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517816152213) (lf 1053942378832674844) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 8634112156672061128762) (lf 14430134419) (lf 14430134419)) (node (lf 131407411962059) (lf 8560036929110215540756) (lf 131407411962059) (lf 131407411962059)))) (node (node (node (lf 11074084997) (lf 1007735) (lf 7231916401692590342182) (lf 11074084997)) (node (lf 10805829789) (lf 918817895927611416) (lf 10805829789) (lf 10805829789)) (node (lf 14161633475) (lf 8633995055385167888428) (lf 14161633475) (lf 14161633475)) (node (lf 52232909840411) (lf 8855491117547673960538) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1187857) (lf 761917) (lf 1187857) (lf 1187857)) (node (lf 401447) (lf 1117024658043895920) (lf 401447) (lf 401447)) (node (lf 1044953874094915720) (lf 8265105214304626065460) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 53332690018385) (lf 6493929528659879837704) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 8634040080386325397528) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1117012566570106970) (lf 6375989319) (lf 6375989319)) (node (lf 131407277777063) (lf 7305577262904345001996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 102814874558611) (lf 3277151) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 8855355975473992138780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 8412697194487219961932) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194605) (lf 7231844335302459260950) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 1630343) (lf 2023635) (lf 8781695105466144456742) (lf 1630343)) (node (lf 1335331) (lf 1035922479140667403) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 8412724198492798189612) (lf 14295867589) (lf 14295867589)) (node (lf 999920078253801626) (lf 9150666049822886068324) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 11879587985) (lf 3227907) (lf 11879587985) (lf 11879587985)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 8634103146174271488052) (lf 120410416439491) (lf 120410416439491)) (node (lf 1013431976714764496) (lf 8560009900915381501960) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7896026202252887867526) (lf 3506491) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226795) (lf 8855491081263790243864) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192721) (lf 7822338323837052616762) (lf 62128917192721) (lf 62128917192721)) (node (lf 1908841) (lf 7453178237092054122508) (lf 1908841) (lf 1908841))) (node (node (lf 18143888187405) (lf 3408231) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 8486484144393913319452) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 8265105231896812109908) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856929895) (lf 8560054944608236683286) (lf 62129856929895) (lf 62129856929895))))) (node (node (node (node (lf 286731) (lf 16040911023) (lf 7305703371390492999706) (lf 286731)) (node (lf 4228128799) (lf 3359091) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 7822230229749414133804) (lf 12819325087) (lf 12819325087)) (node (lf 48934106603545) (lf 9150621005030519259220) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112710479093893) (lf 16712130791) (lf 8560226109981379395658) (lf 112710479093893)) (node (lf 99517413499043) (lf 131953610252400) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430101703) (lf 1053942380443287604) (lf 14430101703) (lf 14430101703)) (node (lf 15101304989) (lf 1044925281758674980) (lf 15101304989) (lf 15101304989))) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422562) (lf 1053942378564239384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912724082885) (lf 963882482657837132) (lf 114912724082885) (lf 114912724082885)) (node (lf 1876069) (lf 8560054936911655288840) (lf 1876069) (lf 1876069))) (node (node (lf 2214797321) (lf 3260747) (lf 2214797321) (lf 2214797321)) (node (lf 12148170915) (lf 8486313007608072929308) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353681) (lf 8412697184591615311930) (lf 132506252353681) (lf 132506252353681)) (node (lf 1117024664621465828) (lf 7969687075554907602964) (lf 1117024664621465828) (lf 1117024664621465828)))) (node (node (node (lf 873787397950718084) (lf 132507057856689) (lf 7674593222366639472676) (lf 873787397950718084)) (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (node (lf 1441952) (lf 1053942379906416684) (lf 1441952) (lf 1441952)) (node (lf 136903762043033) (lf 9150639020528540401750) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 81605370723245044590002182) (lf 136905708437720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144907794593103878) (lf 1035947767908483083) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638077637) (lf 8633995059783214399540) (lf 15638077637) (lf 15638077637)) (node (lf 15101321431) (lf 7674476113383164837896) (lf 15101321431) (lf 15101321431))) (node (node (lf 117108257235077) (lf 3440925) (lf 117108257235077) (lf 117108257235077)) (node (lf 130304007577771) (lf 9150503878454858579992) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 981902378725490774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61029942616135) (lf 8560262102494514708488) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 972861642219094152) (lf 3539285) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134152566636692) (lf 8043618171436002656284) (lf 134152566636692) (lf 134152566636692)) (node (lf 1744981) (lf 9150639005135377612858) (lf 1744981) (lf 1744981)) (node (lf 1071986469458690250) (lf 7453367392674450538516) (lf 1071986469458690250) (lf 1071986469458690250)))) (node (node (node (lf 13221601413) (lf 1007715) (lf 8191147093527231856678) (lf 13221601413)) (node (lf 15100813471) (lf 1026904286984699928) (lf 15100813471) (lf 15100813471)) (node (lf 55530505150531) (lf 8265096202707324796972) (lf 55530505150531) (lf 55530505150531)) (node (lf 104576584816600607743361050) (lf 8855464099248444571744) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 3288473609) (lf 1941725) (lf 3288473609) (lf 3288473609)) (node (lf 860199) (lf 7526974227183351070744) (lf 860199) (lf 860199)) (node (lf 58829979623499) (lf 8265123228703135580212) (lf 58829979623499) (lf 58829979623499)) (node (lf 12986944728738600517712) (lf 7674521149379438624776) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84023517438318590189256710) (lf 3326251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449485359) (lf 9150566928849641881624) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 1080987068085960800) (lf 14027448519) (lf 14027448519)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 120409073868947) (lf 3408225) (lf 120409073868947) (lf 120409073868947)) (node (lf 991257) (lf 8265096193911231774748) (lf 991257) (lf 991257)) (node (lf 9003002017000365523092) (lf 8486511192379956658252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177963) (lf 6125057705276382412822) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 10268778629) (lf 1728691) (lf 8560226092389193351210) (lf 10268778629)) (node (lf 11208532131) (lf 954862086109429812) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 8634103141776224976940) (lf 14295801989) (lf 14295801989)) (node (lf 6510321755) (lf 134701181263908) (lf 6510321755) (lf 6510321755))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 7527082313574408159256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982156300482) (lf 8855473082258443518004) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1013430876934635680) (lf 7231862342004387381256) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 18143619768341) (lf 3277119) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 819749700650762268) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078755344) (lf 8412634134196832010298) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 66528037642343) (lf 8560009903114404757516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 85837127663780156267462668) (lf 3359083) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466155454618) (lf 8412724189696705167388) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311441649815) (lf 9150548947436481200212) (lf 119311441649815) (lf 119311441649815)) (node (lf 13503521126143398363182) (lf 7674728322658879438870) (lf 13503521126143398363182) (lf 13503521126143398363182))))) (node (node (node (node (lf 548899) (lf 62129856913457) (lf 8560262112390119358490) (lf 548899)) (node (lf 6375596059) (lf 3506547) (lf 6375596059) (lf 6375596059)) (node (lf 1564847) (lf 8486313016404165951532) (lf 1564847) (lf 1564847)) (node (lf 66526963769429) (lf 8265123247394833252438) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 918820095555379332) (lf 2023639) (lf 8781695128555888640080) (lf 918820095555379332)) (node (lf 125906229502117) (lf 1116994971229945914) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 7822257255745224917044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8265136760400524181660) (lf 1044949471014486096) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 83417800140907063963435012) (lf 3211543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941055131661) (lf 7822257240352062128152) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1035940076695896140) (lf 121509793849541) (lf 121509793849541)) (node (lf 107598678076771388835266596) (lf 7969786148149640167432) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 88520954929301) (lf 3490125) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 837769596718497820) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 8412724206189379584058) (lf 6107603027) (lf 6107603027)) (node (lf 109412288176133265261609034) (lf 8560009907512451268628) (lf 109412288176133265261609034) (lf 109412288176133265261609034)))) (node (node (node (lf 2483101701) (lf 1085498367919587504) (lf 7969759141945038684196) (lf 2483101701)) (node (lf 18144022470681) (lf 3506557) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033746499) (lf 7822257251347178405932) (lf 5033746499) (lf 5033746499)) (node (lf 14564368537) (lf 8634085152666482901082) (lf 14564368537) (lf 14564368537))) (node (node (lf 1695889) (lf 1007707) (lf 1695889) (lf 1695889)) (node (lf 1035923583015338118) (lf 1035953265466703883) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15637979273) (lf 8043735278220454035508) (lf 15637979273) (lf 15637979273)) (node (lf 14967070935) (lf 6051198663690790535176) (lf 14967070935) (lf 14967070935))) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 130304007577765) (lf 8412670144302153367576) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1053959972763549782) (lf 1695823) (lf 1695823)) (node (lf 61029808136231) (lf 5682263784414951669772) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 50029725442067) (lf 3277145) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642742935) (lf 8633913981795782049820) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 8486457149184428113996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1071985919098699946) (lf 8560226080294565445652) (lf 1071985919098699946) (lf 1071985919098699946)))) (node (node (node (lf 7231862348606289805445) (lf 811059) (lf 7453376409769309945894) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 1080947482513244184) (lf 10805813393) (lf 10805813393)) (node (lf 11953868503918561476612) (lf 9150539918246993887276) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 122610379350171) (lf 9150621011627589025888) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 5436219409) (lf 16577716415) (lf 5436219409) (lf 5436219409)) (node (lf 7046832165) (lf 8486204919017992585240) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385855918090) (lf 8855419039062914973748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 123710025212121) (lf 8781325793804024987656) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 100615582834835) (lf 3522861) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 8855446045267516456984) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1080989267109216356) (lf 14966972619) (lf 14966972619)) (node (lf 131407143297191) (lf 6124994649384040972300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 981886983818403986) (lf 3514795) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638576050203) (lf 8855392004271011168284) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232775720983) (lf 8634103159368411021388) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175177957) (lf 7010510428015306260502) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 221195) (lf 958565) (lf 8560226095687728234544) (lf 221195)) (node (lf 11476983971) (lf 1053941277911760948) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 9150620983040286703660) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510321749) (lf 747672313188892680) (lf 6510321749) (lf 6510321749))) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 8486313005409049673752) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398212802) (lf 9150666023434607001652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 6778806307) (lf 8560027915313891016712) (lf 6778806307) (lf 6778806307))) (node (node (lf 18143619768329) (lf 3547567) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702701) (lf 8412490002516081475612) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 8043735281518988918842) (lf 15101206735) (lf 15101206735)) (node (lf 7584161893) (lf 7674737324360576057356) (lf 7584161893) (lf 7584161893))) (node (node (lf 121506840682651) (lf 3506539) (lf 121506840682651) (lf 121506840682651)) (node (lf 4094124085) (lf 9150593952646429409308) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 8634058127770183745620) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192090831) (lf 8560226081394077073430) (lf 132507192090831) (lf 132507192090831))))) (node (node (node (node (lf 1335429) (lf 13577312605488510992432) (lf 8560181050895361425440) (lf 1335429)) (node (lf 10805829787) (lf 3408249) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 837769597792239660) (lf 12819325087) (lf 12819325087)) (node (lf 12691900407449987498008) (lf 8412724221582542372950) (lf 12691900407449987498008) (lf 12691900407449987498008))) (node (node (lf 253969) (lf 16577650871) (lf 253969) (lf 253969)) (node (lf 1026919682631049378) (lf 963886877550231636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13356277897) (lf 8412553066105004310580) (lf 13356277897) (lf 13356277897)) (node (lf 105784551419033653416149022) (lf 5682227753418909384712) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 117108257235091) (lf 3326231) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538393350181) (lf 8412553050711841521688) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871693) (lf 963886880704348244) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474179749) (lf 7674728314962298044424) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 119307817394327) (lf 3244369) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 981884784794615836) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 8486529196882861523002) (lf 14295916739) (lf 14295916739)) (node (lf 109412288176132714901618730) (lf 7674584206371291693076) (lf 109412288176132714901618730) (lf 109412288176132714901618730)))) (node (node (node (lf 4630683653) (lf 974965) (lf 8781695104366632828964) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 126452897726475) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235326147) (lf 8633913990591875072044) (lf 15235326147) (lf 15235326147)) (node (lf 136904298930329) (lf 8855464095949909688410) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 1433759) (lf 1007677) (lf 1433759) (lf 1433759)) (node (lf 3288653861) (lf 1117019159478976523) (lf 3288653861) (lf 3288653861)) (node (lf 15638143113) (lf 8634031088580233429044) (lf 15638143113) (lf 15638143113)) (node (lf 14967038159) (lf 5903633718300100444168) (lf 14967038159) (lf 14967038159))) (node (node (lf 7822230220957885309074) (lf 3326241) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1062946280693907620) (lf 9150539907251877609496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 1026940574022533210) (lf 7449747535) (lf 7449747535)) (node (lf 131407277777123) (lf 6272559594774731063308) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 85232590957989897410068490) (lf 3440987) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161190) (lf 8043699236229295472668) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510330785989) (lf 8265105227498765598796) (lf 121510330785989) (lf 121510330785989)) (node (lf 7315742797) (lf 6272586621870053474326) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 581639) (lf 2007267) (lf 8191291208715307974694) (lf 581639)) (node (lf 123705863905425) (lf 1035913683047514123) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369543875) (lf 9150548925446248644652) (lf 15369543875) (lf 15369543875)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 14026940557) (lf 16510599358) (lf 14026940557) (lf 14026940557)) (node (lf 401417) (lf 819749700382326808) (lf 401417) (lf 401417)) (node (lf 129206509478091) (lf 8634085131775761973300) (lf 129206509478091) (lf 129206509478091)) (node (lf 123710025179297) (lf 7231844327605877866504) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 100615985488019) (lf 3359035) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 9150611964845915668504) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 1117019163639873638) (lf 16040845519) (lf 16040845519)) (node (lf 8781695141208057757862) (lf 8559964867118130970636) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 18143888236557) (lf 3457381) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550600218) (lf 8855401011470265925660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151174) (lf 9150621000632472748108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15906676909) (lf 7674593214670058078230) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 42334217805837) (lf 2007269) (lf 8560226103384309628990) (lf 42334217805837)) (node (lf 15235113123) (lf 116560447463508) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 837769598329110580) (lf 56630687883331) (lf 56630687883331)) (node (lf 6241820701) (lf 1044912087619141644) (lf 6241820701) (lf 6241820701))) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 837769596450062360) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928551710789) (lf 981886985562701882) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635))) (node (node (lf 48929945346057) (lf 3211591) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686381) (lf 9150359765465805717532) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 8855392020763685584954) (lf 16174948557) (lf 16174948557)) (node (lf 132506789404901) (lf 5903633724897170210836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 720662262378037388) (lf 3285391) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094074909) (lf 9150611967044938924060) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 8486511196778003169364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194319) (lf 6125039693076896153626) (lf 16175194319) (lf 16175194319)))))) (node (node (node (node (node (lf 548869) (lf 16040943823) (lf 8560036932408750424090) (lf 548869)) (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (node (lf 1432179320012783646) (lf 819754099771080748) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1777753) (lf 8855464092651374805076) (lf 1777753) (lf 1777753))) (node (node (lf 95118293082253) (lf 8121147479) (lf 8560262136579375169606) (lf 95118293082253)) (node (lf 6778429477) (lf 126456052113510) (lf 6778429477) (lf 6778429477)) (node (lf 13893165251) (lf 1008906384169500724) (lf 13893165251) (lf 13893165251)) (node (lf 14832853149) (lf 909811795379175450) (lf 14832853149) (lf 14832853149))) (node (node (lf 7748434236364146507923) (lf 3211535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 1008906382290452504) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 100344827939109294114947140) (lf 1080966177365033018) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772442819) (lf 8560036922513145774088) (lf 15772442819) (lf 15772442819))) (node (node (lf 1677893641) (lf 3162443) (lf 1677893641) (lf 1677893641)) (node (lf 3959857203) (lf 8043591149838238384156) (lf 3959857203) (lf 3959857203)) (node (lf 16175079633) (lf 8634040099078023069754) (lf 16175079633) (lf 16175079633)) (node (lf 16175145189) (lf 6125012668180596998164) (lf 16175145189) (lf 16175145189)))) (node (node (node (lf 1335443) (lf 132507192074417) (lf 6272640672762163413028) (lf 1335443)) (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (node (lf 1556656) (lf 1008906383632629804) (lf 1556656) (lf 1556656)) (node (lf 123709622509721) (lf 9150611998930776129622) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 385055) (lf 136905775456473) (lf 385055) (lf 385055)) (node (lf 1368103) (lf 1035945568885194763) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 7822338320538517733428) (lf 14564253833) (lf 14564253833)) (node (lf 123710025195727) (lf 6493884492663606050824) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 99516339658901) (lf 3293467) (lf 99516339658901) (lf 99516339658901)) (node (lf 90673421238059478307602444) (lf 8412634115505134338072) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 1053958873251922004) (lf 130305886822541) (lf 130305886822541)) (node (lf 9003074083391570215076) (lf 8191291192222633558024) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 720660063086346376) (lf 3424597) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134152566751396) (lf 1080963976596946972) (lf 134152566751396) (lf 134152566751396)) (node (lf 14698569923) (lf 8855473085556978401338) (lf 14698569923) (lf 14698569923)) (node (lf 131407411962027) (lf 8560054943508725055508) (lf 131407411962027) (lf 131407411962027)))) (node (node (node (lf 13221568645) (lf 974947) (lf 7453277330577507614758) (lf 13221568645)) (node (lf 123705863954589) (lf 954846692946640920) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 8855355984270085161004) (lf 15235375299) (lf 15235375299)) (node (lf 104576584825608357357961290) (lf 9150639022727563657306) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 2214731789) (lf 14020074998952721350716) (lf 2214731789) (lf 2214731789)) (node (lf 3288653833) (lf 6346382606463792283672) (lf 3288653833) (lf 3288653833)) (node (lf 1044953874766020744) (lf 8486466143189543338036) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 53332690018337) (lf 7231799291609604079624) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 8855401009271242670104) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1026943872557416544) (lf 7449731143) (lf 7449731143)) (node (lf 135805324288167) (lf 7453151215494289850380) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (node (lf 434201) (lf 9150503880653881835548) (lf 434201) (lf 434201)) (node (lf 9003002018649834406084) (lf 8855419052257054507084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7315693645) (lf 7674566193072293806102) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1122313) (lf 2023603) (lf 8560181056392919564330) (lf 1122313)) (node (lf 2617548835) (lf 1116987273641295879) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 8486511174787770613804) (lf 15369609413) (lf 15369609413)) (node (lf 990912328639266970) (lf 9150639029324633423974) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 14027071633) (lf 3318163) (lf 14027071633) (lf 14027071633)) (node (lf 32438747504683) (lf 9150359763266782461976) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509461699) (lf 8855464075059188760628) (lf 129206509461699) (lf 129206509461699)) (node (lf 1013431976714764448) (lf 6125057697579801018376) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7896026205551489900678) (lf 3522875) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452267) (lf 9150638986443679940632) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 7896125300132025040954) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129454243941) (lf 8191048000041778364428) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 33537319477269) (lf 3424615) (lf 33537319477269) (lf 33537319477269)) (node (lf 105015911211163) (lf 8634058096983858167836) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881991) (lf 8412679184486756958292) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856897071) (lf 8560081966206000955414) (lf 62129856897071) (lf 62129856897071))))) (node (node (node (node (lf 548875) (lf 8855513644349823500462) (lf 8191147086930162090010) (lf 548875)) (node (lf 6375612447) (lf 3391859) (lf 6375612447) (lf 6375612447)) (node (lf 1564859) (lf 7896017206044386557996) (lf 1564859) (lf 1564859)) (node (lf 66526963769431) (lf 8855491114249139077204) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 112711552835717) (lf 16712130775) (lf 8560262138778398425162) (lf 112711552835717)) (node (lf 125905692565667) (lf 136351656763512) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 1080963978207559732) (lf 15503843527) (lf 15503843527)) (node (lf 14832804045) (lf 1044926381270302758) (lf 14832804045) (lf 14832804045))) (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 1080963976328511512) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 981896881167351884) (lf 121510062301387) (lf 121510062301387)) (node (lf 57731139018789) (lf 7305703361494888349704) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 48930482233353) (lf 3342667) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170899) (lf 8633886960198017777692) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 8634058113476532584506) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1925227) (lf 8559982885914686996500) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1089541) (lf 132507057660081) (lf 8191102056431446442020) (lf 1089541)) (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1080963977670688812) (lf 1597507) (lf 1597507)) (node (lf 15101272277) (lf 9150666042126304673878) (lf 15101272277) (lf 15101272277))) (node (node (lf 1187975) (lf 1121531563521933528) (lf 1187975) (lf 1187975)) (node (lf 127005875298467) (lf 1117012563415990362) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027366537) (lf 8855355988668131672116) (lf 14027366537) (lf 14027366537)) (node (lf 15101321423) (lf 5534689829625983565832) (lf 15101321423) (lf 15101321423))) (node (node (lf 117110136316053) (lf 3473693) (lf 117110136316053) (lf 117110136316053)) (node (lf 95119232770189) (lf 7896161310237346398232) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1008923976489762902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61029942616103) (lf 8781623031379431981064) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 972865490711134344) (lf 3359063) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642841255) (lf 8264979100320919928860) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 9150666026733141884986) (lf 48933972254741) (lf 48933972254741)) (node (lf 1071986469458690218) (lf 7674728321559367811092) (lf 1071986469458690218) (lf 1071986469458690218)))) (node (node (node (lf 11074183301) (lf 1007699) (lf 8560081975002093977638) (lf 11074183301)) (node (lf 88521223381137) (lf 1035911486239457304) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042021443) (lf 8412670155297269645356) (lf 55531042021443) (lf 55531042021443)) (node (lf 104576584825607806998102042) (lf 9150612004428334268512) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 5435957257) (lf 16376496348) (lf 5435957257) (lf 5435957257)) (node (lf 7046750217) (lf 7822122132363240767512) (lf 7046750217) (lf 7046750217)) (node (lf 58829979639883) (lf 8412697181293080428596) (lf 58829979639883) (lf 58829979639883)) (node (lf 12986944728738600517664) (lf 7969669054559328321544) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 10256777027746147745798) (lf 3375405) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3154468903) (lf 8412724187497681911832) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1117015865104990304) (lf 14966989007) (lf 14966989007)) (node (lf 127008828350631) (lf 8559955859918876213260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 837756402579759250) (lf 3440993) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 8412670146501176623132) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834291348) (lf 8634085144969901506636) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15906726117) (lf 8560027923010472411158) (lf 15906726117) (lf 15906726117)))) (node (node (node (lf 10268844169) (lf 1108019663920054450) (lf 8560262121186212380714) (lf 10268844169)) (node (lf 11476967587) (lf 981883683873701940) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 8855464070661142249516) (lf 15369543813) (lf 15369543813)) (node (lf 6241869909) (lf 134701583917098) (lf 6241869909) (lf 6241869909))) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 7822230218754297856024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576194228418) (lf 9150620987438333214772) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683))) (node (node (lf 13745439023113) (lf 3309887) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450033) (lf 6862963500321660567580) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 8855355991966666555450) (lf 14027448525) (lf 14027448525)) (node (lf 7584161895) (lf 6125057699778824273932) (lf 7584161895) (lf 7584161895))) (node (node (lf 85837127663781805736230924) (lf 3391851) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 104466155389082) (lf 8486511165991677591580) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976631495) (lf 8265123246295321624660) (lf 122609976631495) (lf 122609976631495)) (node (lf 13503516619794991923246) (lf 8560181045397803286550) (lf 13503516619794991923246) (lf 13503516619794991923246))))) (node (node (node (node (lf 77978150488493595035746308) (lf 62129856716849) (lf 6125057710773940551712) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 3539315) (lf 4228112407) (lf 4228112407)) (node (lf 1564831) (lf 8633886968994110799916) (lf 1564831) (lf 1564831)) (node (lf 53332287332377) (lf 8412697199984778100822) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 918828891648401540) (lf 2023607) (lf 8560289168072744091736) (lf 918828891648401540)) (node (lf 125905692565637) (lf 1035940071326973963) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382981) (lf 7896044232040197341236) (lf 14027382981) (lf 14027382981)) (node (lf 1826911) (lf 1044953869060997208) (lf 1826911) (lf 1826911))) (node (node (lf 83418980840616371656237060) (lf 3227927) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538124898341) (lf 7896044216647034552344) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 1053954475205410892) (lf 130305886871749) (lf 130305886871749)) (node (lf 107598678076773038304034852) (lf 8560081958509419560968) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 84122774184073) (lf 3539277) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 918834390011314204) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 8634085135074296856634) (lf 6107619411) (lf 6107619411)) (node (lf 109412288176133265261609002) (lf 6493992585651732906004) (lf 109412288176133265261609002) (lf 109412288176133265261609002)))) (node (node (node (lf 4630585349) (lf 1085498367919390896) (lf 8560081973902582349860) (lf 4630585349)) (node (lf 18143888220177) (lf 3539325) (lf 18143888220177) (lf 18143888220177)) (node (lf 13356277955) (lf 8264979109117012951084) (lf 13356277955) (lf 13356277955)) (node (lf 136903762026649) (lf 9150593986731289870426) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 1302663) (lf 1007675) (lf 1302663) (lf 1302663)) (node (lf 1035927981061849222) (lf 1117018060974129252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143185) (lf 8265096207105371308084) (lf 15638143185) (lf 15638143185)) (node (lf 122610245099679) (lf 7969660047360073564168) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 117110136283269) (lf 3211553) (lf 117110136283269) (lf 117110136283269)) (node (lf 130304007577741) (lf 8486457120597125791768) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1080981570527821910) (lf 5436465227) (lf 5436465227)) (node (lf 65427854647335) (lf 5903624713299868942348) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 50031738724379) (lf 3342681) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 8855274910680699322396) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726246480931749908) (lf 8634031101774372962380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1941613) (lf 8560262109091584475156) (lf 1941613) (lf 1941613)))) (node (node (node (lf 73735) (lf 679987) (lf 7674737338654227218470) (lf 73735)) (node (lf 123705863938193) (lf 1116976279532273688) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940561512599404548) (lf 8043744281021662281772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 121510733373595) (lf 8855491120846208843872) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9731940489) (lf 16040845503) (lf 9731940489) (lf 9731940489)) (node (lf 303113) (lf 8855139800492854706200) (lf 303113) (lf 303113)) (node (lf 99740291233317385788735498) (lf 9150566944242804670516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 123710025212113) (lf 5903651732698609958920) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 9150593950447406153752) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1117018064128245860) (lf 16040714443) (lf 16040714443)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 981886983952621714) (lf 3375461) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 32439015923739) (lf 9150539909450900865052) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106488855) (lf 8855464088253328293964) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177933) (lf 7231871356900223533078) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 352267) (lf 958549) (lf 8560262124484747264048) (lf 352267)) (node (lf 12013854883) (lf 1116991672695062580) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8855491092258906521644) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510321741) (lf 666609718516678668) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403094675) (lf 3260681) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 8633886957998994522136) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 918836590779400250) (lf 1679437) (lf 1679437)) (node (lf 7181492323) (lf 8781388844198808289288) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214797335) (lf 3178821) (lf 2214797335) (lf 2214797335)) (node (lf 132503030849709) (lf 8486276978811053899804) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 8265096210403906191418) (lf 16174948559) (lf 16174948559)) (node (lf 8121032805) (lf 8560181039900245147660) (lf 8121032805) (lf 8121032805))) (node (node (lf 88521223348365) (lf 3539307) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 8486529180390187106332) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 8855419056655101018196) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192090799) (lf 8560262110191096102934) (lf 132507192090799) (lf 132507192090799))))) (node (node (node (node (lf 1597573) (lf 13577312605488510795824) (lf 7969930276531855818784) (lf 1597573)) (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 918834391085056044) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509781) (lf 8634085150467459645526) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 385041) (lf 2039929) (lf 385041) (lf 385041)) (node (lf 1026915284114751620) (lf 1008922873824018516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335815) (lf 8486340042399976734772) (lf 14564335815) (lf 14564335815)) (node (lf 12913153249393756454942) (lf 5903588682303826657288) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 99516339626131) (lf 3162395) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941055082509) (lf 8633913979596758794264) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 981901279213862996) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497435301) (lf 7674737322161552801800) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 119307280507017) (lf 3260753) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187605) (lf 1008906382558887964) (lf 3557187605) (lf 3557187605)) (node (lf 14295916691) (lf 8634103149472806371386) (lf 14295916691) (lf 14295916691)) (node (lf 131407546245323) (lf 7969732111551181389844) (lf 131407546245323) (lf 131407546245323)))) (node (node (node (lf 4630814725) (lf 958563) (lf 6494019617145101828134) (lf 4630814725)) (node (lf 87046200935750735069642768) (lf 810731504870522904) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 8855274919476792344620) (lf 13624729795) (lf 13624729795)) (node (lf 16711884953) (lf 9150612001129799385178) (lf 16711884953) (lf 16711884953))) (node (node (lf 1695903) (lf 958525) (lf 1695903) (lf 1695903)) (node (lf 319525) (lf 1117021358502264839) (lf 319525) (lf 319525)) (node (lf 1044953874766020804) (lf 8855392017465150701620) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 14967038111) (lf 6051207670890045292552) (lf 14967038111) (lf 14967038111))) (node (node (lf 7822230218758660702340) (lf 3211559) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1062946280693907596) (lf 8043744270026546003992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 1035947773277290586) (lf 5302214727) (lf 5302214727)) (node (lf 128108608643239) (lf 6493920523659648335884) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 87421711769747) (lf 3473755) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107989974220161174) (lf 8265060165114212745244) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510330785941) (lf 8855401037858544992332) (lf 121510330785941) (lf 121510330785941)) (node (lf 7315742765) (lf 6493947550754970746902) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 1122439) (lf 2007251) (lf 8560226090190170095654) (lf 1122439)) (node (lf 15100813465) (lf 1116978478555529244) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289283) (lf 8634058105779951190060) (lf 117111747289283) (lf 117111747289283)) (node (lf 120410684874907) (lf 9150621013826612281444) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 10805715081) (lf 15973728446) (lf 10805715081) (lf 10805715081)) (node (lf 860209) (lf 7527046284777389129752) (lf 860209) (lf 860209)) (node (lf 120410282221763) (lf 8855446060660679245876) (lf 120410282221763) (lf 120410282221763)) (node (lf 123710025113761) (lf 7305631303900850290696) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 118209782145171) (lf 3391803) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 8634112137980363456536) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1080992565644099690) (lf 1712209) (lf 1712209)) (node (lf 9076843046387410583718) (lf 6125012663782550487052) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 33537319477275) (lf 3506533) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178115550791936065562) (lf 9150548916650155622428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215151126) (lf 8855491109851092566092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15906480301) (lf 8191102048734865047574) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 80999653353768227677749252) (lf 2007253) (lf 8560262132181328658494) (lf 80999653353768227677749252)) (node (lf 8338730055520019054755) (lf 117659959091286) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 918834391621926964) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6241755165) (lf 972858891627593748) (lf 6241755165) (lf 6241755165))) (node (node (lf 12013723795) (lf 3244301) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 918834389742878744) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336231399437) (lf 1008908583326974010) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603))) (node (node (lf 5972893719) (lf 3227975) (lf 5972893719) (lf 5972893719)) (node (lf 132503030833297) (lf 819754098697338908) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 9150539925943575281722) (lf 14027432081) (lf 14027432081)) (node (lf 136904835916005) (lf 6124994653782087483412) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 990879889489084564) (lf 3309935) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094009373) (lf 9150620974244193681436) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 8634085149367948017748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194287) (lf 7305631313796454940698) (lf 16175194287) (lf 16175194287)))))) (node (node (node (node (node (lf 286727) (lf 16040943791) (lf 7453250302382673575962) (lf 286727)) (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 6862999537914772619308) (lf 12819325111) (lf 12819325111)) (node (lf 53332287348821) (lf 9150611997831264501844) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 112710479126669) (lf 7986798679) (lf 8560289158177139441734) (lf 112710479126669)) (node (lf 6778298373) (lf 126456051843083) (lf 6778298373) (lf 6778298373)) (node (lf 14430036163) (lf 1026920782679015476) (lf 14430036163) (lf 14430036163)) (node (lf 15101305045) (lf 1103509462792863776) (lf 15101305045) (lf 15101305045))) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 1026920780799967256) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100344827939109294114947084) (lf 1116994974384062522) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772442787) (lf 8781397851398063046664) (lf 15772442787) (lf 15772442787))) (node (node (lf 48929945329673) (lf 3195211) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 9150548933142830039098) (lf 15101206673) (lf 15101206673)) (node (lf 16712016101) (lf 7231817312605183361044) (lf 16712016101) (lf 16712016101)))) (node (node (node (lf 1597587) (lf 132507191877809) (lf 6494001601647080685604) (lf 1597587)) (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (node (lf 1556640) (lf 1026920782142144556) (lf 1556640) (lf 1556640)) (node (lf 16711885015) (lf 9150621006130030886998) (lf 16711885015) (lf 16711885015))) (node (node (lf 647199) (lf 1121531563521933528) (lf 647199) (lf 647199)) (node (lf 6912532515) (lf 1080981567373705302) (lf 6912532515) (lf 6912532515)) (node (lf 15637995657) (lf 8043699249423435006004) (lf 15637995657) (lf 15637995657)) (node (lf 15101321435) (lf 7231754255613330292744) (lf 15101321435) (lf 15101321435))) (node (node (lf 117108525703317) (lf 3326235) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390292645) (lf 8633995044390051610648) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1080980471016194132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9003074085041038983332) (lf 8781587002582412951560) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7969714099905612644488) (lf 3473749) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 134152566751380) (lf 1116992773615976476) (lf 134152566751380) (lf 134152566751380)) (node (lf 14698569875) (lf 9150620990736868098106) (lf 14698569875) (lf 14698569875)) (node (lf 131407411765419) (lf 8560081965106489327636) (lf 131407411765419) (lf 131407411765419)))) (node (node (node (lf 10000375941) (lf 974931) (lf 7674638259462424887334) (lf 10000375941)) (node (lf 10805829785) (lf 963853892201398296) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 9150503889449974857772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 104576584825608357357961242) (lf 9150666044325327929434) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 5435957261) (lf 2007277) (lf 5435957261) (lf 5435957261)) (node (lf 7046832167) (lf 819740904289173528) (lf 7046832167) (lf 7046832167)) (node (lf 1044953874766004360) (lf 8634040095779488186420) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 53332689952801) (lf 7305586267904576503816) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 47830836371475) (lf 3244331) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719399) (lf 9150548914451132366872) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1035951071812173920) (lf 7449862223) (lf 7449862223)) (node (lf 128108608413863) (lf 7674512144379207122956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (node (lf 991285) (lf 7896161312436369653788) (lf 991285) (lf 991285)) (node (lf 9003002018649834406036) (lf 9150566957436944203852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7315693613) (lf 7969714098252183502870) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1677795333) (lf 1859795) (lf 7969903260431649685546) (lf 1677795333)) (node (lf 2885984291) (lf 100067638149127) (lf 2885984291) (lf 2885984291)) (node (lf 13758931077) (lf 8855446056262632734764) (lf 13758931077) (lf 13758931077)) (node (lf 999919527894007962) (lf 9150666050922397696102) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 14027202705) (lf 3326211) (lf 14027202705) (lf 14027202705)) (node (lf 58827831877675) (lf 819754098428903448) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 9150611980239078457396) (lf 129207314800843) (lf 129207314800843)) (node (lf 1013431976714698912) (lf 6272631650169745866760) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7896026205551422750854) (lf 3162431) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 9150666008041444212760) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540220432) (lf 8043699252721969889338) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 66527500755045) (lf 6125039685380314759180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 85837127663781805736280084) (lf 3457383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 8855419025868775440412) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610110881943) (lf 8634040113371674230868) (lf 122610110881943) (lf 122610110881943)) (node (lf 110620845065368920025317422) (lf 8560145016600784257046) (lf 110620845065368920025317422) (lf 110620845065368920025317422))))) (node (node (node (node (lf 286739) (lf 1974385) (lf 8560181047596826542106) (lf 286739)) (node (lf 2080595991) (lf 3424627) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 8043591158634331406380) (lf 12819292319) (lf 12819292319)) (node (lf 53332287348761) (lf 9150639019429028773972) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 112711552966797) (lf 16712130743) (lf 8781695125257353756746) (lf 112711552966797)) (node (lf 125906229436579) (lf 1035930175722176523) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 1116992775226589236) (lf 15503909063) (lf 15503909063)) (node (lf 14832803997) (lf 1044949470611832912) (lf 14832803997) (lf 14832803997))) (node (node (lf 46732801155093) (lf 3195157) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941055131685) (lf 1116992773347541016) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1008918478931624012) (lf 130306155323595) (lf 130306155323595)) (node (lf 107598678076773038304280644) (lf 7453277314084833198088) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5972959257) (lf 3391821) (lf 5972959257) (lf 5972959257)) (node (lf 12550856883) (lf 8855247889082935050268) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 8855419042361449857082) (lf 1728595) (lf 1728595)) (node (lf 59930564976683) (lf 6125039689778361270292) (lf 59930564976683) (lf 59930564976683)))) (node (node (node (lf 872488965) (lf 132506789224625) (lf 8560036937906308562980) (lf 872488965)) (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 1116992774689718316) (lf 4765294659) (lf 4765294659)) (node (lf 123709622493337) (lf 8412724223781565628506) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1302673) (lf 136905574121688) (lf 1302673) (lf 1302673)) (node (lf 127005875364007) (lf 1035951066443415563) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143173) (lf 9150503893848021368884) (lf 15638143173) (lf 15638143173)) (node (lf 15101321375) (lf 5682263782215928414216) (lf 15101321375) (lf 15101321375))) (node (node (lf 99516339626117) (lf 3490077) (lf 99516339626117) (lf 99516339626117)) (node (lf 130303739125925) (lf 8043735262827291246616) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1026938374999277654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731273252903) (lf 8560289124092278980616) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 972865490711117960) (lf 3408215) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642841239) (lf 8412553052910864777244) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995510293) (lf 8043735291414593568844) (lf 51132995510293) (lf 51132995510293)) (node (lf 1071986469458493610) (lf 8560181044298291658772) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 13221666949) (lf 1007667) (lf 8781442903887011250214) (lf 13221666949)) (node (lf 10805813401) (lf 1035911484024225803) (lf 10805813401) (lf 10805813401)) (node (lf 55531042086981) (lf 8634031084182186917932) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610379350227) (lf 8634112177562782056544) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 3288604689) (lf 16577847519) (lf 3288604689) (lf 3288604689)) (node (lf 401445) (lf 7895909108658213191704) (lf 401445) (lf 401445)) (node (lf 99739700883462732043010058) (lf 8486484157588052852788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 12986944728738600452128) (lf 8191029983444245594120) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10256777031044749778950) (lf 3440941) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4228243499) (lf 8486511163792654336024) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 1035953270835429476) (lf 16040730831) (lf 16040730831)) (node (lf 135805726941383) (lf 8781316788803793485836) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 981871590655615122) (lf 3473761) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064487963) (lf 8486457122796149047324) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 8855446073854818779212) (lf 1761367) (lf 1761367)) (node (lf 15906726093) (lf 6272640665065582018582) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 684626317392527492) (lf 2007157) (lf 8560181059691454447664) (lf 684626317392527492)) (node (lf 12013838499) (lf 1008905281637974068) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 9150611975841031946284) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869901) (lf 134703731400778) (lf 6241869901) (lf 6241869901))) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 90068884532267569981440010) (lf 7896017195049270280216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173398221003) (lf 8855491096656953032756) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483))) (node (node (lf 1677910037) (lf 3326271) (lf 1677910037) (lf 1677910037)) (node (lf 7583703085) (lf 7822194192156302082076) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573325) (lf 9150503897146556252218) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121032807) (lf 6494001588452941152268) (lf 8121032807) (lf 8121032807))) (node (node (lf 88521223397525) (lf 3441003) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816283967642) (lf 8634085118581622439964) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609976631447) (lf 8412697198885266473044) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192090855) (lf 7674755344256643710998) (lf 132507192090855) (lf 132507192090855))))) (node (node (node (node (lf 1106053) (lf 62129454063665) (lf 7674593220167616217120) (lf 1106053)) (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (node (lf 12819325111) (lf 8855247897879028072492) (lf 12819325111) (lf 12819325111)) (node (lf 66526426865689) (lf 8855419057754612645974) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 918828892453732493) (lf 16577781975) (lf 8781695132953935151192) (lf 918828892453732493)) (node (lf 125906229436549) (lf 1117004865827602439) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253893) (lf 8043618184630142189620) (lf 14564253893) (lf 14564253893)) (node (lf 53332690034775) (lf 1103509466953613406) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 86321931657363) (lf 3277079) (lf 86321931657363) (lf 86321931657363)) (node (lf 24741897609229) (lf 8043618169236979400728) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1080976072969683020) (lf 112713566560397) (lf 112713566560397)) (node (lf 125909316706469) (lf 8781442887394336833544) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 119307280507029) (lf 3178833) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824083) (lf 954863187030343708) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 8855446063959214129210) (lf 14430150867) (lf 14430150867)) (node (lf 109412288176133265261412394) (lf 7305649324896429572116) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 1409392645) (lf 1085498367650955440) (lf 8560181053094384680996) (lf 1409392645)) (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 8412553061706957799468) (lf 13624713411) (lf 13624713411)) (node (lf 16711950553) (lf 8486529214475047567450) (lf 16711950553) (lf 16711950553))) (node (node (lf 1433735) (lf 1007725) (lf 1433735) (lf 1433735)) (node (lf 1035927981531652230) (lf 1053968763756265483) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564335753) (lf 8412670159695316156468) (lf 14564335753) (lf 14564335753)) (node (lf 14967070927) (lf 8559955857719852957704) (lf 14967070927) (lf 14967070927))) (node (node (lf 6641530511650192507012) (lf 3244321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 130303739076749) (lf 8634031073187070640152) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1117010367546851414) (lf 5436465223) (lf 5436465223)) (node (lf 108203214782563847118798918) (lf 6051198665889813790732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 85231410240267290920763402) (lf 3359067) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 9150422815860589019164) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 8855392030659290234956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194667) (lf 8560289130689348747284) (lf 7584194667) (lf 7584194667)))) (node (node (node (lf 188423) (lf 111830139851395718072385586) (lf 8560199068592405823526) (lf 188423)) (node (lf 15100813469) (lf 100066028216348) (lf 15100813469) (lf 15100813469)) (node (lf 13758931139) (lf 8265105209906579554348) (lf 13758931139) (lf 13758931139)) (node (lf 122610245066955) (lf 9150639026026098540640) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 10805715085) (lf 16510730462) (lf 10805715085) (lf 10805715085)) (node (lf 860197) (lf 9150287705672744402968) (lf 860197) (lf 860197)) (node (lf 113813212455107) (lf 8412724202890844700724) (lf 113813212455107) (lf 113813212455107)) (node (lf 123710025212065) (lf 7674539163777948139528) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 100615985504407) (lf 3424565) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 8634103130781108699160) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1053968768856572006) (lf 14966972615) (lf 14966972615)) (node (lf 9076870068535266394310) (lf 7453160222693544607756) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1286173) (lf 3391845) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 8043744272225569259548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232641470535) (lf 9150611993433217990732) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175177901) (lf 7305658333195195957270) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 614411) (lf 958517) (lf 8560181067388035842110) (lf 614411)) (node (lf 15235080355) (lf 102266796302394) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 9150638997438796218412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321693) (lf 1103463281961631756) (lf 6510321693) (lf 6510321693))) (node (node (lf 12013707411) (lf 3326217) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 8855247886883911794712) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 954865387798429754) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779))) (node (node (lf 48930482233367) (lf 3227973) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686383) (lf 8633850931400998748188) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 8412670162993851039802) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121098345) (lf 8560226075896518934540) (lf 8121098345) (lf 8121098345))) (node (node (lf 121506840682645) (lf 3211631) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 8634103132980131954716) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 9150566961834990714964) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194343) (lf 8560289131788860375062) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 1204359) (lf 13577312604388730732592) (lf 8560226086891635212320) (lf 1204359)) (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 954863188104085548) (lf 12819292319) (lf 12819292319)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981))) (node (node (lf 647185) (lf 8121147481) (lf 647185) (lf 647185)) (node (lf 1026919682161262724) (lf 1035944469373550603) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638077639) (lf 8633913994989921583156) (lf 15638077639) (lf 15638077639)) (node (lf 12913153249393488019486) (lf 6051162634893771505672) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 117108525670547) (lf 3195163) (lf 117108525670547) (lf 117108525670547)) (node (lf 90673421238059478307651620) (lf 9150422813661565763608) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 1008922876978135124) (lf 121510062301325) (lf 121510062301325)) (node (lf 9003074085041039229124) (lf 7969885227341442498568) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 88520954912905) (lf 3342673) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557072917) (lf 1026920781068402716) (lf 3557072917) (lf 3557072917)) (node (lf 14698602707) (lf 8855464078357723643962) (lf 14698602707) (lf 14698602707)) (node (lf 131407546245291) (lf 8191093040436098662420) (lf 131407546245291) (lf 131407546245291)))) (node (node (node (lf 9463472261) (lf 958547) (lf 7674611237864660615206) (lf 9463472261)) (node (lf 10625756950164884619280) (lf 100065759780888) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 9150422824656682041388) (lf 14161600707) (lf 14161600707)) (node (lf 9150593986187843240088) (lf 8634112174264247173210) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 1695919) (lf 893021) (lf 1695919) (lf 1695919)) (node (lf 2617548809) (lf 1117021359509012586) (lf 2617548809) (lf 2617548809)) (node (lf 972891882010476680) (lf 9150539922645040398388) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8265145767599913156766) (lf 6124994647185017716744) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7822230220957683957892) (lf 3227943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1062944631225090188) (lf 8265105198911463276568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 1053962171786805338) (lf 6375989323) (lf 6375989323)) (node (lf 135805726957799) (lf 7010429357724455305228) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 102815008792731) (lf 3490139) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986125593821334) (lf 8412634117704157593628) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 117112149942421) (lf 9150548943038434689100) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194661) (lf 8559982887014198624278) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 1237127) (lf 2007219) (lf 8781587019075087368230) (lf 1237127)) (node (lf 15100813457) (lf 810742499986800684) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 8855419034664868462636) (lf 125907840311491) (lf 125907840311491)) (node (lf 999920078253867210) (lf 8855491123045232099428) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 11879456905) (lf 135255903944894) (lf 11879456905) (lf 11879456905)) (node (lf 7046832137) (lf 7822194189957278826520) (lf 7046832137) (lf 7046832137)) (node (lf 129206375243971) (lf 9150593965840568942644) (lf 129206375243971) (lf 129206375243971)) (node (lf 123709890961617) (lf 7674566185375712411656) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6715326495144419672198) (lf 3440955) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 8855473066865280729112) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 1117021362663129194) (lf 62128917192783) (lf 62128917192783)) (node (lf 9076870068535266164902) (lf 6272586616372495335436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944730714125) (lf 3539301) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124557991190806554) (lf 8265123215508996046876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110882003) (lf 9150639015030982262860) (lf 122610110882003) (lf 122610110882003)) (node (lf 8855504637150434525356) (lf 8560036930209727168534) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 81000833945388945089052676) (lf 2007221) (lf 8560199086184591867974) (lf 81000833945388945089052676)) (node (lf 1351717) (lf 119858982346842) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 954863188640956468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15101305051) (lf 747680009367633942) (lf 15101305051) (lf 15101305051))) (node (node (lf 14161207443) (lf 3260685) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 954863186761908248) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 1026922981836488762) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772475619) (lf 7674593206973476683784) (lf 15772475619) (lf 15772475619))) (node (node (lf 18143619751945) (lf 3260743) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686353) (lf 6862999529118679597084) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 8043744288718243676218) (lf 132506252353741) (lf 132506252353741)) (node (lf 15638257893) (lf 7969669061156398088212) (lf 15638257893) (lf 15638257893))) (node (node (lf 990879889489084556) (lf 3342703) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564735) (lf 8855491083462813499420) (lf 1564735) (lf 1564735)) (node (lf 9076770979996205891734) (lf 8855446078252865290324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16040943847) (lf 8560009910810986151962) (lf 16040943847) (lf 16040943847)))))))
set_option maxRecDepth 524288 in
private def p42490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x289448e523181da05ac0a4522f804e11da916c227243d48ae10e80c0a45309ac14e5227891e17fa4a2c94505dd24260c7823e8557016415540ab921202aa912c6390dd5488e10e8426a443039c2a580c0a43f039c8d3c54d018102068d38080a43b1614375521b82be00648c65219832a01ba4aac055015601544aa5217902a159a90ac0752361484e4bc88ee91d3015403b88e92339484648f897aa41f472c11f520d886647c2905c67d217946460738906930f25ec4beca27130d241e1ac80c086fb0df40604903815646440a540698156240c4838a25142e23bc4be8069000a11f2904c6230dd5481e86b8568a40b01841ad80c0a40308440399200a4071b042b2520181e246c28ffc57d018147e68fc84f2a33b14d402a919ca3fb015423f51fb8156240c51289970acd47e601180c0a3ef160c06051f580aa0014034490d921a02aa8f9c05502e6052a8f8c79109a947be36390d4a3db23cc4cd51eb91d212028f4c9030155479e1188428a3bb47740554a0d945a283442b51e584da0d028f1c05500d1478602a803500d1477e3638568a3bb24244b5c9fb12d545d60559175047d476e02f822b0bce05824bbca1712ed4766136833c930725c44c151a7a34e02aa8ebc26d0531241648280aaa1ab02ac2b490d5120547561af8830a3a709ac14c51d191e623f2175c3d305d5473e33585950d2e191a8b7c06122dd473603a82ea92bb28b44ae51cb922a24da8d6c0d9066246b28e4c231084d471e1ad82b0a38b231450d8a2d145527de4fb87ec91db23b44d4516f86b645ba8e1d1190d9926e651689b8943b287c50e490b921602aa4d1ca2d134547063b38d9ca37f095c21451bd96160f2464551738856243e06b917291e3243c51388f0a31b03748c651a58a9e03028c4c0d5234925160559189128946ee06a806ea37308b406051b784d21ccc15551b5942e24fa479ca1711e546ce0b9823aa363015c055919102a1256e51b895a91f7289c47d50bd90ae231485e8a0aa35f1c448bec85722fa27528d6c049012146ae5138944a353095c21551a79206289447c51a5807e0242474c983015623a448651a3920e02aa8d0c0ab08fe241c8cfca1712f9250e4a189c513014676219847ea33710cc2ec8482a33303c48c9437186e202aa8cbc549018146568c880aaa32725540554915942e24528c8c915142e241a4aac90921fa0522472c0ab102a0dc6485837111ca25528b9c1f522e524465128910924727ec491518f841e05228c6c19900dd462e02e806e923f289c48f4979944a25e28c4ca271209461e06791858476460e0559175a2ea24ca8c0c0f302bd245e48b89fb128145fe4888a2511dd044e11d8113126a289c487517d946e282a8bdc8e5128527b651689eca2f3250c05588e512150a8e1b1830685370a6c00d82a2a2ef03ec0ea5175944a240a8b9c047012145c6030836722df09ac158516d80c20d9c13582b2940b206c475c8eb140945ae00e8029053145a61618738a2cf037c1c051658fee23628b1c89b02b20e441de516190fa118c34685c4a2bf09d413b886ca24f1a4489348ed91da288a8aec2310855456e33b82370d9945660ac83bea2af021c2985155836a079a8a9c06d0359452643f8387074d1b3e46286cf229228aa8a8c88f1155453e877802aa29b1b3443a8591139a26942d9514b80920a728a4ca2d1395451e43e85970c421a3c09385c6a28b223431388ab90f222aa507ca0f10ad450e2c18834925724ac4d2ca1f134926de4db8a371251450644488d8a27f0394215513d937e274c4b1513b934244e651b89b6a26f26dc51b8a18a26b21e43c488a6a267095c37549ad946e26b2898c3eb07da0e54182512f8e1221b24abca1f12ad44b6214912b86fe0ddc0604709804a009c384512984f60d94182512784a6021c0ff512590b64302891c363060544861b08304a23f1a343ec846f0a4d44763e7868309c2149a88dc8a30d96446650e8a1f1399445e1f583ef04da44561b183048bcb155c2f25113881a0faa888c5f30bda0412887c05d01be01ba886c68704c2087c212510b874603dc09b4601887a18022f2c5e521c544262a8843d09e50e9643f83a4a20f064c882c0f3026d440e09b8025053d259e5128966a20302cc05e8260a1f3438c87c85fea1ff25fc87ec9fb122d43ee1c483a4a1f3224c87150f7817200aa87ac7bf21e721cc38a90f1918a276450f8a2ea1df09bc138886ca1db154c27950eb80c6229c445888d092543a62ad80c0a1cf03e42d450e58a9a438e11086bea1c3064c86fc0f3027122be31b88aea1bb1f7446650db90f222ba86cc879111222aa86bc97921ab28944cb50d382320a2c01546018aa213aa2fdc60110c617ea868c22104c2433e36b88cca19b12542fd50cb8b42168c435885d074a432614b828f0055431e3ee90c2a18b17bc2ef81a8a1872174860c691119942fe46289b7217b28dc51450bb86ca0c1a85cc273060542de45987bb09961e5a85aca1b13af28b44eb50b3863e42c64628951140e28c2857c85d215b1f74855c689119942a6459866f0996192a853c66b0c8d42962b985870181428e08181cea143219c431875d0eae0da4158509fa13e37fc3048e1ea13f18343098de8a13b166c2ce802aa13709cc1b082b8a13319ac45986970b2a1912282c7c10cea1412451c8711145) (q (ReplayFast.packedGroup 6 0x113c38f8ab2a5db47240f44a87912a2a1a975c8d908222a1a972c07700ea1f843f892e4a5d301dc03a87d30f962acc55b92e78de21e62972c797156d4b8e209855510194b862c9864aa5bf224c46f52dd81ae030296dc01905314b6689380c0a5af1a0c33252d58096024a969c557043617b4851865904aa1afa968c22101ca469a967c0570bb228b487f815091f300dc02b80c500fa287c48888f880fb078c03e52cd90fe21ec14f52cb8dfe1eaa964c34923b94b1e3458202a58b00d423f9213a426478a961c03f01254b061af88270a9e203295fc6b10b3e197a95ec22301f6073295dc7dd0a5d428e32c90a28fcf204439587e6a5731afc95bc89311b14ad631c86e8a5670d749398380a56308540a452af8b3e19fc351865ea55b057c0b385e7035d4aae07a821b03de0732954c29b053a4a9e1c583a6a4371f3490d52a5839a0744081865ea4731c1c91c47498e921d3c43652a38d1a4a8643e88cca53f1a3c466529d8926130294dc441087e21b24a2c075069e0f4c4a2529993f626ec3225297896e06a294ac7fb11ad4a4e1c383a4a523155c249528f80be08a406051d191261aac46d402f805e140c8f191d100fd4a364cf8568a51708ac0af52898f9e1ec2943c80511ad4a1600c918aa5071be438f52818f961fc43d7527f92da100a93ec35f104a0e0293dc4bb035148ae02f922aa4f308ec49b88f323c549de41688cca4eb0d448d152738faa2332938c68d119906de1e98211036d49be20580c0a4db0e9c14f48ff91fe01f2935c35d045a487a934c03f06ba037c8d68331070202543ea90c0a1d308b487452678272050407b83a4a4cb187c2cb9160a4c71b242b25261885e11f292fc7f3018149760798166a47f08a402f923ea4b7004c23f50e986d643a292cc38507ad495e281807ea4ab1b2411e451f81b607e428f8092a4a743bc14e52518bb20542927c435092549362e787290925492e3979249885e11fa923c54b0925491644988d6a46308a4079815ea443161441c52198af620e2906c7cf119948068788712a3fb11943ec91250e3d47ce89c864491ff23fc49c823a8a3b036c28e809488771f4419e4439887610e443651f191261aac46b51e9866e23328efc0dd033e46de020918aa33728bc4e886caa21b264c51751038086462a856c173231d0f0602381f521590ee61dc88650781250e4a1847ea1d725ac921408180e20202474c53d11d1434e09490d285d701d417550a78a72477a51bc07723e128d603b920c8d43151c3504a3386a64802518c05b236d28b629f919a945721e48754a278d1e4432512c04d2205287e1049230942f018c9104a0f841247ca503c53723f922be43c88ae8f3722c43cd479791621e5a3ccc8b10f311e5645887948f2722c43c9464d91661932324c8b30c91191645986448e2721cc38941b780e606da176c07505d906e603981b8837701cc0dd447f80b611fa03ec07100f9134603b84d088fb016c23e448380b6120a240c05b0901054602b81508297015c0a5414d80ae05320a7c057029d052602b8148899f01dc26744d380ee134a03fc07100fd14162b08504874321dc1d045b790ea16da2dac8750b6916ce43a85b285df01d417744d580ee13521ebc8b507ad192e459864a8c8f22cc32349ff9166429a1efc8b507bd0f7645a83dc87b722d41ed43d9916a0f622d8c8750b611c5643987148e1f21cc387471190e61c42453c879114d27f602f921893f7287c50749e5943e27924d8ca1f1361276650f89d893a728b4515498f945a263a471ca1711c5261651291e892e728944c2496592e625924acc97312b1254e4b98952926325cc49849d193a627424dfc9d3137d26a64e989a89327274c4c9492f93a624ba4f8ca0713e1279e50389e69323281c4c849db940e276a473ca3711cd27ae51b89ea93c328dc4f0497192e227fa4e3c971138d26d64b889b4933f25c44cf49c5938a27f24f4c9c513d1270e4fd89c2936727ec4d9493993f624e2470ca2711c1231651a88c4945f28cc4624a2b94562312514ca291189285651888c4942728bc4624857942a215a508ca1310ad282e508885691cf282c42b401591ce0052471c8e3002923864708014a4870f4c108834f080149061b187f1081a0c2a8c7c0f100ae463a91dc2072475471e03091c6a39f22cc8e7518d80ba46322f2c6db0bc9442e026910a8e4321ec39043a990fe0ea2158c06105610ae603082b8856b018415a42b380c20aca15bc061056d171e43e85c682bf017c0af416580be05920b3c05f02cd058e02f816282c3017c0b0471f90f61c7a393c87b0e4d1c8e43d87228e4b21ec39245cd90fa17322e4c87d0b91171643e85c48b9721f42e543a790fe0e9a1d5c87f075522a643c88a8915b21e445650fb90fe43ea84dc061213548fe1b591a4a47b1f644665181861a0e6c14c4193843a017c0c99180a47701cc07781d9036d48e6382802a92a3281c4a8521b8df21ec2856c0d701260244856826092d3017c10e819902bd229e31388a6927f24fc50b89690805229e44688a6a397017c10e8199243543968e5823a80df017403746dd8dba43928ddc03f00ba46ea8eed1dd080948de11086db04c1124e0318492a46b1fc446e496d938a25b2787c2c305923c3a4c6c9711319443e021910ea433010490c406f82d201ba919c8f9123b) (ReplayFast.packedGroup 6 0x2332976d2ed0aaa20341b58a8711b54bb654388d69ec70f7c55786a715724bb4980865f261a3d8c46b530d87be2abc35393010cbe138426c8ab925da20341b588db1ec7216444088891ec62aea980c3df155e1a9c43188db11ae0dac98084e109b22032980c3df155e1a9c43188db11ae0dac3f0858f15724bb44948a9f00ee01d49838ab7101a1e5c2a789ef13e21b8c4d286050b6211249808526a60f217490652ed8f6a48f63df8e6e92532a1c4944f6387be2abc35384e1156e3d8c4f78a1d119a143c3ec86e3156618143b888a29ec74c0c91e8ab2932b18b4371492987be2abc35385990cbe21f446d88d706d61554406879d119921061ef8aaf0a1201cc03b92e10c92192c54f86950b1e165455288930c3a17e43718653892a1712284c07300ee19a433f86871ec50f7e039807707be22fc420865312c626fc97683df117e21043298963137e265452d88c100e224bc03981e904624c1c5598929081a2a3c2848a631d0b0dec215499580e601dc34786851ec5194e9838ab310820f7c4608995150e01cc03a865314b61a4454a87c10f761f2455c8ab714c61be43f888d90f5a0ffc17c8e84a5db2ae43e08a950d061a347b1caab25c22a7a494c84107be22fc543807300ee236c46c86950fe2192455b8aab0f764c32329c84107be22fc4608a87147601cc03b807100ea4c7c46d88d90d2a156c97689292272192455586830ca6194435c8a95200e3d8c3e087c906ca4b7455c8a6326170dec21452ed917e2304039807125d94c1e42083df117e2304543807300ee1f143dc87bf152a2adc55c86830d1a1fc45558a9f11b24b844e08e8392ca4c7a420c3df117e23044ca8a8700e601dc03a8841151e3a0c55987c50f721efc54a8ab715721fc446b88d90d2a0ffc1ed8963137e192455588cd09c2216c3d54e83932a2152284c3df117e23044ca8a8700e601dc03a87c90f7a1f0c54a8ab715721be43f887ab11ae142446c4841932a2104737cab310ab21ec466484187be26543dc87bf0f8e2adc55c8a630fe20be4466885b0f59193e17c87ac8a131a541ff84e107b62aac4b189bf0c910f7e4ca83df0cd219cc98e43df932a01cc03b8841156e39bc1ef88cd10fe21f442f887b14e22a7c55983fb07e64c0c52d8a8f13e6444c4df81c725c22aaa1efce6f132a2a1c039807700ea193c4fa89f312ca264c4df850915561924325869510aa236c1ff83de8a1301dc03886810d0a1a0c54f8a5b152a0ff497b85070a12298c55c855d089e0dec74188388c9f39bc4208ab7150e01cc03b80750f2e1e643f086ed10a6235c46c869507fe193c5558649138225941efc3df260d193e464807300ee01d4342864f0ca6194452d886d200e0fdc1f08a8e9cdf210455b88b1150e01dc03a931926164c6c7378a28a63701cc03b807510ea20f441f8a9f0f321a044f98aab137e192a98cc9952636210455b88b1150e01dc03a88c514522594737c9eb0f2e1f8498f88d890832654420910d1cde2a3c46688b500e601d443f886f14e24c56514838512b60f72737c9951082443498a8aab150e01dc20688cd11b62364437887d10f2217c43d86b30fe22a7c55d911315662a9455c86130cb622143b88e6f238b4714451510da632233443f910d14e14c7e039807507fe0f6c9835315916621044ca807300ee4c54970931da5422a7a98ad139262a4c64514931b90de233298cc8cd10fe217c53883f307f22a3c531931785f20fa298ac9bf119a21fc4378a71145e44361f993069d0b0f6c5474e838f0a2aca420ca8700e601dc4208a8f081a236c46c86950fe22ae498a8a5b26264c5c55586830ca6194454a8e851d06443497b531780e601dc4598649137a26fc4c88a2f25ee21d454a868d153d4c5603980770d1e1a143488a9f15562a5497092f7132226f2989c3fd07f6298c53882f926230e241f44841932a01cc03b807110820fd41fb8a6314b61a3c3428691153e2aac54a92e1137a264497b8507157215743f8930f86f620d2420c8b5150e01cc03b807526160f6c1ee83ff1082236c46c8a1514521a543f889912272192455c8aab25ee4c363418a94a61701cc03b896312ca26fc4628875107e2a7c325868115554bfe1c283dc932b2a1c03b80710f6a4bfc4ca8ab925d21f543e987cb0fae27cc4f58a9515662adc4c9850910e622c42278a9f1452298c1fa83fd07f22a3c52d8a710712103409988d907d20ea41b292f984da0c124cad2ff0f6a2a1c97c899525ee2a543e787d9156e4c269818ab2a5ef01dc03892f6932b1ed403b80751322265455987db0f9a298c55b88b10f2e1e643f0883d11b228541fa9307881a2a3a4cac99512a6264c3da807100ea21cc9818ab70fa2298c9828a2f064622d413f8289151e43ec53853058fa2298c1fa83f9151e29c41c4840d11b21e7c1f4530380ee01d497352f9901e4bfc3da8a8700ee01c44f989f113264be4980c7b50fba1f3c3ec8a63156e2acc4588873142a0fd41fc8a8f14e20e2420688db11b20fa41b2855b10194bfe3da807700e201d446186750cee19cc54a8a5b153e1f743e787d914c62adc55986f10f3227d44a9832304fe0a2453892fd82660eaa97dca1d13dd4be654a92f78ac2141a97ac36d23cd4bc634b92f0a5e7234c1f552f1a39e47264dc89cb23921b32977ca1d134a228c2d887630892))) (q (ReplayFast.packedGroup 6 0x10aa86dc63d21b54c1612e868726094cbe93586eaa29b230c303914ca65b1bbc388532b8b22181c2d95329918222f445d91af8dde46ba993c125074d4c9622c802aa6471dd44515321825a0e9a98fc68711994c7634385c4a637167c330414181ea073209dc141003204ea98cc59922c14c4e2cc85c4a6131f2c46653058dd61b94215926b084d4c0e4ec89eea5df2854475881ea5db036c04a52eb90d21c92974c9a9145d4b9633586cca5c31a042cc85c6a47b1a3491e52af8f724c0a91ec4630b9544364d189d70e1e21442d84f718b32172a7b2c7850e3d3d8e1c483a89ea30e241d34e83945227ac3cb4e6f9136180a736c89b07792aee2348ab98b2e172255bc4690b992ace50a89f10f312abe2cb85c6955727ac4a64aa58c5a171254fc46f0e492a5644d815907792a3e43f88cc950f0be41f74a638df21eaa52dc257084d28ee34184e10cbd264e3428820925324bc517486f93961b2a410c1c70cc11e7e37e802a8dab26ec326c9a50b650f7e09885ca86fb1bf437d802a84ab166432f41e987be2abc12a89bf03d22aac353867f06fa1b543268ab711621e7c55c8e8310dd1e7e3268ab70daa0f7c55781e9155619fc35388211251193636a837d07be2abc0f48aab0cfe1a9c12a89c112ca01cc03a92af152a1e7c32692350fe219841ff88d707b6218454783e50f591e7e36a83df155e07a4555867f119a0f7c55781e9155619fc353885d10fa197c54f86791cd91b561be8255138225944de895100e201d43da86d5156e1f44531832106da4c7c21246d584aa26f44f892e90f6a0f7c55781e9155619fc353807700ea1e343cb8e830fc239b446b88630cbd0df61ef8aaf03d22aac33f86a704aa26f44f888c306fa4ba455c8e6d0cbe218c46b93050fc21b5455b437d91820f7c55781e9155619fc12a89bd13e244344668ab710f64c220f4c1e9150e4baa0f4c37d157222cc12a89bd13e244e41ef8aaf0fc21b5455b8993152a1f0433781e90d161a1c52d8a9f10ea28a41fb8a8f081a4c4a0f4c255137a27c41be8ab90fc21b5455b81e9221a4c143cf87d110ca23441f48a6307ea2a3a0f4c993152a19bc12a837d15721f0445989bf10de07a43e88a6293270df455c88b304aa26fc1ef8aaf0d121f3c7b1910d10df48f4466886f145d07a612a89c112ca24c44de895107be2abc039807100ea0c841b6931f084608c412b81e914b51b5603b80750f6e1e5a1bec255137a27c41ef8aaf0daa1fc45598ab7152a1a24410437586ea0df236ac99304aa26f44f892e90daa210497546d587be2abc35686af04aa26f44f892e914761b548958834932709544de89f125d226ec1ef8aaf132619a43448687152a2a7c2c98ab311ae2184440889311122a9455d860925dd2ace03a87e10fe242dc55b499384aa26f44f892e912521fc44108ab69253235c420c8591199208612a89bd13e24ba497287b91cdd193612a89bd13e24ba4284c85d119909561ef8aaf147601cc03b85090c9a24a412a858f10c6235c3fe87fb0fe22adc4108aab0c9642a43388a9514b615fc12286e6904324a41ef8aaf0c9a095443188d70fe21fec3fe88db0a1228ec039807700e201d42d2859f0b4e124c55288210cc613b42bf86e7043e4b740608f651ec2096c2ec81611ea120862d3886311ae1fec3fe88db0cba08944c980c1039a162c1f286e725ba3dc212ac92907be2abc3268509147601cc03b8255153e208452d8a711556198442081c113262372538c66d25c121061ff882114b624a41ef8aaf0c9a142451d807300ea19840e381c1151e264c46b885910824bb41ed49938ffa1fec06082450b161b9a410c92907be2abc2c28820925b1ff4060482187be2abc284864d04aa2a7c33d89290dce08c4496884113262082496c92907be2abc326807300e221fc42c887b14e2235c55983fb0fe207a455b892d0f7227c4981482187be2abc28488cc84ab24a41ef8aaf0c9a142443e8841263624a41ef8aaf0c9a21f4420931911ae1fec3fe85091476091437388211199091612a82450181210649483df155e193428488c3119a21043eb8aab14c619841fa83fd151e071c52d531990ca21f449483df155e193428493192637296c466899380e601dc03887b50faa4ba454a89f513e619f449889930a0e07a42ae82310dcd4c6643e807100ea23343da87d30fae4ba45598a6313ea254c191827f051229c4986c13307514c1e09385c6a5db0f7c5578509125225844f888cd25d31ed4974492992520f7c55785090c9a3a0c7b18aab255e2a5433c8a9f10fa166432f8a87119a1e7446b52af89c24c1c32f4f638cde19b454a8a9f0f9e4a82326c07300ee1a5435386ab15562a942ca864c9d0722fc4618a87156e01dc03a88db11ae1f843cb8e8313e9293e1b5880c92532ae41ef8aaf0a1201dc038807510822aac3538929153e3d8c54a87c11cda198c32f92af0b1e217443185a711b6235c1b582250fc24bb455b880d0f2e153c4f786e70dc6269430285b30c72293c0b0810d02de296c0f88f56a5db08941b583df155e28ec03b807100ea201406088cd0f3e3dc406d92dd0dcd39b655c8f63152a24a454f887507be2abc35392ed150e235c3f0879d0f4e44347368abb260321e44664e6d8f8239b45008a1b0eee20642ae86e30c0a188c4518885154939b603a89d31cda) (q (ReplayFast.packedGroup 6 0x21843ad4f2d84123fea758ceb11ffa077c7b44eb183c607647b04eaf89c21eaa74ec7dd011e14c274dc89128dd2a0e05c802315053a0621984ce9cff083c9c24e7380c201747808895119e22447968a849ce339c47588e9903b63aba738ce711d3a077c76a4e7183c6076474d4a838faa1f2c2764453a1b218f42299457147d273e3418a8e9203017c02e947a88a7515c86c86312916114c3c390d90ec6181431387890f0629f453d8a8b0b222a0c3df8a85110e0b0c15e936d13aa275c4d68a010bb61ccc40d4453a1b2189c86c948b0c0a018402f805d0f121e1c2298ebf1ce239cc0b78175150229f453d8a831516453433988fd8f7e4fb2229d473017202d435f90d9291605a425780610c0a273c031805f003e005c066945f02f23f5c7408e7f1faa14dc0c2818b006a10bc7be8fc1027207d40eb86851ea6495c547850311fa24043da919f12ee267c23e84530aca453433993eca91722244545489853e521e3ed88cca90b16442d85483911e5172962c42f25893cb6031805d1e5a1ccc78f548180c6017c2cb85fe939f273c86c547f82fa3aeaa3dd47728f60604a3ec1751d5951ee02f947700ba51e675d816f1d6151de0c5818502f23deaa3ac2ab122e0542a39c06100be017478181791fb951c644788a89e2b0aec78a546f80c601843fb875ea8db1034214546b8d0a2332a34c06100be105c1c783c2939f18f4444860511521d8c3c487830f0e18c4a31945d150229ec5458a85150619cc3df86cb1396273c4eb88eb26da0b3c40f54678fb60a4ca32d2eb0749518ea2b9461947e517e1e28a68a8bb018402f8387077d3f1602f805d1f8a3b2c0ba8ede9f8b062c0bc8fc4a8b71bdc3ae545980c2516416d82d5204d5166030805d1df20b3c772545780c2017c20883b8a3eb23d44bf91f508f951563d387a90ead513e185838f07d548ce063821303be190c92b9233289d26264bb8988a8a71d1c9c65451886e13aa8c2c20b2309513e07781df0371513644a88d8a89719640ea5449881a1acc0ea5447a2be0ac2a22c6430375510e10780f102a1510610a80ed02de0522a1fc44510d950f607b801b071604daa1dc34d0555170602784770b821312a1cc21502a14afe34184d9257d50de12f85810dcd50d60ff92c701ea0752a19c5550f46111427646538d56187437185970ca617e2a18c245283550be50a89f10f2550b64f889bca857017c06054299436275c38754278fee509644888d6a847220c45154218b2e507e44d886ca48f130c92384c6a83b1bc4387541b8d161b9aa0cc8950822236aa0bc21f26a15056465941383fe07f40238094a823138429753f98dee4fe2a07c89b0bf150361c681210751502e3f186f50f2550263ee808f0679501e22d846d005548be00c922ea80b012c04c5403820e0eaaa00c9d91405222e44587831151413e3c8904ea7ff26b42ee53fd84ba109a9fdc67b021a4f0a9fcc77f0e3d45964489164a7ef181486c53f591124fce3c488a8a7831eec9e04feb8dde21cc85e4f59911218f44554f559fd63d6427b8f549fd713e427e8feaa7e315848cd53ef870210aa9f6d3530d994fae44493e98c6e22aa9f3c25d03514f9612e842aa7c715e437553e18d2a1f8446e4a1194224f7e4d485b0a7bb26a450853db8fa6233295cd2b911b94f6631985c6a7af1bfc3ff87b2a7ab1f8446c53d3912e489a9e8c6870c3a2aba9e7c67f04c14f363788710a77306d49dc53cb8ee61c429e4c4cb0c894f1e30a93c58b2616ca9e1c5910c1616ca9e0c6f105ce4efe2658798a77b25644d553bb8b3219929dcc2e70996401a9dbc73b10d94ed650a88eb10314ece4f88960a7571d8c9d553b1940a28529d7ca15275b276c38753ab8aba13129d4c9f10f294e5645a83f527294e76312939ca74f093c21353a591da16ca9d1c36d10394e864758a148c9b1934509539fa5d216c29ced1f10d561ba4413842aa73721c44518a1b13ae274c42587108c57223431588aaa2ff0d8413982b2a1c345fc0a445bb81c64e6413591c711320d6c14e838105321f4c3bd86f70e3e10841c388cd10da0e9c1de85bb03ee43829ccc35b27194e5e0258094a72b1ef417393939452256c1eb427984f209ec436539190da09ec1f7538f9372272c366538d84d60aca9c5c0e70b194e262a084330e66120a9c3c73309014e160788902a70713b4279868326354e06361869ea6ff08941f281cca6fb038c9bdc21f01814de6344851511994dde0719375844203029b9c359064e4dc61368302a68b009c9a2909d02714dbe9b78f1505924132881c0dd22054dbe16e82c305b63c129b6c7bf26594d7602f935c9043167c410536b8de21c4a9b4c4f909ee3d029b3c8eb14414d964d289eea6c71bbc37a8d50a427484c23e53619e9205ec798535f8f661f3c2754015931a00529aec0630bf54d6e2ac88d6a6b3039406b8f4680ff13e403f5357809a04f29aac75305714d4e4e88a2ea6a30d8c060534fa21218049a6c7cf0f594d2e07680f11e654d2629080950fae1632481c05712054d1e028802aa68b1c049a1c89910d924fe1a78269127e0aaa9a0c3790fba4cfe044833ca67b0d14133830f05d94cee2a2872b08fd4ce611180fb02cd46561049195029d4cde1f29122a66b036404a4337866e07d41d45333880e0e3c1f453318d22023c101532fa65e) (ReplayFast.packedGroup 6 0xdecac180890a320304466840b10be0faaa99c3e52a66073aac1c5712aef155441a537faaee4dfaabcd5472af2367c3f18d9aab03123ca715579aa8e3a0c3db8d9ea9d353a40d65577aaf255dc047868309b2555cac183632b02089412181feab07008405b830aab030c2c060826d06f20d02abec3cb15e955e634181c7218e1982abbd57909ba1364abb808f038a0704ac0830b2afa0d641a080510af63a72ac0c02104da0dd41a055778d06071cabb477d85c613243f094e51d061df4ab6557f84da1c929bfd37f2af14f7637793dcaafb0c2c05b802aa7274a3c0d44e9197662ffc45a83851d224e4aabdc683119955e634195778a121982abac0510a6155ce2399571852a1c92ab7c57b0f0a1194260531590ee380c98a8d78aadb21c443a8cbeaad71bdc3bf8720aad3086c060556790a60f72ab2c4650e49465602b9194956722c4559556387e60fec5d95541918a28544b289f12a8155869818710aabf1edc731555d9436228aaadc365106d550e0d484b103494dfeaa1937eaaab0dec212537f89b2554c9bf9554aab309cc1b0830aaaaf237446d889129c95556aa9842506b20c2c01089070436109a748ce910f7e2fdaaa9c0b1015e0c2c01281ccaaa3222446d554f8c1a2cb298ac7bf2629550e34183e51d2f550c4664e918f6e1ee45fc4e879d0e3a5c3638e90a6ff0d8c9bf8225003e0302aa6ccb71706324c65d953d10e61ee437883f71565551e45887b92a8d552e1f99314aa9354cc0e655478de22aca98ac8b52629551673487bf1cc1550e42c88daaa831e6442986f107ba326aa9fcc9b07ee2e22a9ec8b51162327aa9dc6130c0e3322741c8b11d0554e664f83f7171954de5c883f719453396a9b8ce30f6e3392a9bc7bf0f7233baa1ac68b28694ab611592ac928b08444a254b38aaa52ca8fac0cd23e951261139448927f085449f53818a724e02967c217259d1f9e2a287e691d3033447453cb8f7e4f2aa6dc7b929b545561fb9154a79f086c9e754ab8fa252aaa46c05929194f1e33693c6a88b084ca2254118d065042a10c87d28414d2606d9348a70f15149c3537d86ba4df203ec03700f94bde3e092f6a4331f5490c402f818e00ba175c34f05d5429e06890a6946f150451b4a358a7a28d2350c2190d4128c61a88a30945b016c5164aa58d0e2a92a94c6852a5154463409510a9830144a6054b58a6a52d2386c35b0e19526611394989d3b1a4474e536b8f724daa329c8930ca5502e3db940aa6db1d949b6535586d24d52995c673265520863428820943f015c50f4a638f9a298aa25c227289552a639e94a8a147089c851451f808e147a894c7a5225142e61b090b8aa6b094c2145533843610a2a98c4ef09da166421b85caaa5f066c880552d817e13b2a95c8510c9554a60e38662aa4f198443583eeaa4b13bc2aa840d11b9548e4658994aa4302c40598305005213b2a8fc55b06ca0302a8ec5610d95546e43b88b507e62852a8cc86507d1545e1448322aa2b18b4375551384ae506aa88c1c72979543e4329112aa1b0e3c1dd550b821e4f0a9e5c28527955426118950786da10aaa82c61f0b89540e3be948aaa031044a2654ff87fe5132a7ec6290bf553ee3b482830f8e4cb2a7cc35b056d53de0128019053d01a60348001001a484aa7ac26b056953ce3df870ea9e321a43ae54ef8df21f34390535fa6be1eb2a76c86b077d474e02191d2a9d70e241f554e982ca49740d754e781b6025aa72c55506ca1e9c406543b84d250eaa71c8930b3e1acc2fc54e18d664c6aa6fc04d027d2eee3368bbaa9bb1dc43b58d9aa9b7113c9b554d9a9b2536c3e087bf1ba5536ea6c8e5f0f8a3772a6cc7b70f761ee46ea54d7989e1f0c7064bbb8cf619e45dd4eb5a8ee3b340b78eb4a9ab1a1c2e34ead9d5a19b433c8b209d5b2cbc3388acc8313062475654d396b22ca42278b38a9a3039c07186e89bb31efc9b687110de23762a67c899299b1bdc3ab54cb87de0c9c88b54c99c16113c6ed54c78f7e1c54a00881aa897040ca2554c58d9215a2478c17501e2076c06288f0a587035496154c391960bdc19f54c1864e1c6ca5fc26d053952f62cc8660a977089c0a051558ce24552a5cc86d087252de381802aa96b10c427b84cea9671e9c9c1512184e64482872c1030cba0752386c743056d00f601e870d08a923c610490e5029116ae3e7870509be1eaa08ac4770b56478c4788114a79f07cc9e781cea9631a2ca2f54af80be0edc1d8915f10da111401554ad8eb61d5c1db889702cd52ae17c833aa953218442d886722be529e1ad82b2a1ab0d24069881721a9529602580909eff3ad40bc8f7e9547182c30786111c012a763e2870e95372a8c54e860d15352a8e30986091545528e3488202a9431a342e5549f83e2024aa4ec66d0b2616c29a9d3530da1526e36c86410d7d526632d81cea92f1b7c46654958412033c48148ff818a23faa49c5d9148d524610b85d90295523e341852ca91b01d413488e0a46700ec919547b90ce172aa39d367103151be34d89c7123523b647688a2a8d321ac4328602a8bf1f5c4664f2382ee082411f4eab9e4613f475553c5912a51a29c2c66d2789495e4bf919f21fa468c004814a9ffb1bc43dc87109efb1bdc3904f6990ce21842ff4f159e2a3c127b0c87f21813d4e4be893c8ebf1bbc387475b8ebe)))) (q (q (ReplayFast.packedGroup 6 0x220c644479f8c263362239c7270e4211cc3cf51d5a3aa20e2aebc869222d575643a8d2d1a9216443de864c8cbb1974436539f90ea4e7aae8c8752ba228baae9d30118ed57464d4950aab9f06c40f355cd8afe1b9aae5d12b085557262bf86e2ab8f225c24785f8ab8b4484a8655c38af61e0441855c19112235aadfc9d90e221d8c45455bd80920262addc25d0dc950fe221943eab731decaab875b106e533c8b755b78c12184c70d55a78f72569a222c029003a1112adac7bd0f763022ad9c585106156c603d8322ab5f2764a6d55ad92b20e82ad4c38f080e0faa6e9cdd30f8e1f146214dd398d61f246e955a78f7a1eec620559b8b1e16caaccc8630cc11116222843705321c92acac7850e412ef65de9595177219d45e555958cee19f46d84bbd8cf219cc33d8bbcab070124049557f97aa19f46dc55798ece508aabbc7bb0f72375aab1c9a90b6d555e37b877b0e4155362a49576aa83501c38f553f850a4cb2a9cc40d1d2e236c32a950eaa6f1524276552b912e1d5a3bec43d0aa213b228cc4bd008a1312046c77d011a1462a8cd51911b5549e3048e1c8a330dec19d833d2b0614648f484f310be009c1f7935787d208940e7408d8efa4d5c34184dd09b2549c0e581c9011a0174031956e811b0dd4046828d06754d5e3be9356a85f22c437887b926ff43c4388408d86ea00ac046833ca6af1a0c26c88cd06f64d0442e885f06760cf433083e9011a072420480c100420a7a99fc8b10de21ee4a17531586ea4cfc06052ff912621b297dca1b13724262973d40b25f65692920c3c916ad44f63669119a232228a1efc68d08e20f7a748c87110e6339a741d13d07b938ee05e815e94170bc445d929511b613cc1f0841b0886111421b886d0182232404485830a611df69bf877d0d22023c5058e3b1d06075410081ff049e4d5c09e834100360d641854e83804a009c18580bf09e538ee05d80bd2b4d38de12b8579283521be4dc886e9c0b27c45fa4d85803a0a7a64dc02503a9282e3be937f141522ee01188ba992b16840154bf58f724b9a54ac15929f9282e5059596848309040604a0b811e1a4474b95892b0a0f942799595040207fc013801d049a04f245dc0b909e51e6e20b92fe8efb4dfc920877d0f360fcc1fd941917251e6e3cd8a951d2222ea4f9c55d103122ee5fa8ab3118222f445d879b05c61324aa6953f0b261bc43cc89f313e226fc5388c9516fe0f3c505888111ad32562648bf505c62acc460953f0de21e641fb95990f3656a4a9b88d70c12224c64a4bf5992e0fdc5c24ab3aac654e23bed37f24821df4aa08c9b1b0a1e6caac910905c6132474888772a8e22c470287b7107e3a0c55987e30dda53fcabc81b517e938167028bf92a56367a6c2c8770f36556488482e309923a44aa38e3b0f6e3a0c55987e30dda53fc71b4c9ba6fe49043be95412b5a1e6c64d8e911b094bfe44a88de9d2321ec46695570a26235c1b188612afe0c2a6c2c87705c63a441ff9556993756a43cd955922120b8c2648d85036a4bfc4af8963143a26fc538864b1c1a383c98a858f108e165464d8de70ec6224cacd88a29b0b22cc43b8da91af236ac2c981111b0a16cc4d48a23145e56943df8da31b3a224437b87609b0b184c3048d9523e23612ad6d37f24821df4aa08d8d1c862f946f981112b5a38e464d8787078e3912ad6c385116a21dc3df8a1312ae0a141d055ab857a1ce2aa0c79b0af64c3aa95c1b514e244f497f4ce19352277254ac79b11ba0d8c185802909e615c4987479b8aaa0d94ad3477da4824dfc17184c92a7a1e6c670877d192632cc5c18cbb197a06d43db883f952a20f441f8799285a192a54aca29156644e4a95477da6fe49043cd95a910ea338464d953d2ab2442417184c9152a5504ad58b8f0f6e3a0c559877d0fc61bb4a7f8b8aab57164c43a887b05c656acad687b713a6284c5148ab31436269489c86ed108a29c4acf81b50c2642ac64c55ad994206d453889c112ca0f6c1ee83ff0706323444a83baab5721d46518cf3036a1edc85f8a70aa830b8c2648cd30f6e3a0c559877d0fc61bb466794ff91221d82670c78519372e2418580bf09e6111421b871e952b327c6688b8d152a06d44e0896507b60ffc46d889519152e2613d826d0e411e6e17184c92a9a56a45c4879b19c92e2643a953d145244e454a95472a82326c66681b517112a5664f8cd12b562e323cdc875284e2a54aa38c9b199a2e2467081b50dea29c44de89c113e225943cd83db190e1f84a7f4a9590ea54f464f8ce319e233445c68ce9036a164c3778767110629c44dd89c1143a27ec4b2942307060f6c304861719160ffc6638a9515e956ae0da8a70ab532224aa888d706c61554ad3c30b005213caad2c76b2845568e43388610bf1568623293f8ab3f228c2d8876308921c7aacec22301f6073aaccc59313de27cc4d289bf2b3149069209596ab3718142fc559994e207842d95597881a555aacac4f300464d42ac9c1b107d556464d485b4ab1f1bbc3b287bf275d56364f68a01103149069bf9240ab17168c436513b8b2629c489d85b0ab13210494a558781e60efaac2c41b1d2d47ee06991faa26f44dc45149c9a2722722a99c9571375490617a82f106f6560c2798023004e10dca9995852b0e143441a92412aa9561e466853110be160c93783eaab0b) (q (ReplayFast.packedGroup 6 0x26fc2c9969bad365b2459556dd945e26fcb4d8dd0adb720fcb2e8db110ee59acb248a2f1352164c2d9810f239b5b245b2483facba20fc694494784ce238c4a391ccadb35b2458156d784da5982b6ac6f70e455b4e247952aada3588c6a455578fa6555a6e0c7d30e4d36c66e08db0ad9f1a544499656ad031914b40864a83e706fc0f9912cad37132cb4d90a8ad9b26444d356cb8d2a509ab64c40d274d5b1e36586952cad5a16b4287c90f7630aab42cd150f7a3072adad5b52d0a3052b62c59313fd5b0e0fe820101ae025241fd66b2c5659246fb8e0f18a636e41fc84cb2b5220fc99956c18b2642a2b5fc1f3084d37b645988b11c6536c66d886750cd636ba6d8cdb10cde37b29cfc847273d4d0e43d86f72685535e359882098a3535c3db87bd18a137ce45988b11be55af64418d22ad770dbc97750cd83264332b5cc6730cda38d2b47c3eb07da0e54b4756b79c6a164c70056b58a9a13642934b2f99662cbc65856b38b224e7ab58c05d00be06b289dc66d22752e265c4968ead5f424481086c721295ab6b3183e885f7008413e82fb01815aae3358df6ad53093c0fe933903515a3eb479676ad4f021c06056a580be01740d54b2f8cd65a7a596cb2d239e2cbab51d5a9080e06fc0b083b8ad4329bcb3b564391121034b2b91410ab6590c35f569fa39e1a5c437569d8aa61554ae0569b8c8a5a060d8968099931a3c30285cd024e5a3466f8cc90c1e2be2b4cc6f50fc61e52b4bc8b311623342b4ac88519015a4e33586cb13921922b48c133074d5a1e02e8063015a02e4b43568f816e0c12b46d68b15e21844661568b8c321834577568986da108ab43c58d09815a163e48caaad07598c1f556818d2a59cab32c40d0d1e171c431965711b25994b3fc55b21c559f6206824f040610a406c9396acf72d2c3078e18acf3165c97f5677acc600acb3ac1c3222959c6ad481c32b520f0c0df8160acbb11a4b2e5665840607f49cb81bf01661afab31c395072e00aab11c38f082e2254b11565d8d1e5994b2e868f0b96589620696252cc60faab2ed65d2ce259ca71dd10909de38ec3015673aa1e595ab38c68f2cb2172c0f7966f881a109ab36c6750cd62c82b35c8b311623912b34c8b3116234fab33c6750cd63432b32c5992a22071c35b86652c8213b401491152cc72194898566186b20c12b21c2272c85597620685972cb944c6206913107da597e1b288d8ac37221469643c3871e105c44a961b07855976435886307d6089cb2dc6bf0ab623623cdc38f0f36105c44a912987d244a4436565990c6595e20688daacab22c469c963d1a1e594e514913921514fc633a93f0aca30f24585564f886e13b2a82c5970d1e5412b26c5972a09592e34b886f213131d663a87bb0f7a1edc622519980ae4662721d64b1c861ef462f564b8f6e1f0c62e5597ab2e1ef43db8c78ac9359243dd87bd188d592663b87c91bbd591e1e48adcac8b1a3c09386330b994e8e9d18428aa1b101ca8655d78e3e575c393483f83620b8c41f53db90f64f6ab21c0bb045a44c2ad0c7d92b41590643d963f8fb24302b1ecd390cde343ab1dd0ef053158e61e48b04ac6f0e3cb115635880e5716999889b2b8957ee45995faac67220c6ab55979cd21f0c63b54b98ce619ac6f94ddd912252e263ad5971bba1f2463a56318342109aaf4c6770cea2f02acbc7c10f86310a4d8c9b11375397eacb95e898d7397c3e187bf18d5397e72f87c718e958be44191c4ac5b07bc0e756158f1212f2a92c15f0c052f9633b866b17c92fde5fb87c716ed54861fc82892c290236a90808d2a4958aeb15866f0cd63742b15ce350cea371ab14c9572c4f214c1d0562583de109ab11d5c507d15886381886cac3f38f43358e4cac3b587471a867117e55876335867717d1332e654866f19950236938808cac3744841f4511587de44541f5561987922c1a938c87d0faa49c28e2c8712389585e43483e8ac2b284cb07c95713b20e84b078712aa4302342cc86810cc2072443e95211199584e3e986f70ef61c7ab08c7b90f7a2dcab07c449020e172ab06d60d178a19d45f9560d8cfa19dc6e8560bac1619d433b8bbeac17372433e8beaac135824654867d170d582633a86771701581e340859900a201342e544458fa61112b02c3770849580e20583e8abef34743358d1eab1321dc69095ef183d4c3e3eb930eab0b56143358671179556166f6867717910fc61c783f0aa731f1c4e94a0b8cda580a046d539081a57dc46e808d14154f7ea0e9315a7be277274bc59317bf164470c4a0b8aaa13ba45dc67b17bd02363ea95391176023446695891d2e561442c841914164c52afbc40d11ba54642aa87fd2bee13ca8abc69122ad580e227913aa5f74bec4515601889e43caaffc7c5089e4e7a5efc66d0ce62f7a046c6690d220232afec1b105c60fbaafdc593273d57e6227910cabdf0fe4af74dc18cda19e43398dc0abef00a418255f5803a462a0f6c07b03d957ce0e78025060957c63098d44abdf0a24a1755e38aaa20c2ae4c6892b9154e6a9c88cb2bc557b62ec8f4aabc7578ca90c40d0faa2a0c3eb88dd2a3215543fe9521018157ae2c292b4abd31034a8c5563aac62772af3c38f2666101c44791210775579633c8a14abc7072420d86612bc3218c46d55df8ce62e72aeec4790e6d576e50d9578abb3) (ReplayFast.packedGroup 6 0x44e4b624df18d76235a18dc7c710e60c6c4e98a29285e28044f5881b061e590a4d8c39d29ae224c0f989b11be244c42069657037e236435d96352e1e31fc53d8d252b125cbc6f9431b863628044eb89ed279a0c54b214df38ee2349a6f8c39d18bb535cb7249b1873a535c6f99731112621cc3158c531c1e2a846fb866b136232fc1fc828922621034b2b81bf11b21a5435d87e12e5e3844af78a13142a4cfc9d189d912a21324265855d102e4dac6dc832500f3112434880790a5126c6a6b8df70cd6383cb988893071221fc898840d2cae06c446c93110d2a1f8489482e30b1e590ca168646873b26c4b118d2d2c4626c489881c718ba37c4b0d8ded10e618242c895d31a92309469c87b90de20fe433690bd073a5752ae9d62313625cd464254b98eea42d26f8c62b1a9931764d896231a3d26c6b119131037e071c20689b10ce637c4b7194b918ba34cc4398c212bde1d9c3b895d19a62459469a4c5d8c2619cc89881c70362103497895d10f8e1ee462e55d19a7e22c461183f92ba25b62a5cd6232262071c0d88c810c2619cc20692f1190537c64d896232262071c0d8862b03e65cd46478df11a6e19cc5964df18f6a374c3e387b90d22574a596d66b10e62cb41fc8c2e965b28bc4df91cf1a8526c6b119131038e06c420688732e625cd4b8989b11be65cc44398d1b1be2313ca5c83f9165937c643988850c1a307c14483f9165a42d433587670ee237c48b28df4965b28bc1e489bf274e2cb24d8ccb319625c2c2ca8697110a18344d88143078631fab9ad131037e071cb71c40d2dc55c4e89881c71be618ac6f58c532e260fe465f8389264e59c469455af90e622c4ad757338b1220dab98c7c70f72313ab89c1b1038e5c4c6fb50b5914642d49e64b3f8c2e182459f571b93ae268c9e6971b0b655cbe3fe912b2e5b54d406049b19362191ab3acce126d547ce8f989d4abfb0094b3a5547abfa551ab95d5512e0a1afab94c08b29455c9e4ec936cad67181cb5957258f12436ab91c1b103f95c8646082830ee64f34a00831aae3f27644e6571d920e1092b79c6912de54e3e335860f271e4262b8dc107226b09fc1d4488d911a189c89a5719911e4fcab8bc56126a55c562b0859509961a5c307886eaac309fc1d2431b8de2206c188831b2ac2590a635cc6b0f6e1ef43dc8c6cae2719ac85f91ceae230e9c08393c2ae1f19ccafb56f38faa4c02b21c6f10f294e469c89114abcf22c4878941ca1f3254c4ef462babce5bcc89881c7038606fcb21862b02be43e2b86c6730cd637ba9d1c9d30d9e280411893a2ae1719cc3358cb2ae130f7c22e9662a1f31034b829141037e071c444965710f243043ea8691114e189c3c1880d2dc20d7c1f4842910d607c487c849f093244242945707916622c471c53a9942a1bc49d45705a282156caa8570388c65912b80c6b709b2198a4d8c9b10bb95bfe35d848b0bf55bf62a986bea3ff1554a1f84f28adb15b48ff56fb94e25be6a168792adef122c40656f58b6a3384a0e53bb8d1e071c9dd55afab5e284ab79c88910f207cc898840d2cae071c0e191412c86156c31588a70f061e2440687df01620d7c46693cf0851569e43995ee9ba7569c6e956f19072443c26056efa536124ab76c873285d1c56227949d19c21c52b75c44f27bd5ba61b4944683e720fc0f955658fb255920f9d6e514d607cab73c5a121915b96898840d037e5b8e98896e1060a09b487d56e1817e0d9495c56df837e156c35f56c794121b2ab5fc89111b15a7e4488756ad1f168497f56818b42121c223565d87124c9a437c66b10de1912aebc55309dd56d61b7881aab3f1524277550fa17e5b129ead1390c8d44ee097829707512cbe12781a8941327445044a6b8f0e522a4e4c46d0e45264633c8dce83e707cc41fc1c722611e5e33a86731949141e2a984ec83e720fc0f98319ac46320a0f9d65d107e1e5c65f859319e2590465784cb1832337cada96972ada36c4206968103e626f44df8cf3132227c451785612816141c676831911224f5485b4797ac8220fcada965d1b621e5cb1189c914d6164c3098c7d09965a044dd89bd137228744d28991139616cca4e81070892575c64685610a0e1b4403c82310406232cb6388611102567a535c40d194a29ac89884cb036244ec65e8561165e18649d38aec965f2cbcb679692939332ec5398cab0b26184c89881b1227633bc2b0969f198e224cb2b86950d9627244ff53c78dee5b4a7b2c7e111ad29be3e98f648f2f56d4b2e8db110f632a45378cb519b6132c2c9840d2c4644c4b4081bf137a27c489d8cdd2816336437b877f1122595c46c87e10ab6202c3cb86bf05c6123c1f4875d10d6511a89dc40d2a1d2e2608793c683e71034b20965d0fa64f6c3c295d72dba1124236845b17125a3c0f983e92a3206c40df805f00c62a64550886b10ca1afc2ff84cb0c0a44eaaebc40d0fa64f6c3c296bf2bad543e3e993db0f0a5b740f95131aa1e44c2b6ec7fb0aea20c241fd641078e20fcb6dd6231a8554aea95969b86d20ac241fc83f07f2588c61751cd891e131241fd66b2c9221dcb2e8db1145e26fc41f85932db64734b6e86152d355b76b2e8db12cd620fcb6d91cd0b2621dcb2496dca39b395c30a91ccadb720fc2c9965d1b6221dcb359649145e26a42d9810f2db621dcb359649145e))) (q (ReplayFast.packedGroup 6 0x4c43158c6f2e6a339c1fc88770f7a01e4347887d156a22c489888cd0362071c71e961f145244e48e78e250b2e224c88a883f2c4a1f7cb8485ca82630bec1c78131062a352241fc40d226223640df8c4c862b294441f831500f204c417d838f10ca52dc8a3963894a30bec1c48131182220fc18a80790d1e22c41c7839510ca21ac20691312cae52dc95b81bf0d7629d4b128ccb0b960f7c22e96a0862b18ac09882fb10d60e0c45887b90de201e4347838919be31a4a90862b02620bec55880790d1e0e5c1ca886510d620fcb1583df005611742e2861f296d04c617d8397072a21ac315831500f21a3c8e186050b8e17140938131157e186422c8a512cc52afe55f9324a3870bec18a807923864f64a40838f10ca52dc8a39650a9031a3c1c7886b038e264c3328553073a049cb2853d9a3860c543158c7707f22afc17d886510e620fcb358e450cd610348989657296e23640df86950d765cbc2138e69046223f29e6c12727b1470e18a82fb071229cc03c868f10ca217c0f9883f081a44c4b2b94b7119a543c46c4a5f8462470a18ad3cd078e551c03c868f29ae0bec1c78389072e0e54432885f10d607cc20691312cae233495b81bf0d2a1aeca4095af062a297ca5c55af8cd6320a18ac7e1084e1a3c37887b9116221cc11881ef0d9a4fb42e589cb0892275c4f6936b062a1e5271dd5d71c75535ea6b9546a9031a3c30294810b8e17140989324aa8f0beca98c865107e52daa90c8732a41543e0df86bb29735cbc93287dea79b0bec1c7862b185e18ac43982fb07060e241c788b10de201e4435883f191e1a3c3dc828907f2583c9e68a12a96f103489896572dbe23629e6c66b1a850e7634785cb0402145ca9842fb85f65b449e6963500f24f348a394b705f658e41ce53cda96e0bec03c939110fa1a3c9e6839d2c463094439828907f234b469c859529721dc46a592711a1e58f4b2a84cb2a8d52e6b0d868f216a58e430281272d5152de17d862b2c4635329e2c8b10cde594a978c89710da332638094b6965b071c1f543c387962c121cec2fb00f25a44b118c84863311742e542fb85f62cb466486190c1a01e4978914707862c2a17dcb2d19921864306839d05f619ac03c887d0632543c3478ae12c8a049cb81967c863321cc18c4cc999920bec03c887d2a1e2084978d6231a65332603c887d2a1e0e7417d8b2d1992588c4108c20999319ac43995ef0ece1dc42069623104257421cecb2d073a0bec32094db0c5601e443e950f0c0a5a2c66481272e065992410c66b10410e76b6495fd073a01e443e950f05f619aca6d8c811043444c20681b125e11e6e3dc828329710c6645095ee85f72cb4a6d8319078e0becb1a8c82863301e49c88b2d0632181459e81272e065994b224319a9b62cb403c939110fa1a3c9e68319081a588c8e48d3f18460a2485a87670ee234f48b28d4087874f14a108597228e1a3c43e889b26660f0c410879b04f6179c09885c5087259daac4c60d0c2631229ffd3ff14312cb603c8b2d10fa543e2cb91149ecb1a547b24b2dac46543c31594db2226323c0d88d370cd619045c48b2ca22b10344499129256d0bee0e39117222a0fbc89082faaa1f18ac03c96db2723071c1f5887d0b3254444699390a9b75a4403c53cd8f6a23329d1c7b9216947264428d2a967b183430c8b3c955f187c55748218d1e0f0cb388597155e179c3cd46b1a22e07bc1d342fb838e0fbc13d802907d6102c34288210b3e1ac433282fb224e13b28acc7d52b8537b644d915899db1f542984cd5889e558ca6d4b898f8e1ee463b439da666101c890963711365a8a03cc1f300f20e74536d6231a890e761ce807903e644c40d881c714da588c5c44c4d8ff65cba5c4c613189a224cb2b86950c265c342068b891a753136b86840d1a764bc46974a6d83e601e489881c72e1a5c1c0d8839d10e2380c6268def0f7a5cd465b83f9145e26fc8e78de52c6a34824d8d6cb0c890e7603c862b03e639346378e071cc221d433988b10f7a5cd467383f9226206c40e38e3d217e473cb6296cf1c4901e61ce889329ae01e44d88a6d22621034b2b92b7037e1aecb1a8c251bda352453a8c5d8cda34e253ac7e114ea352c540972e94db0e7403c96351a3d26c61ce80790c5658d46a64079873a535c44989b10ce601e43098a6d081a44c4b2b963503621a545c48c2294db10343e389b100f20e7462e867329ae224c43991312cae58d495b81b1037e1a5435d8a6d07f259a4a8788731a7e29fcaf7972f0ee23502536d131037e06c4309867314da2e268e496c494db5a5c3f08a6d19a25cbc6698a758ee20c6a03cc39d13623174315840d00f23064a6b8c61112644c4b2b92b703621a5435d96c5137626945c48a7486231a544ff407993620e7420680790b2618aca6b966b18ba19cc44991312cae4adc0d881bf0d2a1aec4ff89bb137a26fc4ec89f111d60c4253ac425084e4e9c1af8a5526ed0c463f087c710e628bc1fc8cf114ea1bc4b7d96432e5e13242658315062233cc65793cd0e2620743b2869108921574676852910165a9a03cc62b29ae317466a83f90512535c72286f1155a1f1cb358673112621cc8989657256e06fc34a86bb0fc25cbc72393a30636284c50a95af267e157440b89d912a2371c264832500f21c4aa17c7f7284e20cc93588309be7) (q (ReplayFast.packedGroup 6 0x97c4488d571102216443288630dae08c454488dd11da35743b595a514364de43da892d29ca0d9432f8d3f2cd219c48e2952307fa0fec6818c2b191659cc19781cf01ea0ea29bcca8f237924b64448d5f10e2216443288630dae1ed41f48d03116a0fdc4e986710cf619f469f8d251a2a197c33093792556172a476c7fb12591b5e33486870d161b5c6928ba304ba5dc4585810d2c66474446d88dd2aa234cc44088910ff6357c30493c31aae35743b588ec83e31dac0f857718d162e8c3438d250cfe34fc36b82311512097c125825d2ed2030458591d111ba0d9469995190c1624ac681563384ae2e8c12e8b0b0496097c1188a89081a104cbb48d030d5a58cc4318859112622246998d5f2a4619a4338867d1a7e3454ae7c4d90cbd548e30883f72a463494086892b278634fc4d5867f0cc224c4ae7552395121a1c46690a52a4558ce12b8ba3081a340c1fb88b51512097cbb486ad04ba2c2c1258231252a235c6ae88090aaa153cb1992a50dc6198c3028d3f125618b4692492b8ce2164c08685b312564552b19cd570cd21a1c34486e11a4a345445587c11abe185cb19876b23895dbebb488d911b6109cbb6c4252ed70d7c9bb5769882a104c0605767882623641af91beaecb097c21455bb8c5e56eabb1c6a70dcd5d8669286091a655d7ebaf8e690f82377abafc7b70f763782baec341067e0dcc185575b8f5a42e43b0570fae1e0e02bacc86310ca0412babc0d501295cd637d84610e3d0936057824d2e6957ee33695faaeab226c2ff575390d221841de57518ea221b2ba7c257258d5d362c985b4ae97094c21557498dfa0a3439057478436075209ec04f02795d1637e9594ae8700ac0e19682ae8316842235665852e5992b9fc26b1bd9552e173954aae7b1fd4b878834863f0b9c18f564b8cd6592ab9dc4610b36172ab9cc7ef0f59562e44b958aae6f5cdc70086751b715cde33986791ba156563e995949937326c181573583aa07fab98c22d07d5507eb1a941ea4df0714937571386b20c1aa0fc59f283d5c3e1ac835f0f595c2e1ac8302ae13088c0b0570784da0c227bfc3c5191d06167bf818502de3b32b7dc22301f6057ab73c22503a94b6e01292daa2fb38648be8e2aadcb10dc015496f92e225bab71c0ed02955b7e1bd8340a4b30fcc92c56db86c60c2ab6cc79105d95b4622184eaad9f21ac1d356cb877e0eec1148160ad4321ecb50887b2cbe5b9aab6c8772ad95b262d480f9074d5aa60ac8ded1cda5a9e1b382b29cff176473f56a38df21f4c53187b104da5952b50c387283d5a46173832297bf1a142d381c517be141c3324bdf8d0a551c33084ed038a43da20cc41917be37dab45c1c10cc1599686496452cc959f644c963510d959de3e48324aceb27ac3ca56718fa60c24b2a8a62acd758d41dd5665823a0e9ab2fc89b2b1559563d887f50605594e39088690df61bf41d49651823a00aab22c38b071a00aab1ac3912c691476025851cac7308ac0d656378b3e551ab1ac39300553c3678685d91d85589676885d91e41588e1b482b2ac3f41b483e83d320255866a0683a9071600aa0dec1bd03f5583e44d85a3072621b2afec159077157be09283aaa81f503c44d886b0775575643b954aaba7184c67b406980b601a26bfc5911afd4dbe9b782e105ba0b2c77c55d18d164c02ae2c0f701f221b2ae1c393077509061268240ab5f1a4495d55478d0a197aa98ca850ede2a32a90c0fd0bfd25161348944aa2302140ff4245848a03040429434a4df169c33041f18f8247120dfc7d110f651ac0df887b0fa243020dfc2f90df21f443d887ad0aaa536c275802308120fb40df80c106e60cf40f8842288131024937550f837e0fb2a86c68b1199536e042837906791ac635883a4a9af005c011805d00c611dc25f4b43802e008c02e806308ee130a59bcb370c12185c5a154b98c222ce26f3ce1116ce182c7164c499892182430b8ae0989331243088ade966f379c3088b36a96f164c3368c4ca9034ce40d3542d890e13129f1cc5318b6182c57253d9933e159a945c5ff251617e29ead33903f94e460e38664a64b218c8b0524190ca22aa912c6e30dd61ab412251c38de21e4a8bec4cb1b7d452e1e38c04a22b19b433c8d0c9c7337d43378db69c4718e490e4e1b8c464f8a701c40d23a13796b3a949c99971e244574c4da7aa28a25abd0f9064918ee31d88aa96832d04336866f1b712d066fb86791b8d2afe8be936c8837106c0df83ea94db01e4528c2572cdd208635688dc8c5715e491244198b2616546f5439d8eca1f8c18d438f8832597c1f442fb8b0215bc06041f3969a184470d4131a85a42a203cc13103e629b4098862b03e60bec73080790c26183430c8e031c46451c5ab407983e604c417d8079071e354203cc1f302620becb9a8ce300f218ac730839d1c46451c920439d83e604c417d8079073a208471c439d8d1e07cc315813105f639842cc81c72a2219942a9839d0266338ca40939085f72d0403c914703e62afc1c7838905f604c45284b41aa622afe55f84072b8a2afc999912100f257f4a8688630d1e4f34b514abfa9b607cc03c82fb02622afc8a38a50957f07cc03c939105f604c455f860d1a5d2afe69d88211a5d20fe306883e956b09b48a54a75878e321a528d619190d20fe30c8b40862b18346f242fb83e6) (ReplayFast.packedGroup 6 0x5f86104920f02915f7e021829f05321f6c38f525581a24952beec27306c20ac2bedd79b008602c48c5570981f65c22882c04122095f662a8843d09255f5e14d9229070e01341d357d58a8e14ec36557938f9a5e4abe9c5470fd95f463eb833aaf9f138496b57cd8cfe1a9c33057cb81e6058abe4c369056d5f1e1148164ae3b1024b8e9310af8b225c2478760ac0b097435596050dd14b9634b92e4af871fdc3ab5647ac8e3022be0c5350acd5efe02882a0af7b59140158119074d5cfe343858513295aa61c3973f2d515eee3b887bf273721cc9cd884510864dfabdcc12d0c661722bdbd6fb0c055ed62a984eaaf6304cc9704adfaf622b8c3098adeaf67314c634861515c95ec630c861718954f8e62493e2af5f1f3c98057ad90ca0e92bd5c4f710315ea61719258aa9b55343f987aaa373160c8dc57a78b4617fabd2c24f08455e8e1fb89d2aec31bc44ed89f12ec21c42ac6d58d0f255e8602896e4ac6f1accb1b53a990e64ea29a9c8b5046e0fdc9a956cd8cf2181c28296cd2909485e73089718f8a377a4a5c2ff05e201e23f4c21b03990bb60699216800f2054069879106a214d4039800712e21fa2003c94b121a001c176579fa2be0ad2bcec2991ea2448abcdc26b056100f627b803caf33150c93057978a6e175493051a781c2017411691a6af2b0d8406052518a7a10cc23e427b860e0c0c13d87aaa01b03eca4c500b842e49427ded00b1f7a176480657938df21eb2bc8c7f110655e3e2b086ceaf1b1fc43d654bd8d0252f2534d78b14d20f1ca2b8a8caf173d64a3146358c6a4362534d45714d15e2623487db27f15e1e47a91e2a5e71bfc327499390ca218c0e392f313254c1e3479306af0b1e9c276578380c2017c1dc551d8cea54728e7c1b5239d5e06a2f8078a79b1a3c9e6577f870a0fcc1ec577d9516158453c45db8b22176a93cc0c924f15a1e2ae84be95072a0c031805d0982143cb43577b88d229babbcd0f115395dde09f81aaaeeb224c031805f0b3e1acc30156698c6659a2bb9c16d02d63b8abb1c38311cd4d76313935ca74b4e944515761a83a09fc171833aae931a1404957398fae0dec419545d91325172540d45715015c0632887aa8c9f1f44327566988d2495ab21c46927f12ac62e78a9b1542181c55855af86ca09e4a2755858ea6588aab9d149053d0f0646383c0a3eb05ac8fa55398f965ce2a8ac08f2b5d470e3dc91c2a7231a149c8550b8d065c02a0ec7b92c8522ee45d9584a8231f74ab953458f72507254fc7d9153d4c4e3e7941080fb031403e52f78cea4bda937c68524dd4b263ed9748a4af1a049894e9190ee3a42329c6870ca504560149344806300c408a48fd90e623f28c9c0572325484e10592c88a57015c92b45298a56232c29451f584125b8a507c17323ea43f450780110006484aa39c043229d506ea8680788ed721cca9c44ff86f20dcc060432f865e1dac2ee84ff28e6340c1fb83f307ea2e8c6458c2b0d16506c54786af0d5a50d4bb08335082610a2a39c32f2cdd13fe197966f09fd2a263378a1289ff0cbc3b584ff1a4a1a1ca8a44ff865e1dac2ee8d3f09fe34cc35586230dd1177633f976289ff340c27f86950cda16442ee94731abe185c45a8871065e2a242d9950b020e04346458ba310fe1a2c0fe88cd03621ed4a5b4a898d2a1904681832f134226a489c8647036206d45d184270d5a1abc68188b528e6357c4388a890826091496c9685145d13fe336859128e6357c2ee8617116a21c43b5832f0dce506c3448ba31a2a04340da85b3134226ac4d49139126229c40f584ff145d51cea3986372cd15d865448d0307ee0fd45d18245185559a63b585dd065e2a2437586e90cd219fc343868b0d2a1aac35786ad1a7e34945d18d3301821654305810d0b66268489c8647036206d4681840d08520de48985473865e51ccb3488d506be10a2b34c0bf01622a24bb49140a8e7222446b836b2aa11dae3b585791a291dae2b9876b2ec247c23b5c5851aba1dacb3493eb0eee357a3b5cd5d0f8234cc2ae85dd0fc24fac6af86112ee6355c3b594732b495dce448880b0ae62a242c390a50d5e5dc6bb488daaec3161c2c291d10c461aac91f836b0bf6123c4065669acd2570436c90d8acd335743e0855d1abe47c469988850bba18444518a2111d6207c1b6832f085558ce448880b11b1454e13f82e3067117762ee8b0b065e2a24b0286390ae6454c2135605a3a247c420a84130a9e0304073842aa6f34b0446e5153882a5da407094e8a03b509c3fb91650ef649ac41945dd961617748f8832f151218e4213841508561ba4a7486ad11a6037cbb749af82ce18ee1c683a68bbb17746af88890c7517769bc91d11a660cbc31c86eb0dd219a433f86870d161a2434a86af1a7e3494bb08ba31a2a16542ee89a3137252742d986470c8a076427b901c8bbb22144d78a1b0bba050c8a98d5d0eee228a8a9ca8922a623b2a91c6af0dcd4de619788d525690cbe19793792c66236a9bcc32f15121ab412f976e925b0fb408081ce8daf097cbb4432fac66224c69988891abe0974585861104ae2e8c125825f1122355c43286d715120cbc34a86a70d5a34fcb3480c10b2a24b4b028d5c925b19c443895a526f2286c3da89b913a6191c1fb81b107d6340a197c8931a6622246af825d1616184412b8ba30496))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c3a08f3931770b1c7a658b981fe59f2c5bce77119962d616d8e98b16745fc79d57b385a23cda9dbc93301a2443c0b4819d1e921b2411f494392863dce1658f4c928712cc7a084a709723d0c7b98733085e250c518473f8e7e4edaa0ac7d5282936364588d8c959b2b34568861315ad51fe02681389f8f185c30c8df89ef735f430a8d988bd30b7c16890388bc317a42f0886c9dc317b42f8915e830f061c77081791f8d061e0c8947e82f705ec0c3818d1ef546ce06491b295bf2b7cbd9568b8bee21b27e1c6852d15363645988b51b193ec60c581791f853eb69b48fac89fb62c47d884fd1e8d62c628184f71e8962be5b298ad9cae185470758ab82e6053ac54c5530a4d62962ac98a4b14f21ec43f826b053d6296ac287530052124aa64d4c91cb9628e10485d5029d531629b94c4ab6701d4ad958a18d5a4a528f6c53b23d9627e0288476b13b13dcbe08791313726644be84d0b133013c09f57c189ee5f028f6c0cd0ad247b48f15897a2fe4e6419f5479920614aca3bc01108f940bea3b902f05c23b92a3bc2d505ae3c12124c2490dc92f3e5698bcf021e2e2a7b3cc85184a0a246a246d58b261b543224f1582020732160cf1505823d9ca3b8f1505823d9c77442c19e2a0b4c16c82c11df151de1638ee4830351dc0c0947891e340447f9901f11e23dda9e2c7bb278953c63e994f0892b1bdc3fb8891092a1d5ac03c465300d5c5e33a9716b12b15eca4757c390ce218cbe158938ac21b42c48c5910c1216cac47c593021a16cac46c62d2439622e234964cb1131a1c3168ab6adf310441de567589961eecb7c8644892b584c3e98495106156ce1a79192a9e31fdcad9533f90e64cfa908c7dd21813e2643288690ead253618f82e72cea2532456c63d111e22b27b3c2cd05be0b648134eb183be3d9a752c2cb20490c767588f88861f0c749088e9f061e3a92908c313062e3ba2783c86529e13b9e77b87911e0d08f60ed823c9d47467c23f4a2d945a4844a22431d9d463b9c18e8f08b04b224437f9824b10f167c33344738fb211caa3dc7d90e3d2a7e346846f28f62a7ac42c8b10f7619f44e9562191225882bf2c0270b4a4b5cbf2865eb1072f543398bf2975b19dc3398bcc97572eb46c4867717552eb6338866b17596206c3f82f52d5961fe01581cb2d0561f626c86a50cbd55c63ed84752ae152ae17c94ab30f70cfcc3cc0d9012538ce37e828d153d2f965f28bef0ce238cac3bc6b324895eae87d8f51009a5eaac3ac3fd0cee274ac39c8cb106161c6363820d047d43e63e3832521f21c4ac37d10f085561b65738aff02222b1ac35c4db0f5561a6bb588dab0cf216446c586590f221f469483c710fa21fc63f5863878e3212c30c48b0bfd438e32d90e2b0bf03b40a6585d99ae0a0c6084c63850a0a04631585ba61e01e2b96c4ff2e59616612b86e492eb25e44ba5857842a5b8a9d7c6ef275d615606691e0abcf1ee4af358538d764a52c28ca9b1551613e2ad8756b09b37ec30c8b34969f184c30b8b4eb0972f540878b90b093093c0d748c98b1220e2120c8c90482030406c8202b08f096c3755845870a0b9c1ee58438fa21bfc3d657ab85f20c0414e576d8442086cb395129881a5c14aa8976d22810f9e1f390a322515db6bb6966ea8171f8cbd5940ab0831bfc3ff87acb07f08b435f583d86da5d8294fc87d253d60ee3b085df30660eb443658398cce4af4301583786ce45c41588275074960d61418ffcb0670d9ca2358318886195c279582f88220eeac16c40d084960ae96b94bb0cbd60a61ff83d6863f0fd418f5827a21a5572c11c86d0ec2457cc1158258ffe1d5ac11c367075a0ac2c10c0470131607e1c583a49efb1f6c1498f7ca03b1fdc3bd87d3203a20c2c0eca81160a606e20894192a02109c212976b8ab65daaa94c4e12a515cc644986bd11b541361139730a06b22443ff87589e2b40d478a8ef2a06b413416282bf2069413681782d120993fde10782131fed605e02a9816b033304c64e82e719d1605e02b805b1d8d605610782071d75604e46581feb023165c44d81590bfd603e43e86811199446e44286972235603633f868b039d5d5e465833c931310c4268898908a900fe01f9756a5db012497651f38cda164c378844f153a132c8f9580b809e17129e4c595279152663e882f907da0fa4434810129321ec2a9cc6ff2a71602641294e4b00f1f6439345118a22011c97658058d1e172ac01c7ef2595600646481fc9ebb078c0ec8f5cafff1374223500980ea01cc80457fd84d60eccbfdc367056147d62ea91f4a11f082c068890ca10320342ad88daa0b30d941855057a0ae0b7416b82cb204d415e82b82bd059e413282bd035058640ba829c68d0b993e4643a867b13a53e3e7c7905720fe1ccc8474f8f9f1e414c39590589f1f1cbc39690809f133e247a14f859f0a3ce27c4cf9103b63e227c2cf8503b63e3abfcce5b2ff1339e140828319cd396e3b787750eee396ab1dc0432c755fe6bfc8e630eda3972bfcc7690ee6399abfbc03323c55fd60ba818b031e3b32bf9c27906055fc611283e525495fbe3a182b2afdb3edc2ec8faeafd709e489151e787fe479abf4c62d29a95f9e07f8166ac9f1524b2757e5844e0732a3ec22b02c906060c0823128ee51f2bf1c3b308453d7e03a80731ebd3dce29d85451ee5) (q (ReplayFast.packedGroup 6 0x1d0c16c8f4cb1ef1764c7ac8d51e95630606f82d51d31178606f8e9901ce3d1c05882c91e721784c7982b28bc3037c74c82c91e7202c4c608f430bc20acac60c0e31e6a037c74c8173041201d402a80e71e8e030c50785d92fee3d2c47788f3130a638c1a898c11e7d178606180df1d32039c7a380e31e6a0b2479c827504ee00a40b980b31cee124c2f08f492fee1b2447a89391e4563ce73b85350a6e14e47a28f431e963b84bec58f186ce39dc012810131e221b4b2f8897057163c601283670e960aca8f7c53923dd63be7a380e1093e3a64c76c2df1e9963ae06f8f3d094e63a616e8f4cb1cf1e3418558e5894e22847a158dd80ba037c06058c38766630c798500da58e403293cc07301420004799840124f263361e681d7039947fe06180ad2fee478c1648f37005a3ce413596e480cb019407181a531b205640d7816901ce3d1c061865d092e3d0c8ce82e113063d3447b97f723c60b2479b802d1e721c6cc66465d81ce3d1c0718f35018602cc0578f4126d2478447788f712e6267ca5a85650c821b0436386bf1e95195610583491309066e1d98f3f06d20ec41db98d902a6055c02f81691cee155406080c331ba3d240cd8f35230a3cec13987a70caa47fca27874b0cb946161058075069e02ac8c2896b03ae490c2008f33079a073232ac36904e61e9ca7291ff0caa513ac71c075069e468ac6ec0650c0a06bc07198db85b63cf2c6cc15700be14ccb358e9931b26374c718f430a8a636c7a78f3906d20302c71c05f02b259acc6c81af317a3d1c74c849f31c30b847a658bd8a6e14d429c853b1e863d147a58f4f2fb25dacc5e8f3cb1b359ac74c815931b23d1c29b85350a763d0c7a28f4f2fb21d4cc6fc2c91e716366b358e990a6605640ab805f1cee12747a198d30a8614f42a28f4b1e8a3d3c36c82c90d7e3ce444a865707620da443680c128661e8c3a58583210159ae0ce966aa3230d1c1a68f3d23223ceac69c5430a8a63047a5566b833259acc6c8f46acd7056402f85370a6a14ec7a18f451e9e10f4bec98d311321d4c035966ab1bb0564c6e806d035d63769ac80e30a6e14d429d8f3d1e863d147a798bd2fb16366c6c80e1035d6366c6c81aeb1b714cc2a28f4f01820d7c1628f3cb1b3055c02f853309423d0c2a28f4f0182635e1b4835f1e7263561618f3cb1a714e429d8f4b1e9e01b4874579585923a629a3c2db05c23cf4a548f4ca4c710e49a348a181a2016c29a807711423cf4bf797951336468c105820d0412081c79f8f4b1e623ccc07d9263298a3d240ce91daa4c72054c6048a181a210cc29a805d01be12cc9b488a11e96634cc6a820b0412081c79f8f311e6606747a490e924c63d3c4cd919f24a211fc2e7873326720ecc79c58d5b1a605a425993690ef2034429a86c924c626764ce8939047d634e4508f4b09664da47a080df01a214d425d918b1e920064931899b233e4944bcb85cf1e6262c61158160914312cc9b480d10a6a1b1c2b2899b233e228492857958a6a034402d80772fde5e547a5820d0d8e26144cb98b0af2b14d4219919f08fe49442e79795041608241038f3f1e623ccc99c83b31e721cccc60c8d51e9d5e56bf7805b00ee14d40688985132e12ec06885351e925e5493157ef86860d141a3834b1e763ce47a782732fdd62c629b85652f2b12cc9b450db84e609ac19c80df240a11e400d918b04ee3d3496490db06f65fe4404969eabdb14ec7a7542b9e6e4cf61698f3ca677037c79e84a7250b0b4c7a6522ba1d257b286ac54331823d2a4dac56713670b0c79c456785da3d3c1b48743271a469a176c9b30fc226d479890d51e7a159c0b482c31e72151406e84b31e8249844bf919f21fa266c17651a7859e3cda176c05d029e081410a82171e7e3d2c1b391a701823d1c2a998b105d943562598f410a8a26cc25d8f4924c225fc87e84211e7e05f410a814e8acf03748c580dd09663d044d9854500ba00740218f3705763ce425d8f49097249847a3897b233e205406991ab1336159c2b484f509fa1b0c7a582210aa6141cbca878d267a3cea4dad501239526ce2e789b51e6208744d949b58baa1de24d9c0dd03324a140b048a18ba21de625d8f4880df01bc7a481a305ba3cf4887861b85ae3cda037c06f08f218143b1855d097901be06e805d0a6e016c0228779001a10cc7a2933b00de1554a15872f08f63ce41b4922b01823cc41028221043e3d2c79f86c321aa3cf44d9891b114205f44da861aa85714dca15533b808a14dc7a7872b267650ae24085d5231a3cc299dc779002203744bf90fd231646340b48f3113d317540a64779a8563d3c16e872b2676204479e898113d2228416582d70ef23ce479b870b22de63361359572a857037429b806f08fe11f439785d50ba23ce47988f4b06d208742ad942a80df037402e853712fe467c87e899b00de26cc79e98cd319d26ce06e805d06be5dac060922b1e96086c798934b201501be4bf89b301ba156c7a585d10d862284037861ab1a3108479f58cf81a6205c2b458cd8d863d2c11098cb81820da4c64c2c71e71631e25d8f4ca8bf0d942aa87a729ca13b427780290cab1954a2f8304b18b154cc1858c382ea463a207c40f0842101c79a90e5041205d49a58148ac9f12e47a3450b8a16593ac60c537234e3d1ac5fcf3501d2082c8748f3eb17b) (ReplayFast.packedGroup 6 0x17549078f350e1a086c10f8e991e663cfc0668a32a41f3dcc7a3820501a21b240bb920f31453dce0ab8f3932263dcac51c1773145644ebcb84b91d315e5e0ab98dea52f09e4185528d8dfe1e9c3ac508f819e032c3f5cf3500de3a62139c7470565098e0bc8e9882b700cc79b4157840a02bc05d82631e6208ac10e8f4b1e6a09cc0ad8157056e0ac4bcd801b1e6e462c0ce8f49324a0b5c3628f4f1e9a151c25987471e825e647a1415784e6056c1318f31015e055c8c580431e6e0b5c1678f4d31e63cf2139c2631e62087479a80af02d209cc74c918b00863cdc0c782d7318e3d22139d91304c709cc1318e9902f2056a3a2c91b13061202139c0af01760ac400d827302d2462cc8b8e9884e75f7479d807501760ac415b8057015e056c0378f350e8a129c3a984a5094209cc7a68f4f1e923d1c79f83510a76204406886c9251a423a3a2c0bb056209ac79b82b732463d0c05d82b102b65f7479d807504d63cdc1028f4f0a8a0d44c90806f1e6a12ec25c8f491e8e1754068947884c7098c394806f1e6a1d143a187471e9e3d0c3f581770ef11fae2598f4100de3cd4b278545085e034494b847f1e7e25fc112822d21fa4d2c8058f4a8e8b0ab40a185679e9a12dcc854263815e02ec9c682b31e6e006c8c5816904c66482175c5451e9d098e0378f35097612cc25384b91e923d047a18f47314643fcbcb415b81763a640ad938d320d056e9158f4d1d32015410280af01761ca43a187470e8a3d3c7a185450ace3cc41148223043a3cfc7998f3506ae01cc06492c5120a242c7a091ab138a1fac407815b05625f741318f3b05d60c341b7992787023cf20adc0b51cee0ab416a83b102b6498c79b4567a4563d343a18f4f0e8e3d0c2a299271e9608b411085671e69649e7a185d90e520814c935929a1fe053ac93c14f1236260cc7c59258176649c0ab979b324a0adac93c0af0176462c00d80430566649679b99238e86648616b8f4cb23f08740c78f34af331744bcc991d8d3e646e4e1897eb2333d249b0818d043a3cd2c8bc18b1e6a08740bc8f30b2273cc410e818b1e6963e62ec8480a727490c79d45679d32159cc835297840a0d5c2a292970bb23d2c1138f33269601cc8c952978a56465403a800d1e76120c394917e8acf48ac7a68e99019202ec135856728a64e347a187290e863d3c2a292c51e82014438d9572a4570b8474c51eb85be3a62862c3270701159e1188275a2de108a139c7530e8e09cc7a68e9904d60b6479b427386ce006c037918b04e63d0c252848d272509ce00d806f1e6a462c1398f3b1e9e0d4403a82ad04d60d9c38180250e5239dc23c854504ea12042b38f31045252b4c8787450972457c7a390c501a23d2c10691ea8acf05a40378f350286082429580d1252e3d1a13ac0250b9e643c79885670bb208b47a5414784e63cec03a826b1e6e3cc4c8983670bb23d2c11682630e5239dc915856704ea3d140a38f4701ce0b4479e4275816609cc13a870300525884c18c65726be60c22b3cf371e6217547a485d91e96098c01080c10a9a154c7a38f45028e159c74c41478866016c019919d11d225ec0a388e0a45709ac79b8021322e1d4cc7c922b1e85645e2e78029322a63dc7a1591384e63cec1358f370b9e00a401083511e9e644c8748f4b0bb23d0c3a999158ab2124ac89c3511e9e0d1479e98f90bc1643e11481668c3709ccbee861b096d64362a98f4ab09f0854c7144b79e6201bc79a98fd01be0d6c03082b30e522264c86918b02d206a4aa184b7094a3d047a38f43085e14dc23f897f21fa463c0a781491e6617640758f4b0056089c380984f31b96436c878f4c8c373d3430d990f06b60acc1db80e700c212848c5815702a66374015854f0e021d5a30dcf4d04d6186ac79d64f09663d040378f3507663cfcc7e990d00de3cd406883b7076239dca54886d01fe0ecc79f80df06b645fc1598f3b0036129cc79918b1e8605a40ab805b2309643639487470e863d0c7a78537085e0d5c23f897f12d6100ac84d399320f0b5479b5871819a062cc38443980c20ec4436843901fe42742d4540f8a6a10c4268534f887a018c73b87e1102220547a68f3d0e8e52a48bf94f92fb2507c9a751cb9e9a1b1cc67440fa9520ed473b83ad10da12cc7a0842f06ce43540378f3511423d1423f897f21fa103a2b3c2d7318d0bb6219847e80df159c7a1870d05da3d3473b82d705ba3cdc79e804304d64e648b785bb00de55cc1998f47095a4fe22b3d1cb0e1a159c1768f4d00ba0b5c16e8f371e7a010c9cc916f0eaa0ef42449634a3970bb47a681992206186a4dac4a51e851c3679c8f7305db03742538f4305da64347a78f3f136a3cf493e84bb1e921c3479c8353281e472c7988215320e6422a07c05d077208740cc918d00325daca0781608e1b20943a1870d312e45443ed878ab22312cc7a0590d884226d479e4567b21a3d342538f430ace108479e590f8086186ac86c42132170b7479e59098baa05f40a75907a4fe2462c82c4a51e9151d610a80570016468c8d891b5001e0aaa005c009001651d2c7fd8ff01a601d41a191eb8b9e1ca42478f4300b647aac81c34306b63ce413499018556245ca2151fb902a47eac7fcf4f0a8a123c7a158fd8412082cc7dcf3107663cfac7cc7431e9a02cc05780b131f23a64c6e933cb1f3))) (q (ReplayFast.packedGroup 6 0x242629d85451e8e285c7a14741869e3cea008c21500ae1a7c0b987410e9e23bc4798979122262ac0a485cf0012004439d8f4f314a3d0c29b8a0731c61ca4c59474f8d3e478a3a0c21500ae1a7c0008005000600cc0a48f37123624549cc89830e52281c7a187531e9e1cee29d835723451a6e2a2873308fd1956071852b07011786363820d1e8614dc32a872b0bc11956363820d1e8610bc29b847f233e266c85388110bc33d3425d97991e91014e7a08f43085e14dc02d869f001e154c32a8f4f0d363cd4029805d01be6374902890706ba3ce479d8f3f0e66082c75198e280a7154c32a8f4f0d363cd47a18f410aba003c73b8e9909821cec39487331e724e641ad920529523cdc029917f29f20acc79d802500521784c1894af1e611cee29b869f03164b1234dc00f00de038c34d8e988cab154c7a18f410aba003c1af98dd1d32130425f86551e6a038c34dd20531bd1956412800f0aa60d7cc6e8e990a6e1a7c73b86550e524b140b481731e62017c2f391db28fa006401380ff0e7659f232ac035085e14dc02d869f29ca235479d8f3f00ea082c1a791a3120a23cc8f0816902e63cc4c8491db1e7203aca46456b938e260c7a086c90d3e15ac7a1805b0a6e53142179261101e205423f85d11e9e1ca47a594e511aa3cec79f80750416195449989088ad71b2434f856b1e9614e410690a7319e159440a8f4d09ea3d3c30087410c825f642e7869a8ad73d04364856b094e483c74c8f4f006a063440a91ec8ad710f403186c90c0a1a7c2ae8e771e9a131c40b98cf0ad614ec27a8f4f286618048d286571e6e010c94299150e9e1d2487796452fbd4a1602180631cee17c4a0f90ef26aa6322907c6c904621a7c2ae806306da129c24c8e991e8206348f088f5127262fc11f51ef8d3e15747a284fd0a6a15928d2d285094e0b4474c519d8ab2003c7b9c35f31b926d61af91a4932f638c79d4981819206348f149778a8a016c1a8807512ee08643868f3e92ef01d41a8854512ee016c34f890b22f664245188f3892ef016c34f890d13062614477800f0e52281cc7c8481000a3cc42e791e302d205840b2839301fe0b549a18f37229253da386c69f08423cd4106918330e1087e1ad83810a6e154c10f8f45233a26044e2852b1e760d443c887ec8a570c9cc83422b86a25b6210fc729043e3a6411599091e7108aebca821f801e01bc79a88a11e8a154c90298dd1e720d7c3998f4e840b14ac23e4157801e0d0c1a598dd1e7900f68bd943a801f3dcc7a3869f043e3d0c0ab8f39001e14e47a5822b044e08847988f331e6a00f474c8173215a0b3487e8f4d11ea25da0a5d1e11e8100f610f8f43320a3dcc7a3800f0a723d2c1158f3104423cd4113934b0d3e1b240bb97e0801f3dcc7a382050e1a3cd40078f3f045208941168f3126963d2c0ba803d1e92174c0a5891b138e4e0201ed7971d32087c4da400f9ee63d1c34f803d2f2e3a644cb870d1e6a087c7a181571e7201641028353015624e40078f3104563d2c363823f094a647c7a4400f82ae3ce402c8f731e8e1a7c4cb820506a6468c8da821f1e860aac00784a5232626660bb8f48932f3dcc7a3869f043e3d0c0ab8f3900e602847998223044a089c7988f3f1e9651d42e9990492ef478424c8f408e1b055c79c870d2f291a7e06680d10fd513460378f34807b1ca410f8f431ee63d1c0ab8f3923de3a640378f35094e126c2528f4d1e823d2439686c91e9e1a7c10f8f431ee63d1c0ab8f3900b2081401e97d90b9e134405589851386265c2b284f50c02190435a869b1e95134610f8f43087a055c79c8353069a3cfc79d8225045a52ca01ecf731e8e055c79c8059040a02ec7a284fd086215944cd8999132e25dc4be8985007a13441a683471e6e1e3479d8f3d04da0c9c18251efa3de055c1548f38a3df087c7a181571e7247bc9078f41093228ca907d91902ae3ce402c820523c223bc488898500e60024799814904463cc28f7c21f1e86055c79c84a314670b347a6469f80ee01cc7a28f332fb20894b98421f9ee63d1c0ab8f3900b2081429b821f1e6208a4111822b043a3cfc7998f4b1e6a0d4c03986c701a2468c0558985233e25ac4cb8a331d3247bc2b2880f0d3e17447a4920f1e9e644c394872f1e9a12bc7a084fd29ca4e4ac89c47f059a10bc7a684af1e81483e7b98f4714663a640ab8f3900b2087c798821d1e6a034429b82231e6601cc10282291e7e0d4c8d188f3233e645c39991e3000a11fa34fc1571e72087c79882291e7e0d4c10282231e6601cc7b98f47043a3cd4068822b1e96016429b80ab13861b1c34f4a339ee63d1c29b821f1e62088c7998073040a055c79c8059043a3cd406882291e7e0d4c05589c32346467c1158f4b24963d242e89380843f3dcc7a3853702ae3ce402c8205241e3d2410f8f3501a228cc2ec8f4b045a089c79f8f3326960d4c03991a32326467c0b998c79d32492e25d84b11e9a492c7a04a33b18e3dcc7a3821f1e6a28cc79f822d1e961b1c29b8205323a1202c63ca331e7e08947998073045a3d2c7b98f47043e3cd429b80d102ae3ce40ba82a91cfd28ce7b98f47043e3cd429b80d1141e3a649078f4902ae3ce41a994750e5e631a10fcf731e8e14dc0ab8f390e1a086c110821f1d323ccc7a58f3f019a1764519520f9ee63d1c29b81571e72) (q (ReplayFast.packedGroup 6 0x9434e834f27251a7602c8e770f1a233c43687a50d3917de009834701f63ccc039800504220a8479c8059004e03f407f801f001e030429f890d131a105c49183ff01d6009473b8f4b0e923d14321944507a63cec1a787a50f1a21b426a84331e8617dcc8a47499e661d2427984ed0d0619823a4c0590f1a1e9c34ec9451e7514fe73b869d1e96150c29f8f431e8a6454907968a8d3b39dc3a48f430a6e3d1c34e853d1e891a7634e85830fe2141a3a4c5f33229105e009834701f63ccc10882a11e72016403980ff01fa001400f800f1cee02ac29980c1082e3d2c3a685370a6a3d0c7a285f30e925f623a6c01301f63ccc1088073000a0a8479c8059068e02ac00f800f0a66030420b8f4b1e8e487c07087419e7a1a861628e988d3b20342a3c7a3119e21b220bc5390a863d1c7a180e731de3cf21a3c01f001e030c34f80c10a9e3d1a009c0fb1e6608441ff82a11e7203f400280eb003e00940078f4f0026030c34f80c11e8e152c2a685491e863d2c7a287330c860d1c2e88f49082e27e44c597d3146a13463c6834f1e75105e34f8f470a9a3d2c2a48f450c86027c49189c303721a740eb86c1047254bc79a4347a712646c35040139e9e03ec799821105423ce402c8073000a105c268890b0156468c8bd89c3233e0d1c2e785471e861ccc24180130555151e2e780fb1e66084400f800f0be617ac7a58f490d424e0432086431e8e3d142b68600868f03ec7998073000a08441508f3900b21344486898d121627142a38f4b068e1ccc3968f431e9a5f6424f8f4509323d1c32194b51e810d1e00297d30f1a0d1a2a3c2a11e72016407d8f3300e6001410884d12346467c485917b004e4a447a185418e66134e92d82aa89a303f407d85470a8a15047a58f431e8a4444bec44179122105a1a3c0fb1e660ffc1508f3901fa00941a783471e75105e7a780fb1e6608441ff82a11e72016403980ff01fa00140758027004a39dc43686ff069e3cec13483d3082e0bbc3c88f4509a202ac49181bb0c8243b446f44d1804e007c00785330a7613b42b68f46882f01cc00280eb129246ac4918905037615142a086411e8644247a2434f87d60c2a1a3d43b21d62502150c0fb1e6601cc07f80fd000a39dc1a383b702a60ecc4368f3f04220a847a1805b014a028c37f8f4f06a655642a28f3b069e103e48583f192da490a1a7c0190186462c9a38e9885430d1c1d980fd01fe39dc1db886d02ba009c3a699150926155c46f415b8e9a1d5443640a189aa0f34c73409d9e8e039c07091eb1e79001604e8f4f01421ffc0028343014b0094159409d814200141a180250fc20d5c1a88f3f1e76027415882b325961f442038302813b00141a18025056202841a88f3b0f520d2c79e83571e7e1f840ad8f43000a02a4052809d068603ac01283b3076a3cc415987290eae0a8474c84b9081e3d1a150c179258a05247a090fd298223d4bfb8f3682b702840028e7702b63d141508f4f06ae0d3c79f42a1804e00949aa87530f460e4c150434f8686001401282b10686003c1a58f3d142e3d1c0ad8f450aa2007c9be80a106a23cec3d48157000a02a4052809d01d6006473b839307660ed44368f310302169c0a4860112364d3c27a93d882b702840028343004a13241f88393069e3cfc1d9815b082e3d3c1a88f3b22461f4496582b2882f009c3a999150b4663c4082434f8726028400280271cee0d5c1a78f4f1e761d4c3d282a1acbe64520adc3cd07e2001405280eb07663cc40ad8e9900de3cd40ba81491226247c15085590aae3d3c7a58351288a3cec1f28f3285430d0c00f800f31d603020adc343003e003c0ad8f47142e152c79e98ef0181056e05283f1000a0ecc79880eb02f2052487e88f51ea21324012815b2b0a3d3a0adc0a1003200943f0835114c63cec17c874f0542056a1f8c00506860d1e01282b0814300141a18025056200140508f4f06a23cecaac8357080e3cfa050c0eb014215642ad85551e863d2c7a283471e62176480590ff24a10d1e012800506860d1c15c8e7701f603fc1db83b31e7e56bc3a04353872603ec1d983ea868f2024050c0050686009400780a106163cec1a28f3d31ba3a6415982658e866382050c343003e00140138019004a39dcb3180a10566028e3a597508143009c00f80192cc60f34002834301d6009407f85a702063cc42798f331e8a028439487531e860fac51698f481430ae420b944f07e100161a180270032007c0078f3906a60d1c1a68f3f1e7a3cec05098dd1d32028cb3183e5000a532c15f8f36800b3ce41a98f3f06aa3d3cc7a8f39069a3cec1aa8f4f0f4e3d143c683531e7e028c1f28f33079a0d1c79e800f06860284c6e8e99003e4df479a91911e8e02a40758643288a248449388f3131a1354269800508664da47a1849713023d22051cf39068e3cf4007834301420d4c79f801f01820d3479d802506f2448a050cf3906aa3d3c2aa8f450ab23d0c219855b1e96007c8c88f47069a3cec1a38f3d06a63cfc05480a5014602841a180eb004a2014182830b064e0f341f28f371e66099432194451242249c47189c700661a7474c86c709a146461aa8f4f001e153c8c8526191ae21843d5520f8aaa1e8c9c151ed9e821264c7651db8a7615747a284fd23de1e44218989aa34b1e2cbfc8f4c940f0d542ec87333201) (ReplayFast.packedGroup 6 0x27c7a1801f001e14cc29b80c11e8e0384350414ba11e02ac7a780131e62083c04f8f4301d6009c05f836b06ca3cfc79d83d30542052c0dd853d0c823d1440384f28157027479c98d504c602fc04f8f43013a3ce439980131e62083c075800f06b20d7479d8f3f04d2640c1e98a070b9e175451880ab1e963d2449e869f123e3d1ca4d81ba84c7027c7a1809d1e721ccc0ad80ab813e3d0c2a280131e62083c002807300ae24344c1890b22f602742a08f38813b009404e80ab211e529c79e40ab8156098c1b083671e76052c79f4263813a0292055c09f1e86007c00785330a8a150c29b8f4f1e963d1c1b4921f01820384053d8db1d31027604f8f43013a0d9c13180a71e7a634c0098f31041e01cc00280eb23260b6c0ba87ea814f00948e3807300263cc41078005013a0d9c1318057013e3d0c0538f470a6e02ac87e98c30bed029e0d8809d06ce098c039809f1e86004c7988005003e003c073926b136a03047a580a70a6639fc25c84210301098e394815b813e3d0c0098f3101d6007c00780c30d3e03047a3854d0a923d2c9678f44813b004c0d89759004a02748478f3d238e0e4c1de409d80263cc43948f3f013a3d343a18f4f00ae027c7a18545041e0014039890b138a052c79d815b079a55643c687ec82b7004c7988073041e001402b91dc8297004c7988073041e001402b840e813b3cfc0d8809f1e86004c00f800f0ec6029c1b4814b0a6614dc04e80c08297004c04f81b10ec6029c1b483470e523cc410780731e86015c002890b121a25b44c1847f08663d1492184051e760f343d39558814f5d647c4875710ce041204fc0131e62015c00280eb013e14cc2ab85510a9615647a58f451e8e3d3c10b80770d3e24348d8899f0ba63d2424b84a31e823d3440897c0813f004c05390fd11ea056c74c809f1e72052c79e821326c2128cc764213a11e47848f6414b804a003c177835b12120d3a04fc15b1d32029c87e88f5058a052c79e809f05dd056e053891b133e01bc250849b094a3cd47a38f411e921b248f7856b1e7a0bbc8ce95ec8297004c1668f4d094612649b0814a814f004c798849d1e7e098c053820905de3cd479e806f1d32084c1b3815a84c7004c79880eb02920fc4131449d80263cc4075801f042a50e40a485cf07e23a649b08173093a128c79a8f471e9a62f4177849f85be3cf21f8c06f094a266479a42ef80263cc402b800501d6009c1f8835f06b60d741ac8f4f1e723cfc79d821500ea0bbc8d1869f1e8e127424f8f4d0e5a50ec8bd84a112323a649b092b08863245ca1d43f180263cc400280eb003e003c06098dd0186038c74c8f3502e608240a4919321fa0004bc3415b803e003c06080131e62009473b82170412083c7a58f351e664b4c080815b05650d3e7a7875305650bbe48a91b502a24934a1d42a187e22492009c0130542635c7a742a180260d3c79e835906b63cec79c82a1127a0bbc394943a85df0a8449e8013069e3cf41ad8f3906b23cec1778a311e850bbe009834f1e7a03ec1ae80fd0fc202fc013849322224b7a150c0fb1e66004c1a78f3d06ba3cfc1ac8f3b07a60d6c79c8269054202fc00280eb004e46ac48f82ef03761e343c8864109e63d121a7c013017e03fc07e8027004a39dc1618f39069e3d0c0ad849302ba0ad21a7c0fb1e66004c1618f3906ce3cfc1b08f3b07a60a848478073000a0d3c74c80550a8a47721a7c01305863ce41b3806f2d110a8600980bf01f63ccc00f820704223cd479f806f26fa0d9c74c8f3d04270b1479c4013801e004c1508f3905863cf4050d8dd2f29004e1508f3900b203ec7998073000a03ac73a8e790a66004c0508f3b069e3d0c2eb8f4f0ab615547a58f450426190c21980ab23462434491919f131a51140dc843124a2135426783d107aa1cc439a84d08baf3cec4a19794869f0a8479c801301423cec299805901f63ccc03980050aae15442ac8f4b1e8a3d3c1098643121a26341a78a3689a3175c3c7920a8027004c79f82a101f603fc34f83471e8e15342a4866709a23a6406580c91e7a17de2108f3489a33ccc34f8f470a923d142a68f4b0c86152c7a7806f03f6134425c875a89a301bc79a8f390d3e3d1c2a58f430e662f8c11c85731c6102861508f3901f63ccc0508207082f3cd40379794814314cc0098f3f05423ce402c80fb1e6601cc0028e770156242c8d1890d124627148cf898d01423d3c20b85510aa615247a18f4b1e8e1ccc218842f1e820b0c79e84d10f1a1f9c7a684b30e1a3a62268c0eb004e00941858305079a06ec32084f10fba144c46644318a6611fa20bc0fb1e6601cc002853305423ce402c80ab124624344c680a11e9e468c8cf80eb004a3d1420b830b079a511421844179e8a3d3c2998073000a0164486898d2346467c3c684170c8610c67a585571e861ccc17644178a6613541a7c43308623d0c7a0849b093228cc74c40a18a6603ac01285590ab615547a18f4b1e8a190ca2284330141004e1508f3900b203ec799807301fa0014075802507fe08440098347082e248c1a785330ab2156c2aa890d1e863d2c7a2898d0c86511421983d309a213521a7c01305423ce407f80fd1cee0d3c39f8f4d0a7f003c16382cd1e7a637474c434f804e004c2fb834701f63ccc1508f3901fa03fc00f800f018214fc20b896b07fe)))) (q (q (ReplayFast.packedGroup 6 0x178479a41bb8aaa3dca0cec06f1e6a0014007816702c259ac0ce8f49094e12e47a18f4711423d140c7814f1e7a12ccc798f411e7210bc0dd8f4b0ba211f415e8979276e3cda0ddc4b91e8e01bc2538f431e6a22847a2814f1e7a12cc029418f9e6a003c10682071e963ccc2a9900d0cb61afa0a7c14f02b7129c7a1414fb22212ec4d997ef00de3cd47a488a11e8a10bc29b869f031e0544798814f234d054610485d50409053e002805d008609ac015844300de3cd40078e772ffa52bc79f94f52f365f740b3820b0e8663fc79d414b8a6e49220a2c06f1e6a14dc2aa855b1e8a3d2c45091ca82033cf4159826b05a63cda055c217043263ea053d909014e155c73b8f3d0156124c2e785f31dc23cc49b0821311de24441598367029e085479f40ab8d3e00a42168435087a3d047a2853522fe588c79d8f4f102a6272053c4a31e9a642424f40a18316032402a8005001e028479e835b230a2424052cf4f05c20b547a68f370e864e62050c36d23cd027e9568f4a813b63f411f409b8066260479a82d101c63cf2033c6f90e4900f61ad82b107663cc40bc803d1e860acc394800f04ca3d3c48492c5019217da01ec35b05620ecc1398f4d096e48aa009c0e71369002e74c800b001e029c1af921e80170184c6f40059cee009c04f8f43013a3ccc0808103000a14cc2a285430a7a3d3c7a58f450cb6151c2794005813a3ccc0098f31000a03ac00f800f00163d2c033803d01363d3c050855b018202947a39359245a038479a8f3d1d3205cca4a40a581363d3c0528f3900163d2c00f80ab1e6a01bcbb58740815700f404d8f4f0142002c7a5814b00ce029479c809f1e86004c7988057000a03ac1048a0f1206468c74c8177233e02aa04dc00b1e9600f40a58067013a3ccc04f8f4300263cc400280eb0032007c007809b1e7a48b47a381451e6a08245078e9931ba037c2a9918b1e8a05a403b8902828b00f40058f4b01363cf403380131e62029479c814b000a027c7a1873328ea634204dc0a5136500f603380a51e72027c7a180131e62001401e81451e9e1ccca3a8f3f06ba635201ec067014a3ce404f8f4300263cc4075809b211e3cf41af835902a23d3c79d89190e6600f20a2c06700263cc400280eb06d60d9479f8f3b042a4852033c0a51e72002c7a5809f1e86004c798800f0b9e17547a480670d3e423c0a58f471e7a02fc36c835f06b21afc7a78f3b0e6650ec7a9814480cf004c79880a51e72019c104841680cf027c7a180131e6217547a48057000a03ac0ad81bb1e9e02848d189052326467c131847b014a3ce404f8f4300263cc402b80eb054e238403398c684c7004c798800500ae468c8da919f014a3ce404f84d31e8506ee0528f39013e3d0c0098f3100ae001439981bb2346467c8da84d28377027c7a180a51e721ccc3f0800b1e960274799802700ea01dc0f48f3b1e8a154c32d84f30f5253fa0adc0a51e72002c7a5809d1e66027c7a18027017e056c03a80771e763d141b2865b09e63d3c3d4873329fe07a20adc15b1e7a02c40528f3900263cc400280eb0032464c0b482c523163a620adc0a51e72027c7a180131e62015c002835f06b23d3c79d873300ea45e4a1d40a5814a0d8479d8075000a0d6c79e908f00263cc402b83671e7e0854485896d042a100a0a2c09d1e66027c7a186410cb628d47a240a5828a027c7a180131e6203ac1778e99014a1ca4240897f21fa05e40a6414582b6002c7a5809d1e66027c7a180131e62001401285cf0baa3d24131814505de3a640b98f350db60a847a281bb11d1098e1318e9905df027479981030026009c00c801f004a39dc15882b32cfa1cf42b3426380263cc42e7815b00163d2c0a5800501d6098c4aa82151e7e23540058f4b013a3ccc0818101004a39dc469886d05de540415c42ef8e7a6382150c55321c5098e0058f4b013a3ccc013800f00ee00047a291e30aa6196c27588f70d7e13d44cf920282b7002c7a5814b013a3ccc04f8f4300263cc400280eb003e003c7a392d10a9a3cd4060820901c23a640b9815b0b9e17547a486d90d7e196c7a2807712a9056e04f8f43000a01a20a5c01f001e030c34f80c10a9a3d1a005c00b1e72052c1b380131e62085c04f8f430bb2027479981030202001407580251cee402c48d898302b646c403a8077001a3cec7a2848307ca1ca4aac82b90f520ed4436415b804a056a0a5c00b1e7200940a5908f1e7a0d6c0adc15b03771ca4159414b9e7e027c7a180eb00263cc4805891b130624540058f39042e176404e8f330202015c00280252362638c0068f3b09060d8439482b9112a0ef2005c2c31e7a027c7a1814b1e9e1ccc0dd80131e62085c2ec800501d6056c00591b08377027c7a180131e6203ac1ac8f3b0862402a0a5c2c31e7a004c7988217013e3d0c2ec800501d60d7c1a391b1014302747998027004a01d403b8f3b01423d12055d24b1e9102862aa87a70616072c279409d829602ac7a7809d1e72003c1af8347014202ac7a780131e62083c039809f1e86015c00285330aaa156c4868f451e96260c21985d908f9052e79e814b013a3ce404f8f4303763cfc13190d50d41098e79e81bb1e7e423c0558f4f00263cc41078073013e3d0c00280eb31ee46c20ddc14b211e027479c80131e62083c0398057000a06ec93f890a8377) (q (ReplayFast.packedGroup 6 0x602479d834d00d2083404f418d80de056c8b798c11e6d02760d785eb1e85026e0ad806500263a6473b81451e72642444b809b1e92178c8af91c700de056c0738f4701c63cd4032809b1e92179c7a586c7028a3ce449980c300263a640c5809c8137019403780131d32056c0a28f393212225c47780e31e6a030c05680051cee063404d91e11e6e3d048b7826b0762498a0adc0ab1e7901960098e9931b60014007816700263a640328f3f0766637a032c06f01c63cd40c78f43000a003c0b3816131b205a406180131d32015410580651e720afc79b815b0e521ccc3978f4f1e9a20940cd8f410cba47847a288f329ca265a0cdc71b234a12bc86c415b80de030c0098e99057e3cdc0718f350416015496282cd1e823d34a60815b1e75019603780e31e6a082c0c78f4300263a640738f47000a003c0b3816131b205a4061805532121ca496280651e823d148ff819b11de23cc7a7896724f21cea0c7c0131d32063c25198e0831f0014007816100de004c0c79359035d063e002800f02c201bc009819d031e3cf20cec0130aba0014007816100de0db412c80e8831f038c0d7406f80de02ae00998b480df004c74c8f3d00de3d3405581451e721d1cc8440ab8156003c902814e82b7638c8da943a82030d6486240ab9e86063c0a7819d06f6232c03781010a6602fc05c8f4d00263a6400798970e863d3c0dd8f47243e15247a58f45042602ac0ad8f350caa108479d8f3f06a21e443f6896f0805084ebee916f067d056e0098e990192062c962815a837706740378f4d00263a6410f8f4b12ee14ac79d419d80de02fc7a6838100263a640a28f39320e4e648b7877b2fad063e03780bf1e9a004c74c818f24fa0e04417882b151e0b541648f371e720a6cadc9398831f004c74c98b70666641a0bbc3331199056e2558f40820304040a7cf39028b004cbca41018e52004cc848e9880df004c9154053a2be0aca009c0130e5201bc029815b1e79014e03780531e9e053c7a6805d001e04047a3854f3195040603780130e5204047a180531e9e01740078537031e0da40608555028a3d144cd815788663a8a037c14f1e9a037cc854013829e3d340ab8f39002602c4059853e802704047a1814f1e9a055c79c872f00a63d3c0378f3500ba003c0bb818f1e7a004c1af81bb1e8e03047a285370ab610cc7a5847f21ae429a0c7cf39029e62ea0bbc1011e86053c7a681571e721cbc0298f4f00de0174007815b1e7a205c7a3854f01820dac211415b82023d0c0298f4f00de3cd402e800f00260d7c0dd8f4701823d1434f85370ab610cc7a5847f041a1b1c4bf919f1272266c11f856502d24da4022918a82af04047a180531e9e053c7a6806f1e6a017400783692f92588c9c698fd00363cdc0ab80c12316153c0b48f4721b6056c4078817324d056e0378f3500a63d3c2a78f470ab63d2c363869f0a6626742b44157829e3d3406f933c8203053c0298f4f233a63a479e4053829e3d3402e800500a61ca4396872b1e723d0c8bf8f3b09423d1c34f853b1022040479b804304d600ac2168435087a3d04c4e8f448203053c7a680530e563d0c99d814f1e9a014c394872b1e8612847a3872d1e7245fc79d806f1e6a003c24d84a51e823d2436491db0aa2481499e4053829e3d3402982cb1e71014e0ad81e902023d0c2a280531e8e12b47a0842f08fe260c02d806f1e6a45fc79d835102ee63f4486908f1e7a4e640ab4177829e3d34a7c94f52855056e0808f430a8a053c0298f47095a3d04217847f233e016c3f0806f1e6a0174002800f0eb6056c021826b00561c043ab94ad11323cc48b797dd22e2082479e8f3b1e7e423cc71415b8fc2053c080875b1e9a014c7a38f3702ae186c99e4157829e3d340298f47095a3cdc0808f430a8a3d04217847f12f646ac070800f1e7650ac133920506b615242ba8f4507020c34115405382ae3d240808f43029e3d3416e8f3d10221a7c0378f3509623d040a585e1233e3d2c4cd805302b5055e0bb81e902023d0c0a78f4d10221a7c2a2805b00de3cd4a62899b133e467c23f84810866173c2e885d51e8a3d2c798818f0aa6055c486417782023d0c0a78f4d05ba3cf406f88110d3e15143f0806f1e6a003c3ad920502ee3d042588f49298a266c8cf847f090210cc2e8990d1e8905de0808f430fc2053c3ad8f4d001e0b7479e80df240a204434f806f1e6a052c2f0919f1e96266c2a9815baf823d12080c15b091a056c0a78f4d0a963d1c408806f1e6a155c7a586c70202394425286e882031f840ad814f0a963d1c080806f1e6a155c7a586c70aa205dc0ce88cb0fae1f4c3ea87cb040631947248dcb1c9e2fb41fe82830de213f487c419d8fc220c20bbd8730dcd04060ad836d017e053c7a682c71e721234080415b829e3d34c85815700de3cd402e800f01be241cc6e92051e760d7479c807504d23cfc02c820b09423d1c155869f236a1cea0a7c15b033a3cf4bf7814f1e6212e47a3806f1e6a1a7c3bc81518a6e08240bb85d502a20034a3c415182ee05420cec213033a3d3a109c4b91e8e01bc79a800f233a06ec7a188a11e8906762598f4109723d1c0378f35094e3d0c2f088a11e96014c7a2414fac9e06740a78f3d096608641098f4b0be6014a10cc06f1e6a63947a24213829e3cf400781bb1e9e129c2598f4100de) (ReplayFast.packedGroup 6 0x1b0456f82ad185d019e3e680668ef31b0456f86130c0e316c3bc84112bf91de6309860718b61b0456f950108221de23f3c893116622d46308c3f0f531accb2b478f91aa417a169c3ff05a51e36359859f14751d5656f87552b111de68b196228eab0f1c6058c1f055b4a4c15697d70efe5aa23a9c25908551d3e30690b48e9b181c054449d85360a7c3eb91d889231274248474987961dd458347478b0e1baa3a0c82311991cfe0c192548bcf179ca3e47358dde221c42b47318b321384c1585ca80df1be404f87d900ce4c4c1368049065a01ba396d7692e6223b2395c7432f911c6e44886ad0e1b202446b46d9884e1094bb588d88d430ff41fb8c3e8d3f08ac54d8a548d3b07340e982270cbd197678d84f91e3119567aa8fe88c37006c01281388bef04bc08e8cc88be72f3c2f9810d02222bca2f9cb35021632e22f5c0d7012d178e45a97a289e714c434184f30a5117863f895008baf1e14a7745cf9122236a2d5c601097e15ae2a484ea89f713dc27d919a8acf013402482008acb0b9c0c4455181f232522a5c25d1d09151e3ca93b307ad15063e893008a7f1f5cc07453986fa0a4c0a7453387ee24a48aa452b81ea073a10dc0f50436073a26ac0d70127011c04944d38d2e08dc9c744d1870644d20c6c8cb031a133e97583a8896f169c2d290c8894b18a491344a18fe24ada24fc0bf06be0d649af449d859640ba248d02f05920af477944838d523f0a23ec7cf1d5d11ee014830306120d942d5447189c24a02221c613238910d63eb94148863009400c829c885b2d5c38844178fa20be419f440f8ac22062202d80d1199100e3ea90aa88031ee49d442a5825e0a921f8cccd181e53ec66743d38fe223621d9c7cb300654e4300945486b71f5c1bd883886af1fd492f434fac8a0ea21a3c44f15390bbe23894a085d71bdc3bf89c885bf1bfc00e801b0ec20ac4bee80bf26bd0b661c383a51cda0a440ae802a85a70b8c1eb42d1908e210c33d864c859b1c042488756857f013402181aa855b0e1c6f642ab891e516a153c87f070e4a4c8a48425084e0eec02685ba854b0a447b142a18d0e1baa12dc25b256909ce33d810d0c99099e63c8c690ac2311a115caa30456185c30c8de284cb2d3cc2642638aa64dd2115caa31c422a8c30a8dea843308645aa8b3b0c0e2d1a10fc2272df9086610c8b3f16610866309954e8427218c43583bc83f321dcaa541bb81760aca0cec7bf0eca1bbc40c94010e1d061ebfa818683370e143dc83fb05126114173951703be0e820c7d2bf0b3e0d7c40686b31475063623084750b8658620c4c7b72d310616231905282b711a42e4886714dd053e3ed8724828f1f84bc941458fa21eaa07bc7812e7102ae34785c709526012054c591089e19e42d840a7a7aa0692052c019023a5b0a050c7d105f21ec204fc4e1251102761488135075101be04880b101b644741824069b10619ec33b8e0080cb5ae4b558e0080ab086c64d8f5101ea58b201ec8b310ea52da019c86910c20eea009c7c30fc61bd44a64011874a0eac07b804703f2024c3468138801f06140be81910311002e1b5937a80130d6c8b7826b27320e04beb961300a2452414c400591320ef2001c517272d00060098e9931be00040098e9900063cfc1a48357014a3cf2001c0010152004c74c8003000a641a000c00b1e7a004c74c82c51e72002c79e800100263a6400497b28017000403780131d32039c7a398df00163d0c0098e990a7214ec7a58f4f0ea6029a005c0130a6e15142a18f471e9e002c7a5400984d601bc05880131d320acc0048f3d05be3d34a29874305d63d0a004c06f0162003c07389091e8e3d3c29b87531e85001603780b104d60acc44c80ad00263a640028e77075a498c16d8f41007a3cf2000c06f015a004c74c80051cee00040a28f3900060eb41da82db05aa3cf479b826b013600f47a0400380ca3cc403780c30162004c74c82b1056e45c479b82d105b23cf47a680e701c61d1c7a38f351e86051c507400180ca3cc403780c300263a6402a8f3f042a002479e80e31e6a05cc0008f39059a0afc7a680031e6d00060048f3d00023cfc0098e9922de3cdc019806f00ca3cc40718f3502e6039c7a3821501860154bee8f3b31c623cc3a740098002004c74c82d1058a002479b826b1e71002603780b100263a6416282b11e71000679f80691e720044004800100ca3cc410a806f0186004c74c80ab1e7a038c79a817321c2478a008c0651e62085403780c300263a6402a8985234624cc48a801100ca3cc410a806f0186004c74c8055000a003c7a3935901ce3cd479e90ad24263cccc6691b28023004c74c801131b5026e1359262802301bc0098e9900ca3cc407180111e69000e04d8985232623bc00191e2813701bc0328f310186004c74c807500123cec0a494c121fa3d0447a91e080d3019415283b880cb01bc0098e9902b6038c79a818b029e0194034809b12ce01bc0ad80e31e6a039c0098e991cee64241d983b131fa3cfc04e83cd08020d5c7a7875301461d0c2f184c4813b004c74c806f02b6038c79a806907663cfc0508f3b32120ab41bc970a80d301a40c68f3880d3003c002815f00de056c07180650026027404d897900de056c0718f3501ce3d1c03285cf0186004c74c80050a6e4e1c92884811e9e3d14394872f1e9a))) (q (ReplayFast.packedGroup 6 0x43c5644e798222042c5894e7788ca01ba73ac59f0d66538444992bd0bf939b66a987b91ab9394659287bf1651393e9de83a09c631fc4c3b4e1b90ca217c43592969bdb1aec9ad4deb81fa643a6f1c7ff26bd1a7634e866499e3046c095802a847b081c11e49198dfe24624a2c7c51289262e072898a83cf0fec0f348c98cda623a3aac7551191129644b84a48ef7150cc7c415181a2054224ac77b092933be3bd94f08dab19b436a4ce989ba5f92672c8952df10c7e3de831e99c719bc9e44cdb8f9655325e7c025179d2d5e5ab9164969f02ec5a7453d8a7a3a0266ac4f7281d281e3198a0684b7161c12d4cd18fba273a166c89705992ad61968ab486331a3418c4ccf8cfe61f2666c1952209332e37f9034998f0decbe84cbb8c426042655c7cb2f192aee30f8aba89ab1f5cb6f42558d1250da10dc68104a907d60fa84d483df07bc10d4c9f8f9a4a0a64dc89330a532563e59802991701c47af4223844645da0f8c88303e1319602e9472942321d45084c4d8f96595260ac7b92dd50c6e458831a981f1ee4b7a4bed8f724f7a5f1c62f26092f7e0679212979f00645ef46b187121ac21cec8b107391c563e28714971b19e466a4b579d3650ba5a7c4132dc12cfe59e967a966b09749ce4b318f965cf2315c6890c552bd63448e1a956f1a0cb5a4ab3a8de5b8a551c0d725a92a6e06b949e843f196c10f4a73809a453a11ec0c50479297e1598343232528de1238422946b05641db84389463196c8764a1790c653b21b3c367056d25be37787670c1225ba4fcc675089e184cc1344fb90e2184c2c98a2f2bf626fc27d8644939b19cc9cf8442930b1a3c0938633156d260633a989292cf23ac20749438dde1d343b28ce1068d24f634297809193484403c46d990d6218cb2b8659222514c64a186d90a62156c4c246d988260d7c21245318a62203444886d890ab1d8c78347a99126236cae385f908265bda36cca730db2322a298c9430f52338c3c2888d0a6233c4a388c8a8a6323246638a1714e61ea4671901d19d2221c42a8cdb12ce1dbc4518a1b10e21e143e98b8d127a0dec60a8531012e32ac03d8e7b121924f63fd8a732ed223246638a170f52338c80e8ce9110e215466d89f90ede228c51189d10f0a1f4c41c855d0d961b4434a8231130123263fd8a730e5a1ea4671888d86fe1f4c3c288c88f53259c42a8cdb14e61ea43028a17198e223467886130c3232ec57a92650b2e281c449985312861cb41bf82590b1201b40748e8501311ea64c28a73127a1ea44e68c14927b5a5ca9e86b90d6e103489584248f531f1c51a8cf10f52331c442893d13f21dd48e247a9946a33c449e89f90f52273460a876b143655e467487f71285273651889cc8f53224cb4b87a92a792736645885519b628d467889f92832540434a87f70d9a33a44e68a1d2af128d6b8c8c8a936b297c4514967936a109c5398243049e2bd4212912b2e0a259a49ec855127a26d4aaa4a338d6e4a52518c2311d0912763eb837b093a5b7a4b7c96f2909212e8e288a3109650a2516c4c7249e131250bc85519b618343078cf12e4a2bd2507c5992799281e095846b0b9127e642a8cdb0cea19cc3358cab197633443ea980e881f1f04207485590aa33c49f48855111233c24e4c8750c99271e345932f14b5270e22c85c493674ffc4514855936626143538cd10d56331c2ca969710e21a54539885513862e3433889c5145e327c4df840d0ef2191c4329592938b19c40da8c4c9387296c4dac411191526ce4c286ad0d5e29cc4d982572cde10ac64f84ff07ea30524d9ca73171a2acc1fe966f305a30541b99376933b1a2c899499b820e5c8a4a2c6792bf109ce43a827290ab251467787c110aa1a246554999821a4e924cbc68b30b1263643d948690ab25143da885519c9262e2a7800a930b5064645498191ba173c4bbd2c1085123d647a931c92df33843874945928a18e457a8ccb12cf0f2c6784945999633c42c2894512ce1ba24b6c6872b7525ae43e931e92cf0974abe49558d1257324a6c22d084d252612f86ea928b251435686af14e6572a4a2c6af14e6097c4768943aa02322a4a0c6af0d5a44ac46a976511d914c643d8785121215ecc03846510ce218437e963b09820a6402485310a521a0c884493d982a0fd41fe8c9f00f22e3249cc5992c0e494a0f3c1110cf6079a494c8970bfd249ebde81292291237e35c89270cc6197c112886311bd249606086b7100a2494493c8cb24c12496331865f2cb24a92491c92101821ae4bb849218d6e4a1a35ac6b51f85247e1fe807b0cfa42c419249198ffe4b2c3d987d12171245e44a96ca92271bfc381830a921b1f24c3a490b8df224262328a6e920b1a342e248f7a5b6537a47ac6e3219a1b92474c5ff01e64a2a471c38507e60e82029c3bd077e0d9c02942b986ce0ae2450d2410749215e26581310f251b66a0c84110db1205e01f81a4902326fc4dc8a2f1396079436642a788220a9a3f6c6d911b51fae1c396a0855b4fdc15647558f9e4302156c2ad0c261b043aa47e7840603649594779881a1b64b2b42ad98a6181c62d86730d822b7c3b182ad18321de43bf8c6f0fd61f9c14287bf10ea285450990f513b6255c2d6962727951fae3038c5b112e30641f98c3f185e0564203821309491de6617877918a50ab6629860718b6) (q (ReplayFast.packedGroup 6 0x628c2ea874480e312c41188143000a01c40d4910e80e312b424d84b1000e000c00280712292474a038c4ad093612c400380030462050c002804322221c740ab8070847b081c832907720fe14d4ad942078a6e0ed20abc0d50679054644c80050962126c02194cf220a1d5c91488cb0fba219c38085c708ed01c60d4918a80070344104805704d65f748b782b122e253d4058834306d21ca41d68071210a41b483e90970a6e01d440a873b06e2467c1868313076a000c7bc407181a2082402b86c902a2419484480750a76460c791400784120014258849b095a09ac7d99091210605ac07685d5000e5f748b782b120d641cc1a1836900ea033c48185452125001e256849b210612c484885d5000a3ecc8fa891b1306494484582310286010c0d4910f231646ec0588f77271a23e444c830d20a6515489040058962126c256826b0086477c0388fff02ae050c00280f502ea001c84890830baa081c08c8117053e119496188f0840f03d480880f9072609ac021918b237602c47bb938d03b624a49a18acf023a0a7a003c00501ea03ac013807102ae08247ff84b1093609ac021805d0292245449b8007210a403c3649255047a075c7ba918901aa46ec04990d308ca0a7a003c0eb0412052448d898301a203e407a83930086629c1358537040e1ca4240847f0baa003400380a30692425c887834b20e9081e8bf900914bd001602e826b1ffe010cc538207000a44ba1dac48105da17548464007841214dc0a8919301e2404a002cfff0086462c456805d04d65e8403881570412050c02b91df0962126c256886511320ed4002917f0566588c05d8343106e501c0159229053e115c18690ff024a4b0c0a088f119160eb40038f6b0a6e05447798bde800f4224832907f000e403a1d6cfc920dd081e02198a704d6017405890fd225d055e7ff80710962126c02198a704d60174103815701e60edc8974157875a082c1ff84ad0086629c135805d1fe63fb48608fe50a6e0344887939902d21ca444c97532b8a5e8411f8ff102ae24da1d6c043314e09ac02e90191fce3f94b5383b5075a443c931834981f204649a1829e840f3ffc038849b095a010cc53826b00ba033c1a490191fe63fb47f3853700b65a9c1da83ad24c603d407c8fbf2686028c039820724523fe4186834b11c9406602198a700ba40621a4cfff0086629c02e8349203303cc1d883b701350d2624d8fed095a3fcc03883490416033c7ff84b10086629c135805d00b614dc80c902321fb22649c6502387fe5d4cae2912ea033010c0588361231627f47f18169218201d48ba4fffa3be030a7e4d07302a241d27b5d07b02a241f2038d1df00e2030e8b79171084501c625891df2042126c80d8071032a3f242ea8169095a407c29b8043314e09ac02e80c312ff529cb53842281871ca444c848112fe43f40a680eb225d01c624d91df203612b480f85370962408402198a704d6017488797db231646ec80c80b101863dac9c68071113244bc075839301e603d407c8fc91ffe028c2ea820f20460d2c8d8512fa4c6501c1d1829ea20b4414888c26b008655ca882d4cf0dee126c38f45bb884a010c2dd8426800b037c9cc89fd000943fe135804300ba4c44b56829f004e1bec3ed8f06a1f303e4a6f50f58dd6088437150eb8cde1bd43f19674a1c7236c372898b0dc51cd643b8887050a1cd499495aca13f19e430481f08a47148c96a464f814215543274b9187ee0fcc5c8458b8b1620d27dcd09f1cb238b43038e109e5b3cb4103820f1f813cb67968fb89dab605476a82091d7143863e8870705ee1eb25f8c60929712f0e5f88bc30cee373a86dc06100560acc15885a72685435e2aa962328a2169c05143538aaa5e12082d7dd22fe2264b1a94552ab213c41a981cb0b4e041286ac78b094643621f1c22507c63c52866c4250856096400547938e0a1c1c67845018a0213dc3c950c5881a0fa2860cff50d923fca02cc05700b23f7a5b6c3f316d901160228476a173167c2fe50b590c6218433088cb0f5942c6abf867b0cf22f12856c04325513e460f08f90a14f0ff4619508fa11e429c58786091601429e30586171a6d423e57f8d1b0c2234a282fc53b23f5414e8358f77062641ca81ac229244540be114815ea03b61a446c500d83f6080c34296e6a01721b41d380f924c5261e29e898724a13fa621286d708553dce33c844f2ac60d1a7b1c86510d21d627afc52d294a149a7a9cf531bae1f246374f538f8e1f146234b89971231bc3de8e609e9f16540da88569e9b1554a28473188c61cc27a5c6f92ef53d2631981849e8f18cc98c4c978f7e3faa4b1c2370c2a24aa497c8b3116a325a362c8730f7e178a326c8732bcd079e4af8963134a24bc4df938503ce1b14b6245338b2606d445a803d0c9a1b142994f458b264e927a1c561103d3d063f791589e7f1e045ab4f3d8c264e1279dd0ef053d3ce63ff92ca9e6f0e7cbdd4f3588ca019a799c55509d53cc63db85309e371efc3e08d6a9e33005c00f805d2eed3c1e96495409de75fe43c5961e9dc331ec5c9811119ed39e67708e7915d13b86085810d19253abe2cb931c95f32be4c25810d021632fa57ccb3b15ae044457c4ea3820a33225f8c6750cfa2fc274dcf932ee63f2274ccf15225e0732740c8690726550273fce590c2a384273cce791752) (ReplayFast.packedGroup 6 0xdc1b4979b0ea2034a07fc89901fd040e67885c881d709ac07596232a0253d207fc387077903ee442874e81df0fdc29940eb818e1d0ca8040d3870e5be2067d1df0845031e8b8916f0849031684e97b8813721b403fc5a70b4a00aa01bc043053e1bdcbef400990ce3a8a003cf550caa3d5c2818fee800b443c881842a8007010cc53826b00ba000c88797db231646ec058938d1132001404d800900065f6c021918b01624e3444c84b300ba09ac002849b000e00dc1de94cf11aa5062004d5c501ea1bdc914829f024248bc3ee833d2b52244a002c393070e501c14f40038966000c256804304d60174004807f294e53d4b539623106e22b4bfc845b280e58d406291df000a0ef2062c26b12fe01fe00484b104d601740628465280e01fc9618117165d01fe259807f018a0174135806d00122264021849b0186116cb1a892705321c743a598a7018e055c1de800b1002108419e95a920b1031e02e804304d601fc062845b2c6a501c00484b1069206a2062c05d008612cc24d807f01861d2c44c98a704d60a7cab983a32015030e44c826b299e1d5c14f8701124d01fe24d84b304d60ac41b48f8900fe030c02191df006d01fe24d826b09660ac41b487172d3d01f603a807720cd01c612e86e8800b12cc0029758801309ac021805d231a5ff40ca800904e900de135926c801355cc0a99406800f010cbed8899314e09ac02e83b1013603fc9a19572800b010cc53826b00ba002414f871708b6501c08180052fb6462c058967d27190016135805d0086002414f84650e3a1c5c00380050962629c0d48a9b006e055ca53917f067900de1358043053e1c74bee916f06790026003849b04d6010c1499573006d001e8e991490086629c8b885ba800b126c135804300ba01c2001c4b1093612b4135804300ba001400180071f6642447f9918d203e060c004901100e303eca03829f229200de1d382b129ea0da47c44009895a010c8c6901f2ffa41ec1058fb3314e09ac0ec80371eee03548dd8071123a24cc11d80cf20e60cc4004407183b203bc10581b7037248ec8358641079a0d848bf97dd122628d201bc1d901de031401b8113230223fa003c005018e0da4bcd9111018e0da4bcd826b2c461d2c394875100e201f424d84b1000a000c00385370086629c02e845b0e3a11940758e81280e583c86d815708723e047f88fe51f7e0bb4069897b11f601fc7ad832d007d01fe01b81df00fd03ae22d80c706d25e6c13596230e9601c403e849b0962001400180070086629c02e94073172588c3a587290a6e016c7f88fe51fc6055c03b82ed01a60d147df919f23463fdc10888d51fcd031e038807d0006001425884ad0086629c135805d106e031c0a8917f056602c48c59573115a1c5c2349793280e583c0a98ff51fe23f947fc8fe30f2220547348e290c123832063c071000a09acbee97db22e253d424d8f8900860e9c14c829f0e3a119419e97a5258501f6002826b008610dc03e80eb2fba0ac4a7a80bf018e48a4c2184ed0a2e145419e40c7886e031a075c437000a09ac021815122fe0acc05f9573018f1194bc984ec80fb10dc021805d04d65b94c5383692f3658d486b8465222101c6021916f000a09acab9845b273205443a598a700ba01c4210918d042659f2038d10f2a865ff42134007895a010c84190851f5e3fb48c697fd203641dc06881830d92082c11f8935127623ec4cf800701be0024198830d00fa3dd2003d01b01a25f8c135916f056241bc1b490890a7620542b44003800a12c424d84ad04d6000cbee916f05625f6c8b894f506d205a400390831f5e4224837906520ee03b40a440078e52015c063853700e203ac2ea8481233e617c7d28fa7000e3ea2075cfb5288241f2038c537123624544c180710baa1202063cfb3212241ec84985d530ae15143a24003800a12c424d84ad0086629c135805d00063ecc848908302e21754c2f95731236116c38e84651306494484596e51d02041486b94cf2f2654b41594003800a12c424d826b0086017400194a722fe0accb539623016202fc8c581692ae6116c2329793280e13b407580c7211241bc8329077029314ec06982152b65031e063814d0292175410a907c818f14dc02b891b122a260c03885d524a241a4838800720f101c602b907520da41f4003c0d3309d000e00184b100ba1ca415780070a6e01c448d8983040e1dec24085d52042425406e826280e305443a58003000a12c402198a704d6017403880c7220605a4ab981e330be17540ab901283c7055c7c640c79f264084076817113d101c68c7944302d217548819020800f05443a582af0e52000c00284b10936010cc53826b00ba406c8428faf01ba05c4ab9845b0e3a11940388157201e078c107918f1236260c83f853501da42140b8805d000e174c06341e38aaa13ac74090da800f03b4842817100ba41fc00380c7a10e156c46a822125ba08f40638f74800f05c4003415788b6501c081967c80e3119422d81711132050c1a98e81280e59f483f83bd020614d4874900f1fee421c2e980078c861b0c5594003800a12c424d84ad0086629c02e8209000e000c038917f0e5205443a58157143e246c48a8983126e0d0c842873f03ae078c7ba832d23110d0e3948537040e1dec24084370f4e1754b3e98c52129055e7da8faf0a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1741da849101e226341bd8a6907562a3c0d087dd0ba503c621080b7015a0e0493e882b30ce2332039c00d0e8a11fc45680f100e6044e05b80ad002e008415440f180be017400f8017027e0694a314073876a59bc02e806109222a0405c80b7016a02b400f801707560e94547813910d620acb588381096a23c434e86bf05aa0b24039902b0d8e4052039c2d5059240b2006c2cb022611fc3a280f10c7e22b454080b7015a018402f805d003e005c0d283b5092204fc9498a8f10560e043ee800d2efa01ca006c74515025df400642cb822602dc056801700422054154ca8f08560ccc3a58380822711fc3a280f10c7e22b4030805d046206840898a6910fe0eac11c936f22922a0400b8021151e1c6414e87d70fba5df211cc0b7015a005c466833307024f6c95440f18e8a11fc10b88ad00c6017c02e8ecd1e3e08e42ec8f291ce603c4b588f1900ba018478082c3057a3c4c3a08ef081e302d43a2847f042e017402f88ad015a007c00b8261027203c4a314239842e02d4056805f00ba007c00b823904c204e475a8a46847301740308f012d620b0c7898a7d08425e0a10bcab130a1044e03981a102261ed43028a8114d245247a88a5714f629f453b867710ea1d7445a83f727d9044e5478a6880e7018402e8ed91dbe5ac425a82cb1dc5003623f88ad0e8a017c02e801f002e08c400680730272518c34f863f01e3452475a8a3e80e708c454080b500c6018402e801f002e05a4b589457042e04fc54789132cde10ac2138209039a23540898eff1e3a3b5c793807301e20d542a28a570472464a089c0b9016e02b400b84b5095220b408942178462017c02e81a482274d24541838125761632006c23108fe22b43a2805f00ba14040d288ad04621d1423f85012d6205a4540806300c2017400f8017027e21fc481875d1552296411c8913001a3bec77f84b511fe044a006c9130eba28e4106806100ba003425a821726de1ddc93b8aa6801b018c02e8f1d0a8600341548112842f02b4031806100ba12d49b784911e4249dc08082170a860d348ca491380c2017c02e89128ebb018402f805d0eba244e75f8ecb059612d4768490380c201747818f25059612d4797475d80c6018402f805d0bb23c7477d84b505965892280c06300be017400f801702721a7c31f8eb51d9a3c7ca498f2888ff22b4031805f003e005c28094fd027211fca30875d074d23fe3b78f048ebb018c02f94688a0322b43a285010a66007c00b8139229202b405a82610eb914ce030805f142e14ca47dca5714f654c433b8613227923c605c80230fa21f742764501915a1d1428088f091f30fdc4e2450180be224c03186290bfe21ac7b488ad00c201742808f19151e0e94364874126de109438c88d529fe1e2a478c0b5015a007c00b82610272240451f48e5816a007cbba81cf112602b4031805f222621ac2ff862904c259ba3a0ca8f10fe02dc0568421066623643a08380902b005c0108815053122b6534848128ae1d42414c7d10f59205e3ea8a8e8ebb24043ae46c38d860ea240ac01700424b34a44477b8c2e04347b94745a8ae1d143a8475d94aa0f1c51e4751951a0f2c51f474f8b2609ca1dac3b5059251623a5d3db05391d1631c8742876f0b6c1db448180be017412784808e87017c02e825d03591cfe1c490c48e7702d400f86672a8e595c0e6472d8d262332364c7d50fa615a44148b428d8721aca6a46578d023dc232ac86b0b95179e4598a888ba71634a6b45cd811e1f741a045bb8f8a27e22b4c06300ba13143c294d6825b18cc09696a48a6b1f1437797788a67018c02f86292ea9145e4d386ef2759140602f805d0c5206b2240c125034911fe031806100be285c737445582665b3cc0244398c7a518a1e6c01f002e574409c43b785863bfa1dac05d28b20af41d8c2c31dd10eb67d88ec502ea3b6a1c9c7d7151d0dc6343899486d31a1c37143618dea151a1a4c7b92e350d163db87e310310d0e03180610dfe1ffca7f42ed88fa219c51d42cd8dde1d9438742af8b3248f213ac687311908fe1299510847b21ccac7423b93aa277c4ad895312b2066a115c88514f90886465821282931a5c0a4421987ea0fdc5bd4217a0820b2478541e390d22194435875d2dd23e22062c633025a5a94990886b03c60312109c7ab0f620d94bf9421186c6386a103d339102d081660d83fd1725031650397bd08b203120f1c38b2641077e2f397c72aa106e63f18501103106de33d810d3121060e319815a82e31cb4bb492b682af562462b86091895054e9a2930323850546631985c829b254c18f414b83f601e40ea41498b2a271201cc503007210bc0a5897508a9044e10b85d932521dea006d479001a0812082c073233103fe32b85532da103f63c88cd481d7132c50540d390e621d470340cf8c5a1a1c2e640c3a13a172a02dc42f00b500de11582188007000c135804300ba001407580c3032a033c01b83a701fa0e1c15897bd01760da41668166819f0654135804300ba53d40a9957306fa034a061c26b0186529cb5380cf01d6030ca7a826b2d4e000cba980d3a2925f7a061c0eb000609ac021805d006e034c06191df074e3e242449644818709ac00180eb006e030c07f827480b7016c2a291a08187034c135800301d600dc002804300ba45c406184892f79034e135800301d6) (q (ReplayFast.packedGroup 6 0x3e02408d2a50cc51d763b888c3089e1d0c4228847262a53ca3a8c00d11221c6cbb8474b8fba4c023a2c679089e16ec4228847262a2a723a1c9452ab90936348808704991d061368caa8e772194434838b07a6448c65540b7801a0dec3ea87f10e7620d446685830ae21434bb480b70f551cee00687f10faa216442d837b07a6235c6558cdb106a08b41b191f68d97484442c837b0b9a502413686cb0da30c2c82c836311b11b2e006921106f6502442d88590faa1fc41e98cdb05e620d48dc88d68d331bfcbad46478d225eba0f0c08703aa03d4ba741dd8d2e07849c2914d134207746f941e183c22044b6244cd8f9e3ce20a6c14d1ff90f5e3569512854f225415343d58d322622174c8eb0f7e60f440d414d829a277a11ac36304f6174cbf54233a5020f5c65540a98de2132c2c9844f0cde03ac0548a11134e0f5470241eb801a1f2c3f88831069a49843d5926b016f21841e940818b2619b40868c0f08a206d437893851256269c4d089ab046a08cc4ed89f12272256c49887110c96191c0f58283099a1a5404082e9016d1b2600687ed082a5dbc27f974a8d3f0034c0d41538996113c8f98f6502a519763f090b68cab003444894250e36236c3f0836b13e650c22e9c8632da203fc943456984621b3a2a0c3f5047914ce1fb81f08a030be4b0b80a0895312a41f297ce89531f3c27088d50f5d129651d952910ce120634184e1013e5fc4331447f8cfe1a9c43388610cbe1e8c096445390da10e60069238868f0d1c67080a8880b139c49243d78e0a5ed21e6c68324190ed61718146869b1f2cbc842e1acae2164431840d0b9e2374a8c96730396072433f865f080a397c3ea945e85975a2440d422ba6ce103a0fbca09081d068635386e482271f4446640b98d6617f205bc8910b9e235c1ff87e107ae214c3ca40b58ffe5092056d7470405008e1f281d0804300340979650803f03cc0b040178cba3a9a006c00d003e005c53486371141005e006978b001a114c34a935d003e02d400b83ab11420e9487d863d0c6221ac9338021255607dc330972b08420ed2010c00d003e2284229869526ba0e9443288a9095e1e2425a8017075618f4318926729062a0405b80ad08560e040108e9d00465df47e24023801a114c5408a470d2e2922010c00d19a2007c1d2886510d602b401180172b821cec478835326025d2419f401f801a007c8a894830871007e00f800d228a29f200fc01f001a18c4115401f8596003400f84390341007e165800d003e005c0898a8108a61a5434b822b05c202e4480802102710d0e1648fc081732a0400684530d2e1a5444580b9016e29145268a492b82522c9fa880d095e12d43c38a53223a292c4a18a4285c32a0400684530d2e1a5416580b5015a0984010c00d2906222c05c80b7002e008453f95c129164fd4342880d0f0e150414e41138596003400f80170c6e22ac089886504ae04e41d342cb801a18f4115d0d9001906868a894608227003445588650e864544a30800d074e044c4658687079904fe0bc8fca825b1a9c46b4073908621349d240638b222722030c2930681017e3ec8689151d0036a2b800d0ea10176a8e8f65081d0036a2b813f14d205dc53b813f0c5229f4534813f151a00343a28a8100c6017434b88b5025a120433480b9004629ec52b8a7f07ee1a0c53c805f074e21ac43288690e76235c2768353068632ac542909f1515017e53d86290c0a041c0d0932b00c226a43ae8a2305c201ca02ec13f0c0a29a40968481001a19a43a28a8100ba041c0d0805f14f6295c030932b0d06268453f8217a272473a031c13f0c521814534812d090200343348745150202e405a86950d7e1a0c02e81070342017c030c8b514f6295c53c977d0b220fdc74289c90f92298202fc6cb1396268c9958a7a80bb04fc3148a8d04561814534812d0902003433487451502018c030805f00ba06941d38231227a215447d41779ea20684b37413f94d204b4240874500c6017c02e81ad2d4a08c4083813f042e53f434a817715422974540977511ca2ab454981b522aa26dcb6241778e8a29a4096813f042e14cc540861314f504fea2b8a692d4a041c02e805f035a08c4096800d0cd21d14540813f154205dc554932b1346272c97286d1155a1574341856915322604561417794d204b409f8aa12d4a041c02e805f035a08c400686690e8a2a0403194fd0d2a1b344e589a3270a5dd4556413f94d25a94083805d00be06b4118812d0902003433487451502018c09f94fd0d2a1b344e589a314f616cc2c78847094a23ea09fc23100c6017453d8a7d265626a44d18a23139601cc9d586d0801b29a4006812d02ee0b2c3a8929328ba04fc3c5417780c201749b7800d10fa124400b8021059605dc14e42cb801a11a416587851b821f4c54788148597263405b80ad00c2017400b802107020ed49b78719151e0a62154c655075108e6099930d10d6601209fc785002e008440a80f187260a72039c22b114500363a2847f00e602b405a88ad04c2003405c806100ba008c00f8017004203c49668815119a04fc9b78719053a47a41c987dd11e2163423b94d703423d441d381cd10d61a7435f82db05923e8480190431ede411c8229233209504fe0108017259a02dc056823906660684364838081e31d1403980ad016a22b413080b900c2) (ReplayFast.packedGroup 6 0x36ca7f7cfef0cf21dbc6e54ff78ab23c7a7f9d91510613f8e23486331fc500ce37e82b300653fc631498609fdf1dbc6fd4fed9ae218346ba4fe9aade01247f3d7d90a513f96ac1833c9fc71d8cb9a871f10ce1bf408147218ec61c9c390847506f91fae48186fb0fd53f26af185289f8b3a143b18fc1ae720d6c4c595549f7f1bf45344fb38b0615c40604fb1a80a00fc2634faf8b2257fa6d9c6730cea36ca7d4c3fb022227225a6cb4d0c262cca7d3c67f11993e96014801d05393e862a788270b1229fc2144f9380320252711c25d1c45367645a8d9c9f1b165c3014f89a97a154c7b84f7784861a140e094128d6b167c35a42a18c5e09741504f758c6606a23a9c9130ea603027b8c5990d023dbe34e80f50cc93dae059918a9ecb23ec4364f5b8496109a36fc763106e1b7c489824b0dcd3d5e2d080449eab094c0fe4f2f90fa16644364f29836a4f12791c5750b120302790c44929090c5618a8df88b8317042604115803a045278fc4c50a32462a774c1351dd138a619d8e290679020e3eb808305220cfa36fc8cb0dbe20c278cd8850bce2f22783d80b0b8d3c0e46588329ce729cc2e54aef95de2bb43088cb095df182430b8aee8ff31fe44a4c48d0eb522b647f89490181101e20388ac83a703d40e94e1f916a39ca5a9cf031c3e18445a94f038c3218345a24ef38d5629ea778c7c9123d3ba6090802a99ab164413942498c72092447f8cd49dc719ec3368be09db718e440147158d161c5476cc6e50d5e23fa352c6a50cbe333ca8984e309ce54da76bc55b14953b36405880901813abe3e097169b3b22c46ce47318d1a1cc2727c5910222393c2d94eab975a19ec5f54ea99196171252bc5a114ad3a9e07a81389333185c4cc48f58b2e1a1c47a461d8c3a3aba47ad3d10c3a23d2751c24f024a0eac74290ad035d3a0e127812507563a1485681a49d031ee4bb04e7387ea1daa54cc133153253524e3c7d51ec122ae34488aa9007095c4e389969003200440180c09c0b0b9c7024e6f8b2a4a62714c049053d08ce3f887cb04660f4a39ac7690e69386e20688952832386ca8046dd86fe450a0a4c3f70291128698587f1094248d436e930e9c370f9c9994131836a16540984e05899616540da8e830c9509263578248826304c49e0423591261acc46d4233846a08ca6f9c3273059377684088d899e327544f5941c99b722443bc4cd5b08e030253dca7b11ad33260da90a8991715849da4c638b960aa42ce859b05220a2c0154c4b8d760302559d44b1565303e2ec89868a07108453b44f7800e05e400bc0171d5613dc2818ea895672acc46d4be38d5e2f7e40688dc96871abc46d470d91261aec38640ad815a0802597d6370f3a61da561c8db2cfe236255fd6e72e620752559c21b2dcd2ac627f91a8955b06e49a24aa989c24eea553d71f1301133627084cc954319ac88d4a9d80a24aa254cc1332d9d2a4e4fc83a6951b02f44064a8b8c360ea2410c37f1041264e2069535132605c664d81709327103421495351516090c4c988ed11b12a2e20684292a6a090c476892525722374430854d19b6616a410c91311da2082492c40d2cb6595a0bbc40d02ee2494544c8930fd92a1636c8e5f0cbd249620683890d3e1cfca7583a5267260b4b378f51064e0afc1368359048e096408c81ef00560c14274892495072194862485584be0302170c6a705c11c56345885481870a0c38a400d801a030a540c00d2a3d29fe006956894fb0034bb7409b801a026a03fc00d00fd002600680088ef300343bc4a7b801a438a081c00d020529e600690cc8f2700343c94a73801a29ca53bc00d203929a60068cf094c300347f44a5f801a3c1a492c00d1249262e006898a938f00344e34941801a2502491c00d12451fb600687ec869f00341a744b7801a12da29cc00d0a71098e006826285b3003416c4551801a154252ec00d286129660068cc894af003497845f7801a17da0c6c00d03192956006912c86af00341ab4171801a05c2529c00d232d293600697a0801700340054a4b801a5cb2524c00d3101291e006987e86fb00341be4241801a0902522c00d2ee1290e0069128947f0034b5644ff801a13fa51ec00d2ed11b5e00686d694730034b024a35801a5c7250fc00d2f7923b600688ec942f0034ba14a11801a594a505c00d2dc9282600696648fd700343f54409801a10224fcc00d2c890bee00682fa93e70034b0c49e9801a58d2122c00d048926de006972e8adb00342b6499f801a572a4cac00d2cc526260069682930700346ee4473801a11ca4bfc00d280d25d60069416920f00344834115801a045249dc00d26ed24de0069350926b00349be4933801a2f8a1bac00d06e924a600692d8924f0034874491d801a49aa48dc00d24592456006921e922700348954903801a4322480c00d2195030600680c091ff0034852402b801a00aa47dc00d213923c600690a091cb1f5c5ab48adab525c241de48ab8fba2a3a450c6a71475215600692248a231df42768603004e057a202c00d0faa1fc42708471080a09ec46f82f306ea450c492427b8faa1fc4270847108fa09ec430836307a508fe00686850fe21f2c984885910b628cc1e988d70f565da432d837f04a6600411f81ff0a2220d2202c00d017e02cc05e840490a7113c4b7482d8dde221c55f4815afda))) (q (ReplayFast.packedGroup 6 0x161c51e87510d5e58cc47f4fe3891e225c7f14fe58a9a153c46b4fe3b10e571c30186292df53f168e88a4f23e13e162c3848f23a21aac8f88623247e17ea7b1c8851a5d3d764428d349eb71dbc6ac4eb1891e4b2437b952b1d5503ce0d780f303590dc635783709d07187c55c4c1388d2370252ac86b10ca511c7b149c38c66171c31989c314d1208e4118a3d209525de4418d4e929b182469641c983921994331886b209919960e4866490471f5c3b1837511da20ca3fccfc5023d1c8642f81e287b7224c060928f0d7a17f20adc8631489047e1ed815b023e4a7c3ea9104886b02bc20a8243086a10a411387208dbf326c609415b8ff20f6c0ad86de8e9305c4074c58904b20dfc03680e882b721f43b187d32ef611a40ad888d2dba3f8c43488611b82187c51e8a4511b25bbc91b89772de11c8641188dc8dbf1a7c3a483db018a422a1edc76307b61f4cb6e86df0e410c7618e872f12833e147ae8eb11ff51c863b183db0fa65b744468a3d0e421094213824312251c8639083db0ff2227489787630fa65b743a9888d147a05c443d90cd151e0e941d38a550fda10942138693221e0a5c09c80bb10c629fc807802712991c863b183db0fa65b7439047538fa615ecc038465121248648d686fb09e50f6e3a983db0b0a1d8ca8989410d5e1ab46d1c913106d0f6e1ed869f0e91304e0b880af04a6267a1edc69f0ff21d4c03c8da310e21d8c741824f2126304c7ad8dd31fde23144b2842708560ffc20a837f12265b7421a81b11fca0f6a7adc7630faa1a4490c96dd119a0dfc42c8a7c923f211c44196bd123e344a6d1c8b5116247046d14315ab6e0c5242ac26d15151b7e2c28f5b1196298441183771226215435786de9eb716143b1883906fe244c51e8f5a8ea71d4c84590c921a6219489ac7ed3142105436b899ea1931d8c711872111965b7248fd5ff1a9d23d644188f48ea71d4c206982d06ee432484547538ff2424c45a8753123d1c8681684130e411d4e3fc889d0ec61f542bd92192dba0dfc0b887530c7e403cafa8ff28ea71d8c3ea857b23aa5b74390c753082a40b208fc7d30d1e5dec234872110ce047c1be5133960a185c68f50cd90d20e2c1c68a6f92fe29ba609c76f1825424e3ba876f1b3532e6314942c8a171df428584c29763244c212415b8ec61f4cbbd973508d2056c37e8dc1009a3ba414c4b7597622dd41fb8c3897630ff41fa8bb08f3f1e7c65c4fc79a8e184c691491f9ba6424c48f90cc969b3f1c5a64cc98b26332252ac26114a925362ba95370cce43444a6899ea25f1a7c3b783c7191144b61f1822502820e9a895ccfd0c1a33e2894c13308aa44861d3911b88d611644fc5117a22e0fd41f98c04a22f306c1fc8c7aa223225c247861f0b2e23a455751058d3e41ec3a447f98d3e1fe23cbc797196a19e465450fda1fa343c33c8d1ea1ff35243398d24a1fb19d43398d088d6b1ad42cf926f2a490b1e163831ea1d3009c2d0928aa1c721ac1c6928aa1b70e941d5812f13f117de2fb83a69d4708b411485fa96af0a3c481802103791fe63b1889116ae1fdc8b28415118e104c7918837122612343fc97c330653a0e993824f1d063a8c21386291bd542de85b86770cfa343a832d0651a3e19dc5cb46a984961aa286bc3cb15fd1ef63de8c270f7230aa3dec7bd0f8e3542864c38921f64be41f44fe5a1923f941739092a1a70e941d3843128fd2f2e30b8bca97ef58445fb50cd8d3e1dd45cf50cb88263c8c41b8913306e1fe2545c38b151521562c2921d21ea2152864c69f0eea33fa48fc87121920b5c16e891ea1931a7c3ba8d10a1830ff41fb8c068da73c0c21286d3107142de5ca8675173942b6af48beea153123435f50a58c66495a850d0a11a1219f45cb50a18cf619e45ca4eab912e0aaa5d6cbad1d5637e284ec62d2631424e34f8775184d09d612e8274a1171a7c8454fb1a9ce3ec2845c77514e93f9634f87751aa1368e45a88b11b4523d64428d308d471a8c47a499386f6264a6dbcfe50675304e6db8c12a113035c19e50879ee24b82841c7dd2545420635383e311b541fe64683c9161941ee3478207a28e049c1278203040e07f283ccee9074d41de3ec89cea0e722443f65071985a0fd4682506f8b46240a6d4c8b5116236a2835c3ff0fd914764ce851d2e9d3ea633d8fa8a0d334743378d0883f31ef40fc4e4f87f6393a833c67f0d39419633d95dea0a70ff41fc8b7ea097090c985504394b21d62820c259133d40b62128427048e244a811c8851106331222fc45f28f537eebc9921b1b97201427547fdab8a04e2124c2490d5a29ea20ec41d0ffa513264ec62d1005304e60983f507fa327403c8b8a9b6736cc6e586791bf536de1fc83f307f630e403c8b74932326446ff86751b6d26463398990a03f1f34b21501da93a16c480dc6791b891b9621386e5123a1baa80cc0f5222d01863ed80609d531c8c39388671d51297e3ed8a5ea02302ec057838080672184434886710f6014c0798161017608a40194fe79fce1302807c63f1459402e0738380a01302c405f858c9ce74e2c89f858c93171bd47a746a98d521b9a390c01908ea1c843b1973510f61c7c43388611ce51b4e4c5842a845f1b4c370822e823f047cc025003860a0d64aad4fff8ec625fc1be871e9fe73fcc78f4ff98fe651427f7cfef0ede) (q (ReplayFast.packedGroup 6 0xeaa18dccff18362eac18d520b90d2111a381c8690e021c0c83c5205af8e51f446d520386de0a0c0a651ff85ce314a8fdc67b0cda2fa28fbc87f0ec2608c8b7886b074947d6b63881e9bd337a46bd91cf1be947ce46a9822a3df03942c650df874a0e9c02690dea3db123c44b90e30bfe0e941d385a328fd47aeb7f86d6a3cf0d7c40646eb91221c6c7f787ed0dae1baa8f0d3fd27ca0d7434f871b082a637411451dd818a383c2c88f8502ee36aa7c2c67b116a0fdc4e44f738f6a4a8c63a4ba997520eaa771c69511ad38e60868def8eca36be3778f728e6f4b9c0dc87e30e6d2ee6342898c95673e1471c462b8b3a2aca1e0c8c30c5636bc5dc419f88c645841e08185215e067a5e6cee31bde19c45e642d185a2471288ac8850c1a4712834d11520d1476e60f86731849470e5ce86711a71461e2248904a1eb599cb1e491f923e471278cccf719fa33fc3a28cf49c6757c46904e2f8f721eec6884bd197a219cc33d8bee9b9b18141284db59b6a19e43398dcc834319fc0d040b98b3e224c05c4df98e1e21442da434b8fae3cfa106c5610f82103c4c0951d103e5f541a5820d230d2a7e54f846f1c660a5400644cfa70a52740838449099d243e3418e74920b18842cb89048ff31dfc3fc462b8f763c620cfc5790d1218ac371890f033e1a9c87a852884a309443458125258e476c0fe49479bf25c343368e2e86a34abc8e18bf506a2251a8edc03f29014766b9d82a908ea27ca6b1ce2f0ce22faa661c6751ac532c66618cb10c1a32d2649cc930ce632628c8c29328ce0e9422d846d13f1442637888b113ae28347fe83832ac143d688484be869f0a2c1a74395872a0bd41f796030a551b0e1f0890308e5033e067919105161b0a876c97f029d0f0634381852632458423185792546166c1b490f50dd60f04876852895a31e14c034acf95a218345675183852611a48c151d387962c2a8dcc45523713ac6237925688c31dfc758445588aa118450451cb88c227e28e0d4f92f9220d28dcd2fd02662a7422a51b5983e4e1461151b39106110a8d8c74515f936d66da86751bf91c2638492fea1031a2c84051ab8fc6103a625c86521c6121c4fc4a118d7a312a4c3d13b14211cde4c38736955b1bd45565183a81a14e40a7886901390bbe43582eea103224c8c143718b0a0dc2354c67f0d511b763ea86dc9de7224c77947458c261d12550c60d154111ce1f08472a0a721948404c138f0a304a755c77f1d5537b61fa905282ef59740bb4023844a008a166c7bf059937ae4498dec99d322c42984ce58d0633a25e7c38719c9117e0138bce87c31bec22f40d390e2034a108c3e104210ebe1d78dea8633166c18c43e787ca0f9a27dc66b09f5271645a89c4939b184c4e6483b8cee4d4a216c7c708590b4641d82d0888719cc221505f8696417a8d3c7b72b19429e136979c90af1eec42b493990fa24e2200c8b1080119be33796749cdb1f44a554a398c4a28e261dc6791829282650490da976739b43df87b71aa12ea6027926696df2dbc1fb90a696df2ea41fa8b6e962b2c541fe83f517652dde1fb8b6a962b30ec1fb8b7686931bc42c8976306912c4e58986090c2e2c52589cb130c2235c28a6c68322993e267b884ed017a05047c4508190d64204be64477809e11da7b2c8911ec9260e2358459281a21fc88d89f30b7e260a8d2c80914f9468e8c88aa4a343352c3398d26a33f36a48e24f6594b23d925e8cdfd0cee2f425f0c66b0cee2f828ced19d0cf619b45cd519d9a3a19c45cb519b9a4219cc6a2519996d619dc61242ef87163ba417789f8a32f1814375803698bb57dc3398c5c9bf35c346fc514d9122123c2cf914ca32b078c45a8843109a22c45d98d7913322c728c9c2372e2d42b6af490ad0cfa37328c8c46b08b23ba447d97e89573123c44b859711d22ae270ad2b70d7628f26d2c2570d165d3c07a81fe8ecf36943b38d9e986f049c34781fc96e72dcc5d783fd186d2dce1fa83f716e52ed69c28e1496f346445da83f516f146461fb83fd1879078e3bb81e2a31f22c41975181960a0f24642483f916a22c468141f3907e07ca053c24f014d406e380848908ae1694bff4f77851e2a2a7adc0af1eed1fe6755969b278d078e3fc8f5b03c646027c2c66d2035066631c8fc51f0a122cb7f84c503321aac37451858c721a2c128862b2e9e07f499c81a7131a00fa54cc62d15312976353871b284a202c52e433186624cd2478c86d087e28241d2443f805210fc47851838c463bca8c0c7f90d3e45ee1e58b0ca2f30e344bf51778b2e187c44b848f11d2438c1d3508b8f6a4a8ca6c4ffb82be009c276422984ba4ff4a7482290359078e34f908b1ff60bac0f187630dee21fc1d383a502320a3c481848911e2224443641e390fe1d8c0f15175851e0e92175c29705d53fee3bb87f91ff5078e0f1915f891227e28acd52110d9430612e862a97e32fc46f486171689422e3bb908a96d343045b483f516fd44ce89986130c322bfa4a6d159129a347a8acc6130c1a346a8aacd4b0c26349a8a7c6811509453635997b7263536be3388daea287184c63f4f858ae63e147e24bc1a2862f4433c8bc0a28719ec33e8db4a27f0db4212510582226242661c6130c12330a864d37908513d6e34f8f5aa1171fe4825c69f201f0f1c6464ffb8d3e1dd46a94fef8ae6) (ReplayFast.packedGroup 6 0x42ec15188d8a4ff182c595527d9c9a395c70096b7187549e632b84af25c137be6238c7318a637bc63752778606448c40388d8a4df5b9c0ea822711b942b60e88225044e236a7e1c7c90f8637827c0c6b91f8513962728dcb900a1eaa5e0ce6d008e105a2c6c4c7091616325ddc7d1247a1ec43d6801d1b950f0643891c511462f045dd8a1b143a0f02704d60b274642b25e6cd8d1f0238245e6526d86ae1eb22b5c7cb0fe215ac240883510c25c2c655523b8fe215fc2b88e3f195621841e9983f11ad38fe9b8912301761afc91a456b890215ac91d4bb5b1222ed26f8cdf11dd137668788dd89c13228c9d18a1b13ae4cb471f866d1c1149ae67b860919f13fb6ae98cfc9b132e7c69d8d73a39e34ba6b3cfed0c12184c6c04767896a12bc88e45bb916622d442192131ae61d9c6b385bb1b111d9ea6e8766a4cf183458052638b321a040998f6ea4c31f2c3f8834d10625c2c014856aa4bf1a0430f8e7484671fc44498e31046512063f882338466235a23fc6a708fe228424095e09b2f365c3398d7a9aeb19e46ba50ab8f9e42aa4b8d57712e137566368c448e9f37543a78c72a4b7525c2bc87de8907120c06050e390ca123c871506fa2360aa26f3c4591dd12fc65f88de69da31d0c6b64eb7a0de31e43df8c6e82e705cc7688eb6a4ab1a349064e51826a39425aed3450ebe2d728e5d63929d111d623a91caa49b36841738c6e9c5b38440318e2ca3ff383c8ff8d7ca497218c4308446a41721ac905524990d20e9a919c0e10b1911ee919923f1cc5080e382847b23b1068e01f81a30405490e3d38308a483380470885611b7148fe3df87c51bc148f6c3d833aa3f747ec6fb867117a948ee4308c4c9f5f383c6ef8faf1c550d963e7928906ca1eaa814c669241a2ef2110c2210d39282e03387cd1416084a7dec3a710d22194435887f0b8e40a44658fbd042548e63da92a318812cce4398875166548de0ec88fca4671f043df8dd69ca323ec8d1421d9ca21f043e28b58832708740c9522d871227e423d9214a45721cc9bf4c4d8f9631343d55227804e1a04274869ca44b5bec91883eaa447296c2098415243f28f41ebc8ff07ad3a5e7fe936d1cc92d8e74b89c892df534c4b74b27962a2d8c5ae81f1164d3db653e8fe509ae14a25a2c7ed14fa44b45a24b5f8fbe1cb25a2c6b71ed925be5a28b5f167225bc5ac4d57968e2d5459d8b5b16c22cac4a18b668f67355c9ca8c28828b1c140148a7d0f66201427281448f671de43f68a7d22461eca5a9cb531b1d37c62748f708f67201427287b29b1f363c5e147a3912620146f8407f90fe1accc3b807f310e13a43d189f925fd487645988b51b21485643491d913f1484e45988b51b15363e45988b51b1d47767fe8c0123ba38aa8f9d1f318f20ff460151f39cd25bb47314bad975a3e026ecd6ed21e63764996844f1c1137967088e471bca398a8ecc4df251139fe5b9936d16e9399e7338e588f671c143d94e679c0237447268def1ca537565b08e0b0c2a394a636ce7f16cd1d3e5fe8b611c1639041fe874e988b37847318e671b5e38425e8c44f1c212eb65d693a317a1310662287c30f821efc6204c45988a31b43e48dd4988b1f143e38c44a38f300c7088e471b5a2d9c4b18e58a0df1f0c3e38e62a05f163425e502b8b2230ea6ddc6110c3236ea7e2c86910ca201446b85530f653e362a988d69dfb3c5c5bc8b1525ce2dd2638c3a507564a4c625861f24cd313e83082c320e9310e6388c4f1b5e310a0fac7d103e91a8626f921a843308643508bb69dcf3bf47734f81a0924712777ceef05aa0b248154bc397862de48e24197832e180a4a0ce7105922502777ceef057a3bfa0cbc1970bf1225e46a902f1f1918ee44b8a590ec1064e0c9863b02bd38ee1be886c89e338ec01384f09d3702fc059838082ff0ff403d967682e73a6c0bf81731f013eb643f92ff2d1e41ba7d5d1f10a9e3f1252bc6ff2b16295c01544fd89fa3eb47d551ad912e47cc301418d831a47622e2c5c511961c92019c6f7006545ce3ec8f60a1930494c245079849e0494800504fa02a3bac1584ed1aee63b42824cb1527462dca2f4d0750bd23caa7e0ca3d21913ef6027843720693eee7e08e848e575f743959792946b1584307964a89ef0dbc0da8fbc842314a468c84f7161d076e1c08413084d001e0038bc51ade311c6e382e7036a3eea09fc305061202c405d80bf146900e68d69172805f00bc0ed8038805f0b54164813f005d07d6212842b03ea084419c50459dd6108a81ac9f920f140a6b6785c8a04f038cb87436586ca0c0a454d7ad115140568e397fb0851400678784269edb138c3334f13809a43bc4368a730df60a72784c3fd22293bf616182c91e113b9e77382db1df93c0678082c305923c4a780cf0105b6412278bc8f5238926be4d781aa9def009c00e81389deb499c1d545b79436268c50e85b71ddb2dbc5094eeb816202ec1304ea1864e5b5a74fc26101760e020d6c1ad206a53a218bc2db05aa0b2481341db857a3bdc18b8ea080733bb477a8e9f1dca3bbc7758733007100be16a82c9202a3db481590292002076c0174f0f874e0ebc0d24f099e1e3c5c3c88f08a07b4694a12855730453bf681e904f20893b9e7738efc809f013c02883aaa41f1f64951516f817e02cc88093ee975745bc8e383a5287a)))) (q (q (ReplayFast.packedGroup 6 0x18c70549f5985e15947b78e0a92772f9c10c8693151e1f344288e2b1cae383c30392ca90a335845f38d5b0eda3a5a24fc211018e0e9c1d2804d020e127c32085c10e6f25345de88f518ea078c43888a31436288450e89a313da279c47586510b6e3bb478b8bc3274a62445ba8b1510a21cda328c1e30ca11e7637a87368ca322d445880731af117061d2828f10fe1be43e6809b151e4a641a986512486448c46e449f91ea084406383a7020e1a4c54787b50f9a078c6c6894d07822f0c4518b75162a286c51087e3134623acada91b484230e9406383a7018a45bc3a38211241e118c7d2878b0da6124c2be84c084230e9c1d280c50e8e031c8b78e7304223e943c584930b81084624f80c7018a45bc73983a7074a1d1c3d097cb024200e4026887f051e0df423488fb1e260d4c1089263301e5f6438c84c0842313bc1084747a3be61ba369d16f147a109474f8426893f031c062916f074e0e94026849f1f4a0a7491c82710da616643409263301e3cbc7c4879d0e8e109421388dd1dd624ea3a3c8d3225a1982369d7f907962c5c87a8ac715b62c047848b04893f031c062916f1ce60e943d083a70242013413f887f051e0df423488fb10da0d4c7b9837117be498cc0794bd2fb21c6446984c123be109a1b8c1e311ea2d4c1e58adb15f62c2c62f8b0886a71f34bc988d1084a409c21341d3851e29ba0cfc76d0ac9056e10189031e69031e43f81d3074a10c406386a70cfe056cb9f8e2321a5031e0e983a51f4a10c41d3887f018e16140cf90d321ce09749fe863914e6234c374419fae7e0dc4356891314c1031e0e980c721a609749fe93e50c720d4a063c1d30f160e9c1d2804d053a09c47d280c710fe0314343862d033e4c7c3a387df26de1b9424f825f0701074e1d383a5009a0a3c72886d31d4e04e40e980f92f991b4e08c825d27fa4f9431c8a6f06a706b42098415045f3a6cc6e41d3874e074c1d2828f1ca2017c083887f2f963bdc1a981890fa62a3c3c28585111a1b4cb6e8ff3147a08bc489418998ea27d46b0832f031234a25a8c0131ab527d647a81e307963ab48478aff1e8a2c0a1a9c6f90f9a2d4494c83531bf527be1418d0720660b9c6af42c78506357c3788d0705ce1e6481289ef13ea27644a982c71ff92b8e57186190c1a2b82571cae30c22315a7d0c2831f421c4a822cbe900f6371a7e1d3032781358e587828306de34a46b1814d176d067e316819e9f4353eca644747a3be1d1c8c54bdf828252ec5ef4e979ac2356c61ecc2f0acb0dbc3f1881b140227b42b28d06963b22d445883cb163906265d3818918e630fc62d8c61188e1bd49454189961e08641b78d0705ce06244d393fb1a6d06264a889f10642062461e4e3f8c0e3532710ce270c0e382a70ec2b52fba09dc6554a6f86fa29ba70bc7d30f0a5b743a94e138d06205a702c65111ad1e869b8937308264112285c87f111a0a3c14b9077096e1f4c9ed878523163e9cb6e863f147a28b43d0850b1bea02ec35c88dd1f42199a6fac8ed12263c0a3d0c7f116a1056e3538fa70f422f8c3ef81cd2a1609540ad97cc8f4337d435387a10f3a04b446e90b51bff10540e64df58cfe1a9c833881110c6105446d4de9897a130c2a4923298cf319c6344dcf9342368489c92c48ad71da4732411f84fe15ac08f4dc58ec6327c0f14dbb9bd237fa6c0c7c32b69358e464810d134e4a1c4ed8e96987b01ec6ed4c398432212470288871a6d2f8e05d80bd082a2f8a5f3cfc3188e1f0463c41b79c2e37d40db8be696a31f34bc9937126e6448c05888dd21a210a25a4c8b7118230e461e81f1186104c60988c6896472d447fe89d513d6358c58c8ae316464f045a44d639b76184462b8d812782384a5a8ce1d0c222d42098ce211b3238d472b8bf30262374208fcdd31b1a23d408f90491e2d2f865f08d6282cb5f1ca3e816497bf02ec05e841517bd319e7298d9918bf0dbc00944f79ac230bc118902709ee34640fbc1f7130113de7108d991c6a13dc5f94c59966237143e48c5918be42646334dc59b9e371484c8dbc96631f0c3e08c1c8e832d3c9b844e58fe221fc14786f92f262cc42728e3e801b0a3c14b8469001915ae240856b10c21d02598c56b247632ac5989370a5a338042278dd09307260c32b52cf90fe166415796211dd12c5e45988b5162d4b36aa287b92abd3386670932aa50f398c9269286a59748740328b62a5932ff47138e41239e394a962cbfb1c7a38948e78e4ca5772f545ee932b17e50d863f18360a54f5c9c5094f6fa5061f0c43a8a2913d6018c7138d870aca38aa0cfd0ab033d141e7b784ed0a0e02f40a08660a40321cc90051218c3e165c89085c89f7b4a9c7de4e059c0a369a958cda71b0e35bc6d08dad1b32250c6be52af80c636fa3a6ce271c16376c3a68e52a55b3894703932b1c992f465e88de0a55739847318e5d249a0622124c639049149369268e60a54b155446b4e0597fa389c7208ddb1c0a31ca94cc7b10f56201c9b84f719f1250fc7b8528f912a0ef4c5888da8efb1df435a47098b461c22930cd071aaa30bc6a193c11abd1c4e389936b0dde3992546c1eb090249844308caa82cb059446e80bb15194a2e3f18f4ea50f2d6c7038e251cc2182c7038e3d1cba4e149b28188a50b381c30a8e4c9db3181476c9196a50722d44588daaa503) (q (ReplayFast.packedGroup 6 0x1e2c114887f10d65e7c7398a7d018e0e8c24880df20ad08a6017887f007221ac432838d0716468c11490c10af2100c3c5822f07460a7454e8fa518ca01247f3422f87563bd45d4804700823f9a114c03910ca1fb42098415226a08a401c838b10d6468c4329135211e00e4829822f06a600bc6aa838b10d6468c43297f91ac20cbc6a18d63055b314c6238c7318ee096e3b48152845f00e4432913506a600e41c5886b2346414c017886507061f7c5f18a8f0fda19a41ff841304b608a69f28639045e08a212dc2ad04b50d4e01c838b10d600bc43f88652f3e1cec93b878b1f8a1fb453e8413082a1b5c2c3842b018e63741d18490818f0e34432886b10fe0eac54e8fa518ca4a72017c039071a0e2c43290cd12fe00bc14b89030fda104c20a80c700be41dc9168145016602447b64145901a1afc46b40c7818e051401c90cd04910c3ebec84bc849321446af40c7818e00e48668145005e0e8c13f838d071625fc124894d007243341c6838b12fe00bc13f83a310ca1fb40a280c704920ffc481838310d6056c1878b4500da0964800430fa19a31d447a838d071625fc13f83a304922ef40f189031b1a2f0c1e088a31dfa2dd458a8a2109921f8c37a89e72bba482a0adcbbd10e246540ad424998ea031432b8370818f031c0a28039219a3584017827f065e30bc683836f16a1031e01c8865005e1fb420a841311fe21ac1c6838b12fe2a9482981452b7a0f8c1d783ff0746433443f979f10d20e0c06388cb0e32092412d86051db2440c263425b83c623d46c68c7504b6230c1e040c7951e1c7c33480c70c0a4f9c156c871166e2c4c9ca93e2818f19a406393e704b721c46c6815b87962c9c56d939515f5031e334863909761b840c080c6828b00bcade829700720e8c43287ed214e0f8c1d7841508260e34481838b12fe433443f886b2f3e21a43e69299193e0514bc98a8f1ffe1324bec84e90fc22354334825b0d2603147de860509760ab427b818102b50ab647a82ad1b1e228c51088eb1b020f0c1e5840f15b90ab689b8c5884b756f447f825f04b610ac374910f0c0a0604063815b92822b5a063cb1712822b545628ac915a62b2c1fa81f0805f00e41c6838b12fe4334435886510d2031c39288cb0fb2056c0178bbd031208641d581071276141c77b8b4504b201b40d6860513e906362b0883a83130eac08383530c821cda017c15b00720e341c5897f10d21c8c3b187250fb21ed40638309219a1c2c43f886b10ca5e7c062818d0b8a5f2cc108ee917be181425d84a3096a1fb48b784470826203426481891dde099c0178421062e0c3a0c4cb1d216e3bf20adc039071a031c866905310d60e2c4bf8aa510d21c943ec88cb10ca0eac3f68107082609240c440c7871a0e2c434886510d621fc033846d1415027e23a8066807321fc1d38107018e0e9413f804d0072027c0ad9271102e384c3348741055a034c2188fa5053a16a413890ef195622046c684e504322e242858d5f0de243c42bd87d50e221c4c3b184492dba13ca285cdcf255913964a687bd0a150ab63ea84e51c2d056e04f83a7074a013413f80c7020e056c5de82ad297e0a741388cab1ba616dc10c92830b811b0e10c8bbd0d863ff44ee89df1352254c95d879d171a16cc2c88dbe8f3b314c8ff95b11b711b0e7078e651b5e377a2e0c0d3145e28544d489db255a1d343b4932c8b6f253447a8dd3177a142e0f185b6893f549c6fe411f9f4a2ef443f811e855b01349ed81d30d260464285415b874a0e9c026809f0242074c7d280c7018a1e8414e827119563e240ad82119aaa30bc6ad8d1924c24c0ca7d415b874a0e9c026809f0242074c7d280c7018a1e8414e827119563e2413f81e302b607cc0edcb23033f0f2c933415b818e0e9406287a1013e0e9c026812103a60a741388cab03c623d47d28f891b1a374c13f90491c12471204fc3a7074a013413f80c7020e08440ed815b01a6434ca5f829d2ff209c424f821900d23adc0cf82ad013e4a0c5308a292dda27ac95542ad81a648746a68a131c4227644d2932d2559067e24f8219009a0a7413897f90f1652fc7d2843104fe041c0cf809f25063adc03480d3142627644d291dd2559067e138810710fe16a4156819e893f013414e82710f1652fc7d2843104fe041c24f809f129a31ac47a97f90b8222e45d645c198d623d4bfc85b78ca22eb224fc271020e21fc2d48353055b43bc9069289269a144cbec850d11a258c425e415b83b608441d383a5009a09fc063810720ee0a3c3ec874102b60d4cacb819f006e3ee4530811918ce1b0c7ff8e210aca0ab20cfc8bb0432565c6c68b631c5a314c705819f1c1d0d4e47a894d03c621c46c688bb1146286c5108a1d134627b44f388eb06a647142db8eed16f22dd458a938531221e721a9ce43270a31420adc87f0df2056c1a995c483b708441d2827f018e0e9c0838bbd093e434c7d2878b2ff211dc2e08219256222d45a98605248e477c03681db08552d4e62080d31cce31146f7836f25de49042b092ae8b835fe44a688f518822ef44518a1b13ae170473f8b788b83247c45a8f18893f08440638bbd074e0e94026827f020e127c10c8be7127617044fa8fb914c2319c7108a6f8eda30f2530ce2b1cae181c70749f5a5062f9c4fa8e2b00c6383a4fad28317ce38b44fa876d1c4e) (ReplayFast.packedGroup 6 0x21fc3e88fa7129a003c017803910fe1f447d391912ff2034c0f2906519a223d44518a1b062a031c4a281490bc62e52063c8b5018d0c566908b970d8a349a0f2c00f005e00e443f87d11f4e4644bfc8cd11e3100e6017800f00720d4c8c881e505223552169cd291c7e34da148c0d303b222ec5d3921d07ee34dc6a18d4d1ac2473c3df90be83b3487406988bb176e36446c38da11b3235f46d686970c0e1efc0ee92cb11fa076401e41e5805e00e44a6800f005e00e41a991912ff20794169887f0fa2233434988f511760c54aae89a30782100c2d985b1020e11241d383ab10ca0a443f6921513f2104c20a8ab509be15b429443c193721b141e0431591ea0c54aae44038b2616445eb43c19a9635048e78d34862b22ec5cb89b90d8a36ea169c87f0fa2233434988f511760c5469088a314360b4c1d7c3f7173d0b4e4ae89a3176a041c1d383ab0706219414887ed05a648521a9c039005e003c1c980b70d25079601c802f1ace21c445d800f03ca0d4c8498cff19ee33ec67e8cf91726341445987bf03ba44521b8c5931afd0d4e1498f3483cb00bc01c800f0fa221fc3964039805e003c43f90ab0072079404f822f061335546948d5b174e358468c908f05df38e458742298ed2113c29a41e5807221fc00787d1119a19a4855802f11ea027c3c597f903ca08a4117908f058f052445a91c505520ab61fb8b94845f18e411742a9916a1d0c8e283f7172d08be12e93fd27ca104c20a84ff11fe1ab4374422983ca22d404f887f2156031e5cf83f7018d079604f88f510fe1f4446686692156079467b8cf91a0233d40a4885283cb35dc9098d8b1b06366c6b58baf1b3e164c4cc8609213e4e9458d81e504ba18e481041498f8a1efc68b40c79a9e34bc6908d53213e344201cc87f001e42ac14986f917760bdc149806722f20a4c1d2402f801e1f4443f931f005e05241c180c5119a420cc078669013e00e490e815b08f635546b08d0710e635340c68d371ab62e9c2ca83f71fd500e600780c510fe00bc3e8980f013e5fe4466866921064c7c43888f5018e00e20a4c00f02921664913809d813a0e940c4c28b20690526007802f10fe1f4498f8189243a355443980c5013e420c6b0923f1a0e35340c68d3702922e9a0c6cbe916962cfc0c68dc68313003c017887f0fa24c7c43888f500720314466809f210619a4bfc80c78786055c0c4811f018e286c0cf88a2823f2e945cc811f1729062645a8b3d1a7a2e6c6a085331a19055e67d8d0519f233d408fc5611541031e4dc86c50bc6473c3e28dbc815318445ec403991ea003c017887f0fa24c7c5f09213018a420c0f9809f2ff200e44518a1b1372362467f409f89421fc4022c413082a3c8c98740399b922fac7248d930a66392a017c293013e0e92007c03910d60e0c1c5838d005e08a400780a9018e0114069811f1aaa056c0ab8c2e82b734dc4438d5a82af10646c68d5f0de227ec47389bb13aa53ec9648da6808b1a0c6728e13139e1a74015878b0a2a5f642878044823f23d401c8229001e00bc05480c710fe21ac432838d117606243f683af03b6056c30281570506139408383ab023e06aa0adc8bb1b1a078c47a887102b61ef44518f17143628645b78b1522120d242c98c5482b7078c47a815a83b722ec18a8b731b1a078c3de91c4831300e40178229001e02a447a80c7006e037c1a981e302b70a0c3e38bcc81bf0f2c58340c790ca031493882ef0da6339405880af01bd02a61c5886910fe1cec1b2920d24aa48b43c597d90a1a144c022c4bd098201ac31f400f845200bc43f803910d62194bcf80a9018e01140ad800f0fda0884209878b0312415c8b3849083135fe406992832c1a3d4c10c827f1aaa37648f9400f87160c247a9887f10d621941c681630c7e00dc5878d55185e3e8414189dd13521d343b486c3020e27bc7d28c65001d056e01c838b018e0114184802f01523d4c43f886b10ca5e7c1c689390d021a742648d55058e30ba098c2ad18c1031e0548229018e00bc01c83831aaa04c4439921d2c1a357c3788c391a3234dc6a184cb0d2e39ba054c229005e21fc01c886b10ca5e7c1c688f5015201140ed815b0fda08843c5818907463e946328f0f08424dba110c7ed082a28cc8208a7c82b708a401c887f10d62194bcf802f11ea02a402281db070618fc01b87ed07fe10540ad8a3314fa244c4cf80dd1e01076e0f1838d10ca21ac06289390d02603c88d82a90d3a1f7c92b8f8909c618143f6841507c6267ca5e82310d2a0f0c85b913c808b08a40178039071a0e2c434886510d621fc39d892104421e2cbfc97d909d200ac0a2804500d639cc02784c0808b18fc01b8de90a32627c022938b0bd105161c5886512721a046f8906e815323d4114802f10fe00e44358865071a031c0ed88bb045e1fb420a80a90c0a0c540ab828309ca041c1d589af023f3e9463240a9805e08a406381db10fe2d7c45d81e31b1a23d40a2811f0756041c272828318863c646118c1f183a02a4610422f83c623d401b8145045e0f0c1e58c1f0e8a2b720edc0c703c608a401780c506e207cc571828303b50dc606280c711ea08a40178145045e0d4e1e58ada845f078c6c68dd311ea0a0c82483c3079659b478b414583c636346e98b7317c2471206fd16f0289031e01c838b10ca49dc7e2802f0e76))) (q (ReplayFast.packedGroup 6 0x142c902871b05fa4a04006887f0dee017c3bf82eb09a213947bb84ef01321ff440585cf05620cbc357945b161e0304694825f0852637400384971d6a182c0bd8e7117b9001e0038d19002e05b427e45078d4e177412f875089e7003c285800d09e6141ca128695233a14d617e8c6b1b1a078c006853516e62dbc58a85a9211e152a2d4c871108e22148e48cf911f22e622a5c87111461e6c50d8a1913460d2462a8ae111922dc229fcb9507fa0fdc618453585fa31ac6c681e3001a14668478513a38a14361e588851601142e31c91e08a0f0bf4279800f1fde1c6c00687e1233a141c5b98b6f162a2de4b90907311aa1b5c51e86e904aa18143ae8c1c8a0f1f846358d8d03c63fbc38d907311aa1b5c95a917b08560db427144f783c621c45e98bf917b60d245ff44f3801e003444887ed09cb13443bf86f71fde1c6c44888d50dae1b9c37492b511963ddc38f97fb092e516a271c871276113463bf86f7112221fc46c8759082645c452a83a485fb0034007889110fe1bfc3ff80b511b21a54116841300c240a40548a3d0d7e11f417e84d10c7e00dca3e84e327ae132407f98333046332c253876309ca35847808503030e2cec5a38b5b1656607422796cc89cb3104780836d0a06061cc0e84e923ea13942b08b1107ea2b72274cf5d16522ce43a18b5889cb47d42b08b2515ba0a0cbdd44e386064dc454544d191221ffc46c86ff00da0964c1b81ad1996128c3b042fdaf26298c3bf97dd251902a63ff86ff0151018644887ff11b202d437f887f0e361b5c35380610052122480a94fe833f1a5c4e240618dfe22446f1927705fa5fcc01285a8801b003c006942722ca1fdc11680c508261e04791883712262eac381848d29fd00360cf806125060864007959703ca00340638d552c3a127e6b08c2f1abe0e8e378877306a70a0c91541e5805e003a0cfc00f1122067c8b287f70f0210542098f23106e244c381848d23ed067e007802f00c203140068891018e05143f088d711b210548b786be828b051463581e303ca0e8c1e1819f06a50e8e442961b1eba47246108d332e4219ac173840086a721c49918a1b063646643cd8be48637178c70f8b6a83cb341418d8d02828b31ac0f18b731b3a2f846a291151a5d031e4488939301e260c93187df026a13744fc92ce801b21fc3bf82eb08d2590cb6a88cb001a0a3c09083a31ec90186007802f11221bfc3ff901f11ae236420a80610d7e02a62468553123253fa030c1451e5d00be343862d0dd5003e007802f0152031c1c987d706f619a403084910fc21fec53c81e506a600dc6aa84d12432357c69487631d02269c24f44d19a5234dc6ad8d5f1a32113c2c8876917d9127e69b8ba727f62c3a0f2c00f018e0e4c1bd84910ff629e43f080610cd21f5c054802f11ea078c1a98037093e228c50d8a211372079470991d31d0234ec6a28d73173d079647a81e31146288425081e51c5e3a0445a8d45173e0fdc22141e583ca3482250c1e31aa234946a487451a29127e1bd84910ff629e41e04491808a5552030c37b0fae0a4c446878500c2148c3934353801e031c2a58353061344d44689554852306d42ca8856818f02a400780c7061212846948d371ab635346b08d5512860a446688d188613031c054800f115608bc8c88308818f02a4007887f018e124433490dd1779124606380a9129a127c007802f0152031c24888b50942078c47a887109a22ecc78b88a307ee286c50c8b9f06922e62268c8f511460c5618a8a1a893f00bc05480c71a4a1344309849e89a300bc063800f0152124425081e311ea21c44518a1b1766178c5d1449183c623d44388d67232233dc6818f190fba273c1b88cff2212576c68040c78152003c45590a1001e00bc054822f092222ac0f188f50942423c16380c6894346440074491915642840f188f519ee33e45c98afb0b22266223ac591088f181c61d40cf9b4e361c6d58da11b3235f46b785910c0e1da461d40a9805e003c8c180a9019e0e4c9388681018a0d4c6aa87e112e2341c69b8d5b174e357c68c8d4326c63d3a067c02f01524a0c0079183259a033c06290831aaa21cc69b8d071a9a2e9c6b08b0f1a32183c1fb9192819f033c00741f3856a53d4c0f40a9801e460c017887111ea078c0629083019e07cc1c987d70a7e0dec3348d8d06a61f841e0844723a638bc7408a21142a4c8c1fb80a8888f354469d8d11173e353c6978e2f13150f061e58afa86a71f5c43f930f008a162498590d111b907ce007802f2306033c84190b7018a07cc169c3cb24ce0f0a054cacf0c3202a20f9c8f5018a420ca6c82d303e622d40f18f1726460fdc50d8a2117462e545d28ba113ae27b44758aac83e753640f188f510e2582c0f988a31436178c5cf42d3818a420c0f18d0319fa2e4c8958d011a0a33d457d87e3029308dc0fb40cf8c5a033c72880290716027201cc4cb25cd00be00787d1007200bc1c987f1008a0522114cd291ab608a468c42a9889e1f14aff93af0b22389a0f2cd090f8a0aa20a4c7f107a648d44309700805f21fc00787d100723e9c017814905a6079445a814902b621fc00787d100723e9c017806923225fe40698d551a5234dc6ad8ba71ac2164437783f70f7e3e1491590bd020e13420f2c87f001e1f4401c8fa7005e05248c88cd125610526017800f0072) (q (ReplayFast.packedGroup 6 0x1ae017800d000e003c8c18009259a01ac45e80c52106357c6b0818d07ee047c5f98bdd178a5c5456b418d976e361c6cc8d91163e35bc26584d280d7003400780070012460c966802f112201ac6aa80c52106357c68c88731ac2047c265812917e62f7451a8ad682534874b0e81b510e628a499f91390fc23b8c324411f831a38d2035c00d1a0d00be00781b7000e079408f81f5000e00340f2811f00d60a1c007802f1abe03ec448831b07ee04a45f4815317a90c6e6be8d9102a63682035c11f03ca001c03581f5825208bc3b98bf080d7047c0f2800d0832003c00388ab005e03ec186806b0252357c0fa8287915636e46df822f24fd07d6455841901f6034c858864d089e2f547948df680d742c4941975f176e36ac5488d911ade01ac6d0411f83ca003420c800f000e22ac01780fb216222440fa811f1abe0a1c1fb812917d20bf65ea82d382a62f12143cd7d1ade30546d041f5801e001c455802f03ca03ec00681b302521dcc7238c031c2239a46f081b501d506ce6d687731b41047e0078007005e22ac0f2800d08325d7c08f81291abe06cc61d8d28836722ac6dc8dc7178a2a5c1178081165504a6007800701f600346aa411f883242c4941975f1b5635f46c88d6f10ea30ec6d087db05264ba4267406b899621cc51496ed0c9a4f144f58287089606cc1a8400d801a04a44a6800f000e03ec17e806b19a25364094800d177a078c08f8f5d1b52228c8e28a1b143213dc1fb81f51b3d047e007800701f60bf40358cd129b2078c094800d023e3c641fb8b9f172e1d745ca411f977a078c08f827f094222c416942fd80d6001c007889110fe076e3e887ff03b63ce20faced11af5076e70288cc80d7003c00380fb025200340ed894d1b1a078c45d806b1eba07d44518a1b143213dc1fb8d0483eb01ac7ae8d8d03c622ec5d991c480d736340f1887100d60bf418d83f703ea2e8c5cc88851146442450d431b91760c6c67e434987962b1a18dc8c119ee33ec67c81dd17250bf646088bb10e2351469d8b9f1a420774697406b9b1a078c45d806b2f761efc13f82d3a806055a035cbb300d5076e0948007001e224437f87d10ffe1eb4bee8761091a235cc1f88d88253003c09481b79fde141a094c00d233a001c0068129045e423a094c007045e04a20abc871142647144d28847110a16cc68d4129800e22ac007802f1b1a03ec0f1800d0252055c7ae84e91146286c50c89a309ee06dc46483f71af5055e0f188ab02ae076c1fb82c7110a2e620fac403178e16545e441db9b1a078c455887103b622144518a1b14320cbc1a48cf683b735c43ae8d6482533634a6c81e30a3103ee3bf8f7c805f22ac448887f0dfe1f443ff80b51e723e9cb5f80ff0c02608a006c007001e460c01780092106003408c90b70012003414581450c0a09fc845802f025209fc00481e302ae076c1fb81f5174603ec5cc41f583c6586c9d18bee83b7078c0ed8d0301f633e20edc1e32c364e8c6ca4157875e33fa0a2d2571bce4b82094c1e3023e3d748cf411faf7601aa08cd80f0b32420c448887f13063dc47c481f506f22d12035c1e303b50036004908b2106031401790b703c600341e1815707ee047c5cd400d85a636340f185128013224437f87d10ffe3ce43d690e12fba332c3b084990946122492b8ee9030a1802003c00f000e509c8b287f70f0208b48654007801a003c44882fd000e002410c8069025201ac0698119006e051208cc1191aaa3584acb92830ee60a3e4e98a01051d051600682fd000e002410c9597001e2244094806b250605146af8d6100d208641d18c5316f6316c66a8ae4828b01a47038bfb1c4a2d6c08680628253001c00482fd001a04a46aa806902890a3e44887e1234a206c12c9506828b565c9418219093d04a60078891001a21fc37b877f00be21b421f96c88013001c006800f1122002483281450fda105408c91a500da0964a748605001a0bf4003800f112200240358c6b20ca051408c91a504b210ac1b687ed00da3c3c08388d50fc244b40f1828f0ca2125c5b78b790eba206c29f8a010d06268cacd8660823322443f68415306e235c35b8a3d00da096478794e9085604a408c8a592086128c8fb428f98d6078c5b981db9b3a3d8c8e24145801a001c01b82fd001e2244004806b18d6078c8ca828f0a322dcc286887111461e6c50d831b183501ae43f86f700be21b425b83a480bf0bac3bf915f0e410026003800d129a003417e80071176017c6358145001e22443f698371b1a42b40f19281051e076c00487e1234a125c036825916f25c84787842b020e0db440d8a01134646d2004c8910fda105446b86bf1d3612342a98ee7085653fc035918d23be21a4004449791221f848d2825908560db42718f5d2389076e7b181da851f078c58a91c5110a34ca0a2c2fd00be003400388bb001e22440a287e111ae1a5429a405f801e224417e92810dee1dfc175805f0fda60dca2d8489143e27e4147827c80bf003c175877f0dee2244003800d10fe3ddc3fe904f28b612245494007801e0bf40068fef0a16141c2798007065e017c158cd6102f71dcc6aa405f8a0e423c20c91fb2b2e08646b08d551a52017c5bd9203176d017e5878c3b021a16cc4d389db1ffa0a0c5328c61010230fa00bca970102371a003c00f1fde141c2798891215a) (ReplayFast.packedGroup 6 0x1efc80993a51f22286a027c017000e224c03f87ed082610542b68629023e1f64232819f009e519414b8a1f0df65a0421e84d723f201b425f407f800e005c08f81e524ca01fc3b197f9300e013c14981e31b1a471cacb876d0e9d01fe00381e5002e047c93280fb000e079400b811f24ca01fc08c81b880ff001c0f2801724ca047c02781b9226601fa08fc78d023d06e610e8d0682330f0408c81b90c260f0a0dcc349116a22ec1fb83cb160e2c243df962e823322ecb5e83152266228a07dd17b238d02e60dc8d4c80ff363445d807f23220f2c58481452c5d01fe3db91d2809f005c23280070df246440338203052e27e47d64017800e03ec03f80b903ca013c1638119238e005c15dc1b30ee6064e1778bfa82331c3424788930b3e1acc46d80b51fc6180c20a8ffa802f03ec05c800700fe123c0f2804f058e0ba408c889310fe487434990ad151e0ebc5af8d5f03260aec00b4193891e21fc5d48333313e109421587010b42064c8d643af891e224c3ff87d105be0d4462590d285fb11dcc4f83a885a71bfc3ff89192f89005e00b8be917aa0b4c5fd4017977a034c43f83f705de0bf450989d9268a0ebc6dc801716550ebe227856110762cea1a8c48f112621fc37f87ff016a60ec95b42fd85de38046e88e3516aa4b4493e81b5021a1bfc3ff82df0ffa3e1a177ce4d1c7a381c4b18b5a85d32edc6cc8d7d1ade368458f82370c2a25144e58980858f001c03f848f058e1d8cc1281e2858f03ec03f80b9000e013c163411990fe1ed4a6c8c41151e0464349404f83ca123c31494e30e1a39cc449887f0fda29f40368259306e12fc21580f3009e0de431d87ff16bd0b1e05c800703ca03ec0a442bb8c0a438c86f91ec850f2b3430c8bca82930f2c1e18b0723622bfa094c89311b6568c2fd84152b16057a05cc00700fe03148bb407f81f6001c3c597f903ca02e4094820500fe38446018b67021a375203fc00703ca03ec3c58129040a02e4bfc88931a0e08743599877023e236c3f0841500fe42e43028149174e34646aa82ef1a5105266ed8b6117fa0524729421d974e353469481b99a86258c587412981723584003889324be42b405c921d10fe165cbcf80fb08f60794b0697f90f16341c6ad8ba71a3235546a68d4307ee06d42b088730dde4bbc80282bb245502e600380fb2ff21e2c094820522f6001c07d878b2ff204a410281e5112606e4359811f11b6105410e8605017201fe95e815f004a006403f421d977a087478c88b5123e0fdc5d08b9f11060b1a10ec7c10f7e3442102c1e5112618a410287a30d7637ac7f288d70f5212f47ab84c4840b18a44498e7314fa01b412c84c7197211dc0d741b9800e03ec3c597f9025207943498a8f22661ed42dd8bbd123e05143e88f1903720fdc5d041e5a3e24744355862306d6105447f86e91472064c8f54129818a45ec449925f215a187c062865303ca04a40dc83cb161106e685b9363040a0f0c0dc83f717362e8c0fa8b9483734d8c6c68871142a0f2c4ed89f111d62c1c57e8b0b03722d72102cd0319f633f467a81f58fc6132c2b091a68253194c44987a30252187c062859710fe44847398135024223a42e184c718e2121c6324129951e1f4409441e58f821efc78d821d177e37246e1861903b706d480941298c3e03142cb889310fe2abcb268f070242446c7898c7081f7001c449802f033e1fe403580fb023e1a4c547898d0f6a04a40eccd611ab629bc6af41b79c1e377c63b88750ac25aea094c0071126067c3fc806b005e03ec08f8693151e1ed44c6812903c636a45bc8d591a9646cc693419f871645d2094c007005e224c03580fb023e1a4c547898d0f6a04a40a2c20507ea2dda094cd8d03c62ef443889d3145e28044df81290fda0ffc0cf81451739067e43889d3143628040f1819f0c26110ca1188490f65067e6848d252356348a0a2cd491a1e347c6648d388253340c67e8cf52356340208fc8930b3e1accc3b88db06d620346f58555307103ee449887f0f9a1be454786930b3e1acc97f88db07160e341f1807f12fe0a5c033406b90fe165c062861f157604d40908c4b1c7500be8e8841523e20dac31186ab112623fc37489011472064c2fe400f836a0f743c88a70801b30b43e48d1680132114441897724560a0c6144007801e001c1a58007001e21fc006802f00d60024094811901f6334408f83f717e62f745ea8c0317f630045e285910c0e1dcc61d4129801a00bc004806b000e003c43f80fb19a204649418d6100d204a46aa87730c9a34a42278d1882530764730411f9b0e36646be8da1036636ac23a8d6e823322440ed400980d600bc0068007001e21fc8c180090d02047c062811921ba09fc14581451abe18146aa819f176e36646d681b3163e35bc7fe8237154d047e00680072306003c00492cd250601ac340802f10fe046486e960d1abe35546b086f104fe1dcc915406b805e0034003800f00d6047c094819f87ee2e9a094c00f000e0034017806b023e03ec0698d55031a4b346b08773083206340cf921d2c3a224409487dd1a86285417487e111ae1a544e28ba6833f30047158e45033e395a094c419243a58740db81d905fa04a48be84cb033e37420ecca611f5d06de20c8e451c3238d46fb84471b8d063644887d10ffe3ce405a88d90aa660fa08fc0fb03b1))))) (q (q (q (ReplayFast.packedGroup 6 0x54343458257005e04c411794b10fa2051e3c58be3286a47a419a91bb05820d9c8df4131805e21fc09887632ff22a340f14131800e21fca8682570262161421a9513028b1ab44cf4131800e00bc54c813110fe54343da90810f160514092917a828b2acc34582572e9e07f401f822320f205cc4b74131800e21fca868257101e04c43e88be3286a021419a91bf0826487a098c02f101e396c003908111ea2a6443f950d0f6a04c445a9069028e0fd46138c1f183a05143a14147901e396c48f8dcd0a3105163028251189104c64078e5b210223d467b8cff19ea49ac3a1412984ae36949379812805f001c43f802f11221bdc3bf80cf80be23c201cc891284a5b4c46c8757045a42a2017d191019e00bc0038455007204646ac888320e231d40f18d8d1b6245548e24119911a4f6c3e98785219a5b744c3913b1bea074c04a8243023a06f201cc1e31b1a36c44078c7500720464614887107ea0dbc9778d470ac2344a08cc80f18ea078c6d88119184a30ac60e80fb1845046644181e307ea0dbc09484e308861f8c6a440399a0233ec67a8fed0072340a07dc6f503e9033e017800708aa21fc8c880cf0232003409880fb185a35641fa88b511061dbc2218d4a81f721fc0678119001a36c40a28c1d028a30a43bb87cd184a03ec61141458eee22d41fa836f09c61f84504979300522d3c1814131800e00bc22a919110fe033c08c800d1a4e36c460f81298eee22d443883f506de4bbc68485611a3d0036598800c823321fc0678db10252340443f80cf1b62051444987a319ee04640988d048233181430b861302322c62098c1310b2633ea0a2cdb11ace33dc1b88d0502631dbcad28a1b1442268c47585b10892019c3a097930fc2206c40c836f186a15846184129825230d46198613169104a63e487c31ad903ee30995a5143628844d188eb099e03ec207411994fa01b486440fb8e82051a067c785151900be0038a9920d2001c01780fb153221fca8687cd03c636343e987db0f6a033c08c8c2907ea146208cc1e3065e046408fc3cb15f904668bd908f0a324b9c1fa84cb184503ee0929184819f33d40178d0110fe54343e987cd065e33ec682926b007102e60678d6f1b4e35f46c88da11b56224c12d4081aaee485a00bce591cae0e8c6344009ae524aa2003c007002e0024035cc9b02e202bc8204009802e001c64d889310fe00242cf86b31c62509c46d81711c2610544468e990a22621a004c007002e326c00494270fee1af40b889130f025cca004c06b002e001c449817103ca22341bf85890106020405c934124321d8c0dc80fb050e2fdc0a28d8d1176002207dc3c11b1a22ec1fb91330f7a002600491c48173005c003817106fe1624041806b111a079444986930726374c08f80fb0432064c0988fa1050627544ef89eb12a6046405c8bc52782300205cc0b90f39046672290452d2103ee00b800702e20dfc2c48083111a01ac0f286930726374c6c688bb03c603ec14383c3172a247c5b7874516e503ee00b800702e20dfc2c4808303c601ac0f2888d0d260e4c08f8dd31b1a034c45d83f7123e284c5a6826515be2764a7d40838f961fc441a408190aa1b4203fc57b106901ae003925f002e001c64d806b284e1fdc35e89130f023c0c888406b802e001c449859710fe01ac932807f009e02041088597112613c432983c1069221c46e98d8d112642b41fb80830cee284c4ec83cb16122c1ca7d8ada8107343c69c8d4927723092040c17106fe187c449806b0b2e21fc1c984910106331cbab8c4b0516035c97f8709005610a4220889680ff027c240404f84f21b4200bc007009e123c0f2801724ca01fc31494e32b42034c38688930fda29f420a857d00da0964c1b91cd097e10ac07987630892119c22b836d09fe18ec4fc83a504fe1ffc6358d8d117602045bc8d532dda3572040c7e1051e531c5b9407f800e013c24781e5002e5684932914d00fe1d8cc1281e30576471a03fc007009e123c0f2801724ca453445d80ef2b421c3427a889310fe047c45a819f238e064c3df807f21c604a408c86bd1422357c07d821903b60e8c56f808080ff001c02781e5002e49948a6819f238e568408f81930f7e22d445d80ef0e1a13d443f860506a2357c03f821903b60e8c040cae518a63184532808083b708643df83a316f5067e08f88b5000e013c24781e5002e49948a688bb01de5684386889310fe067c93281e5226603bcad0870d10fe0d4403f8bb3028a47141e5884515b60d4c583419fa1c604a408c86bd142203ec869411f8782341a08cc48f11261ffc3e7869905be438452b40fb8fba13fc07d407f91261f7403f8a4506f203ee9a0808923ca1b42077c4132c6501fe44985df14224a5c9a0404f800e005c93281e5023e01fc31481f3009e5fe43c58893215a03bc6828d61174a35048aa81da81df1e2c06988bb112642b407d88b5023234a46ad8ba71aaa35346a183f70f7e06d407793af0b5a404a08cc8b50f16034c45d819f02322e7c5cd8b9d17421efc2c9861311061bbcad284432026286c1e78a0c823322d41fb82030c2638cc7e38d390f7e0462101c3f7202641840da82bd2f7634ea0cfc8b50f1622ec69087bf172e347469183f7023306d4377922b057a401207dc8bb112642b46838b9319ee33ec6808cff1fda22cc2c988832b4a) (q (ReplayFast.packedGroup 6 0x115400b8685151e1f3404081190f6a0f0487e917b11ea078c01b88a3144223ac28c83f5078630ac61491ab1839020644996370d661df2030c017000e00be35381d2802f001c00b9327024a093c1d5811f07165ca499891730539005e017800710fe005c4e3869122e6484490680610102067c15880d300ca1ca4acb921d1aaa341c075809f185e030c6b0409f80ca565c5b28e4515822af463b8e571cd262b42c983f505060dbc3b595fb139248ac97790b31402114422681090de6157c172881b11c227da040c0ef03a61c6c357813080c300bc003887f002e4844348920d138e565c8b997f90f1606e403080650102027c6af8d61243a030c61740ebab2e314c7088e0f01870fd41d1409fab2e076c61f4081aff2565c72e8c6f1cc215947314061800e21fc00b92110d2248347b089c703a62f8c35680612ece030440681bc80c3001c01780170d2245cc4e3878b0372095c57a887f2422074c34a8d551a521ab40ad8579232e3d8443288cf025214948dd84c11a8611e42498fa50752041c9c289a71342276c4d685db1c4e53ec62d4017802e030c1a5800700c2005c017809f2322030c8948891243a079404080ad1aaa052407587731bc103ae0a385932c56113c265877318da407407589a713e22fd41e895fe82931dcc73441478ee6391a056ce070ee63842040d191010258ac0a38d19112205240bd80ad02a649f44a281f31cd105ee7238b4b1c6a185401c414981a622445ad8e4d1c7a398473192850ac2164c26581f310de26e44f689d30d2a5b041e8865d2849051e06980ef11220204b158df71c0e49047008db91c22383c37884cb234e1f84a1288d90d2a10540a3870d091e284427f8253010a0524302817b0c8a19242c781b111d207ea0bdc6f1137626f44ec89f11ffa454c3cc4149899607cc9f8969313da0f443cc4147806e106443740c3800e00bc0308017013e464489480c30ec65fe41ad85890aea208a061cd291a320204b158d430b26355422780ad17da16c428b8e64815b00dc4498153315d027e0308149005e34640178061000e005c3e8929f2322027cbfc847b015a030c6aa844f1ab61f4494f875f13ba26a4a4e80371126033e3d186c8818700bc00380170fa202e694f8d28815b391c5a58e3d1c8237dc71a86151286251470c889303e502569588dad1ade2c7c6cc8d7d1b42224c7bd8039928a07ca00bc02f00c258ac0038095028e033c00b8c4718a6318463b8adf18de164c265844f187616c43b98769134231e463991391361005e0678147000e018404a802f10fe005c05680ef007102b6b2480b9015a05ec0db80c31bb61da46eb41b79c7a1da4720417b8ad63982056cd19015a350c061cd551f863e82056cb651bbe383c7308e45315a030a00bc0ad1122079400b8e6918da398c5e882831bc9005eb15921d02f60fd4069964902e6005c1d181b683cb35bc6d581b30635033e003802f028e0464124877f10fe224437b80ce83c327b44e98875107a383c8ff879483b736b46d385651b55051e0038061012a21fc0ed88cb028e046424082330fe21cec430863f0f561eb45a78303003600a417e84eb1ed616aa0a3c00700c202540178147029202b6069962b243a02b20a3c06103ca1d8c0178be7000e0254b15921d03c234646a68d29185e35842b08875028d07ce4e58a0100b9079664f94ef08b61d046fd41e1805e341a0edc00700c20254017962b243a21fc54793090f9a034c0ed80adaff202b46178d5507ea08a20edc061029305240544193a4825aec70841739c9a398c6eb8c6f0ac2051e1fa96ba815b35bc58f8d7d1b22368461f8f7b0185029699c80a502c50256099868f08aa05cc0568095015e07547aa4095812a4e5c0c94061800e01840a380ef0e363fbc12286af2a25051e003887f2a1a1f44a5887db0d16095c0a34061800e21fca8687b5153242043458257005e074c34a8d071a3234a46a18c2f1a6e423c1fa80611abe0b9c2658ce30daa26f44e0810713e225940fe87990362559a030c02f185e350c0038a991a52420443f950d0f9a1f2c0308d552ff2030a0e9c2572a263fbc2c385850ae63f0451e91bf11ba201c1c0402f800e21fc01791732422074c092824f00120eaa0e9c87f000e00bc8b989c724223d841e0917b01be46e40e9913318ba0f2c56d828307ea5eea0e9ce3714b6488c46a81bd810e04a20dccf6110fe48448b986910266499418c818508c605cc2e580ad10c6148428d91bb0c5613040fe85e5322a235a098c92903c20302017c007023e00ba01cc7f70f0200e452a85f6823f4c9c092824f07560e342158427201a01ae0248330805f001c017813100d644a41e181b90292047a0dcc3c30152047e0f180df21ae1d1408f4149891e1c3444882d306a243a427540a991221ffc05a88d9015260fa035c00702921b7c003802f029201ac43f81bd033e04c447a81b880d74c9c092824f00d60eac83c838b1d0a010c14e41bd8ec6078c04f8a8c8293067c098802f1cb61e2c0de8205029106f6003887f037a4c9c092824f075641e41c68427085649a480641bd91ea00bc72d819f026206e601b88a314360f2c57f8afd128a2c1a0cfd129000d064e024823882e710c4a064131805e001c43f950d21022a6409880ef1fde1c6ca8986af048a01843ef87f70f02368a098c00710fe) (ReplayFast.packedGroup 6 0x22540168387080d00b600a8007112a0e1c43f802d0156013405281390ffa437c07c8033077e027c029873d11c90296026841d112a0e1c43f812124e25b2c94780a5271a09ac20f8f71284e045487b86bf0d0e33bc078409b813621b2052c135024221fc3e58439151e16f4436402d800e0e1c01690df179d00b643f8007070e00540168115014a04d40c480aa805b005405291830242001c44a838710fe031c01680c2818f00540908007112a0e1c43f85b9018702ac48b8053271a02ec00f40aba526001a016c78b026a001c44a83870b3616fc01640a5854e001a04fc87f24a5026e13e88fa812b1f4c3c292208103174c90d4077816a03fc9eb405590fe028cb11402da48e21fc8c580b301c25bbc25e4015a292001e0038389002e4c9c003873f000e0e2400a9225002e04bc20d802d112621fc02a82f505e200842a8929b0c061aec508840d09fe54d202ac02d1126001c1c4887f21f63d44026826d0aa252fc4368f130df24062016c007071221fc8629113081a005c20d8b2d0386015415282f105ea292c50b80b3090a01dc492807d132622440bb838922260184016924b0f16116431f8f1e80fb153c2a688dc80ef543419591be80ab001c00b80772cde0e24862840d165a444c4a5805480ef001c528801680c3087c72f4017800e0e2486280611be6005a030c00702ee0e2488990c5002e09b400a804d297e3a9cb37813f0f9a603c0f7405f9bae38f42658e6080b31d8c6658e5a80af136c060403790122522018ccf11ff900b622d8538802f43ec00340159ea2001a004c2ff0181001e00380170062271c00486b30f1a0054993802d00ed005600b803100124afc3c686b31126001c4e386b511ae123c52788da8013001c018801700120054016c125264e093c80d972913f100560038031002e1a1443f90dd001222440038031138e005c342887f00ae2a3c83b80ef00c2406c3da80c70c7e00dc016827f0862058c02c874714e61fb400a8415234a23542b6912704a6021c872842b030e14a41b6981d0892017cb5781e3036602b49418b6515ca2d9c5ad86730185017e0c387e10ec6017c5b28ae516b6053458f405fa2f6531c06f4059a03603bc448868510fe0e9c435886913f21fb4b94856704a640f453f402d800e005c00480312036436a00ac8d711b21adc32c9127147900260038031002e1a1443f90dd0062005c0038015024a093c1d590770011005602b80070062271c00b887f20ee0594bfc878b00be0254b8394f5002a04cc31f80370e8e41841648f2a802b271c83b97f90f1601647d28685151e13d4320887f055e18fc01b8fb5010241b48308ff5211a01f413480ed0136027c9489085002a0294016865924a5029689382010a423c7a04fd09511ae645460790848137218c32f929111a6233c842907d212e1ccc49f409590fe001c00b8031138e015c83b805f0f165fe41d581330c7e00dc81c83a510d62194bcf82bd20c102062878515061d005621980150a7901de432886b11ae551c97188da80bf1a9c4cb925b2a25015e018801710fe0f32018c007023e00c201cc807100a0302018c017000e00c402f80810062001c00b80391122027c40486c88073025400380170062017c22f816300721a141c997f90f16026c31f80371fea015c03b809f91ae1adc36440778d0a0e4cbe4807720ea0de48f392c11fed01de1b68c4e80af015c3428a8f0726218c4328f81013e551c84688d30d6e233c03b907d09fe292c84b821520ea10a4804833721223de427c905e813f5f646f4843705f9026e0998c6308d611641a7802a812b005c0038061002e1a9c018805f000e095ca8985870ae63f0202fc007002e1a1443f811280734644018c017000e00c401c86b3016a020201cc031002e001c02f803911221a145478f5b01de1f7c79187f70f0228cc6d1403980be001c00b86850062224443f93090dfe1ffc620812d012a034c01b809f2e6e026c3ac8763014a22d40b980ab1a32353401c8d60815722d4b9b8c5307ea064a052cdad1ade36646be80391b41027e00b803111221ffc096800700be025437f887f0d0a4c241e0809b0eb21d8c87e88b5006e310428c907107ea309c60e875d183d026e3ff889111ae03bc43f891901fe511a04ac891026624e44c1405f8062001c44886f7002e21fc02f82eb013600a450440619fde2972018c007002e01847ad809f0212025422f808102be00c401b80ab014a3552055cd191a5235546af902b1a6d00c60eb839b02665ec42cc92790cae02ac88d846b08b212c4986827f29ea5c1c6aa8031014b1da46ad40318062341c6178d5f05ce05341628f0a812b042404f8007002e1a1454787b500c208fc59797f90f160294066973701a618fc01b80951aae3a547fa8d1902e635346b08d29128a0aa44e583f5130205ac6f740cd8266195c2248d07116a34646a68c2f1aaa35846ad86750a8100c682e8fdf1f463c14066816d0061042604f8007002e1a1454787b502321f340ec40eb9ac21db46ad409f800e005c030809f01d608fc0f1808111ea067c01b88a31436275c06f83cb094260d456d40eb813e001c00b8685151e0184bfc878b0fbe2cbc05291290c7e00dc7fa917b2ff223d401b88a31446274451088eb00ae075c1e583c3148243f41068afc813f001c00b8685151e1f3458e800700c2))) (q (ReplayFast.packedGroup 6 0x495c25691ca82c7031c0b187fb040609740b2837f147a109a0b2c7fb14f1058e063820302c610540b24203878e0f2c5734201870a068a0fac58b106a15dc51e411facba047a039c8b900e507ce43e967883df21f492a41eb8e0a47620f3ca43000d077645981dc83cb1f049f841db8f82502a0ecc8912349074e439882c838721ec1e641bd916613ea0dcc3f7138906de3fd89b68367386cad441a38cf6393a0d0c4a9094904161078104833f04440f3419383ae39e20c4c2590845061e21288d920223a6c42c950d257101deacc88d680b322743b1869f03c605ecbfc805911221ffc37f97dd11b201dc3d688c7306505ee0f5834d0fe21f2c1bd837706fe20c4529841511b248d4432885912361ae48898a8c82ef286c510896702e504c60988cac82e72e042f18c9082db0c242c2930e82d7304460487451815059612e81452bd5058e46e86ad0d5e2ec20afc8b5191505661b78ef082a71a2c3528482829f0be473680e11782006400e8657029e21a49ab8a86829f028432784ea808f011cbae413f906a20cc28f84b50b9104c666e87451979014e43e85971136056465d8a0700a6121c4f4412986de3d0a020c7cb06fe3d6ca35891306ae216c0204093804a073a01fc03f03f5011e02380928207165c310810282131be43e687b11ff25e4a07dc67b238a0b4444185f281a7421c9709257086e3e22067cf9300b9029e12b868b282502965b48ded07f62db2051c3c72c11026eae198b10771017612b94348083139c3d5402f878e026a006c69f008200340af83c7018e010400680a300ba00bc3ed80a510f62334342814f01f5028e00687db0082031c052887b00ce175ca86844902520f1c3ed887b2a1a31f46428c8d0146228c44080cf2d290176aaa8cc72e8a1034b6d402f801a1f6c0698040801b010406380a5005e003409f8c1300ba0f1c098405d80f2445c41f968502120f240a980a7107e5a144388a15145e471447589d1110221243f683ff02c6017468a8cf5272a30720b1cd5d185a4e5468240a7a1ea19d42cc80a715f9054e34782071609042663e8c85191a19d4084413f805e01040068079018e02941e39117107e5a142988c8518fe184c2218165110241aa006c06708d200bc0068129818e0486c3183c722850036063802f0bae019c22480a5078e00346468c8502a631fc4518843110227343bc9116805f010464e8163014a031c0208121100618148d4836d04ae31d4b379117065e403c094802f20d104a68c782570d1621c44e98a1325de47145148a01134a15744429139027e17746958d0b0252346a0b2d11710e231f46028c7f18f619e49ca88492389058e020887b0f9a54320afc7db253d057633a92ee814f1a3c0939147260e068c053415398fa028c642414f8fb655aa0a4c8b3116a33ea0a3c46d08b6285a09fc68b0d56482432a8faa826f026c66985e719590486090804082631a3cc4589852d1904a6b60899b270904863e980d390f65432051ca2111d6286c4c780d28137026c60b87c9195901060638041014603ce1e38c7e8147028c07980c7201e010405283c707962b9c09086130c12618c51c8c8082430f1c1e58ae70a622df463e8121214204a41fb8c7b0262618cb378779046222440fb87e3191104c612e966e825333a48e2969514720422051c5d70082428406383c718fa2df40518c0502621352051c0c7078e14c43dd88b12aae322444180a507fa01ec22198630252031c1e383cb15ce09743dd8b352cde320463d82e70146253c4d294850892027a051c0a3064504ce1bd982c825318140944131911a4b5404f41298fa616143c292212b2a22344188861026228f409441318b0a15642ad8f1f02570974af5412996862082090c7b70f823452079c0c7201e0f1c063804100ce53bc3958c7d07962b9c0798c850ac212ac2598eee81e7097425984af035e03ccc4c4115822a22cc4978cb31c06182466040cd87f60fcc5c94041818e029402084691826019c06683c701f60f2c8528ae681f732146468c7d191214c407d8c8281371f043e18c08808321ec0208469182662243168067154a3aa4433877f029e0484a7c917b0b3621ac433886312da0a8409590a3123a026c4c49712824345ec4b682a104ba15342c380f081f3097c1ab40418d0e01044b682a10c5e0974234988b1d5212e48e54041901e1a1c020860508d2019c5528ea910c61dfc5f187ed14f6104c35688ac8083031c4078687014a21ec23498890c5a622c5528ea910c6219c435859d0efe053c09b88f501f2006c02088a3056a28844758f0106da3a6c40f96ef2d0d04661ff9258822b181433f81a11de60974577410990e247144e9888118fa07cc64240ff8d2a2a1207cc7c10f86591a078ca3d084503b665383c91641037e2d180de81c339b4025841681bf224c8ac40d38a0a103c26487e114c5024e91e809301620c2a066c77f2da9031e44e800681871f143e38c1c814b1d8ca7781e281470b3c19040558cfe1982019c7ef2a723254bee86010eb5001e34f8006805b22144d94015805a001c00a8033070e21fca809419179e17bc0514015805a001c44a838700660154055826b22da029486980151dee0b62052c3870fd605741de4055806600b40038895070e50842cb827700aa5a9c46c409f8f0a3702019c007112a0e1cc17402d800e) (q (ReplayFast.packedGroup 6 0x28c439800f10fa1a3486e80b702c6052407d816b2736471450a8845110a02d44ed82890e1e461c610416b819a028c439815f222a471450a8a13118a21144ed895112ae25943878449120a34ccb4a8b991842066c67c4163801e028c7a3815082bf1c2c6a48c8519fa2e747b380ab184902de43e80a30d1a43743e3914a801f0334099906502be052405b816b02da4e6c8e288471092058c0a4887320ca033451789bf118a25942988b7d18f631fc6418c8d001e0b3c271416d8266057c05b9065019a028c3ea81492736471442381631e7e57620b5c13302be02dc0a49065019a21cc9cd91c5108e02d40b1c39f139203ca05ac84716fa31ecaec8c83016a06e205bc0cd01461c2c3dc87c702c602dc3de8d3f1a9234946818531174655540da838507fe067c1ec41638f7e403a05bc0b70fe2309460d8c1f180a2dac61186dd02223cf40b889a1042e30820afc0a302660544832815f02c620fc06691c5110a05ac0b681572d2a3cdc69a416d81461a0c3148e7482d72204110815082cb569c6104163a0ca03343e7878d09c23ce447a8f17116a213477093a519ed057e05186830e161ed40af8bb3119a2164110415f8f7e22dc3da80a310e61e3427084051a6a3ce46828d271eba2e9464691050b2235641c293dc82a304cc051918102a218640af913282a3054409980cd0146058c43e868d21ba05940a480fb238a49940b541658146058c8c080cd0e6220fc8de81652746471433b919905122df20b2d25f02d5058e066906502c605240b241518f7246f405187bf0f8e41fc05b815082c7419406680a302da20fc8de87b9238a211c441816b02c64534584416da0ca04ec06680a3113a10143c6907f0c7e05ac3df91c5116a39f40c98b9282d72214b4a83c91601051612e86890afe2554a91814482cb4714423816315fe2b9c7d48ac682c70f245be827318fd014e0298c8482bf18349328b0082a32b6c1e48c04826704cc051414f8f8e0d4a09bc25d12da05941504133a182080a004c4e10f9e4474989855d01b620643f082ed11be1ebc35b800882631fc4202847d10ce21840d083d281431384050850110ce068208ac2f9262e193c9a08408819b033409840fba38619dc3358b9a8147227438580a281ef1fbc07b40f9849603e2051c007014503b601381ce815708ec7fe40a381321dd405183c7006e02ac1fb829b18f660b43bc8327150502ae055867d0f8a00dc13f820330c61d149cd8c7f30ca183464088930b2e281c79d40ab81560fdc101825d2cde31ea055c67d0f8a00dc13f829b040605b49f2900f06665eec4b581152c0231fa051c3c716f9016622785b480a7183464040378d3e00dc006889d002e29d201bc69f006e0164029809921f60ab467a4059801a0162029c0c700a600dc460816330c6403c3a28561078e31fc5be83f707fa31ec602814f0a62336c1e395d919121f8c1a280a31405014e0638037078e2df41fb83fd18f604cc60240378d3e227400b8163216e014c438986301321f1401b900f0ee215844488779015622d41e38c7a81871a542b440aba76a4bbc3f0836d284a1a548ae86ce806f02640b1986300a6003402c889101de1fdc8b28745082a61943c08f23106e244c24680372f86511a029c69f00a5028e37789d913ca56ac996405380a6058c006889d216e02ac02c820330c602643e280450f16403c2b080a31d163a4c80482b7057a3a32051c87125de0db4212836720ad01167429555048e0964476804481330f1c63e405382c6003444e80ab01320f1ca8087e1112a1de40518059113a21c410380c301da18143068619026e1e2c07d8fb100a622d473d8c0716fe01ec64840538c1a081c4388a1313b205cc029816a826f22543bc950108221fc420e953d1426276410a817702e503b610395010fc222543bc841102a2178440380ed026e05dc81191c482a314c4a9e8401238a220cc0c40c3840e05440af8cd9182232a45c389d511061bbc03d89e122d210b204cc3c7113a02ac0b198630186080c051800d00b221c4aec8c7d0e8a619463f81b30c1a32044498597140e5e7c04c87490ef21e2c807925f0ac224bc977836d20ad06ce8e2884b114622cc2248a1b0c66495c4eb83f082ef57f48b182b282e73034a7d8cc482d71e7ca7d816a82bf054499683c719b102d634a80b4826331ec1fb8b7c81ff276ca8d40fbac122bdc575815f15d103b6103960910e207c407d887d01da5064a8081b30d2a1f8407f813727da04c411b8aea826f21c445a8843194205dc451413190e247140f2888319d503fe4388b8f171605dcad240ed90e2576445191c5143628845118a1d116622d447589d102622bac5c080ed02e603fc8ad4131826204dc57b8ae9081e547420693e0826f456c11b8695130232848a7813682632e3c5c28b7f2a3a03fe34080fe81f704c4114821d194a2bac086807301f508763a2821d046e2bb20f8d6091952337466c822303e221f445a8c9903663212114cb830e8a2e02111cca9170e32d466c8af10dde1dea10ec8711d5e2604421911884334b0c96a84be82c71a7c0b1421595e653ec56c42078f8e1f146044163913a005c1038163001a29d4107c771201d081e1038933001a22741078017042329d41e38c7f18fa5a543a186091901083e51c8207913a005c1014205ad2a228a0b2c62f0d46) (ReplayFast.packedGroup 6 0x13241ee82e3243503ce14687d90d1a03cc5348a9e849b09346a1867b0cee34a484e8d4c84cb04440da88e32a6629c212dc3fd0375095643a95e4849b19ac6a6866d0ce234a41268ba684a3042c587810702223d24694424d8af218b44ce42498bde17d487742458be217b48774241af560a6a11dc91112f217642a19477292100d601a91e330aa032480b423985e60cfa02ac6db0fd2015211bc3672f924502119ca27085506960d295430e3d017e5fd8da11c7a017c92681b5200d08861118221154907be09d81ef15f213f2117ce531cb238d4b5b90eb1cad07be0f78b2a84535a9cb119140834b49ec0d242238fb61bf414687248443219cab888fa843b42246db42178d061d2a10ac879242102460488019009211ca109c88d02e108463c2887b0af656842328ad112120f8496d886710c20df46328fe8841f1f6437c806709c24a620d7d1890bd606ba0c3c6f50cdd060e3e987852ef6060cb9a8fbe80d3061c034420da6e249b2100cc5318b62dec1008c3e840f42ec3d292432ce107c62248c9e83df0f1465741eb9d1e4ed20eac6f908f906ee3e193a12b69004e13f8012835f60840d741b38ee639620d0ce0f0ce6395a0c3d61d1e8e583205dc7c5030d007e1c380bb2292007c1459292830f113c0c34161850a5bb2097c8870b2222d41f98385192d047666e8673197902ee1c3811d03420ea421896cb22da4e341de80bb02c104761c39293229204bc08e92292d95068630d801f803e5a9cac396ca803f0ef41dd81bb003d066e3189150832f065c18b83b11dc9065e16782bd05aa3be20c9c02507224a3a045c46701164c4a0c7ccdf0ce632fa055c2890155061e43990f314260e7c4ec89a51bf105de5c88ca307f62eda0b9c17318320fd4651417387f20fcc61f41578dde21cc38793af13ba2134ac8412799be54ec65f412584f248f2091c873235d04864da842280e70a244398072822f156425f40f38d1a07ac22e84df065a14ba067cccf018102de47d89c281271a440459574811f21f43e78599155213841ef97cf1476071421c847d119e084a030c7cf0d221424067405d913a001c0204053824a093caf7812326624aa2020c00f00a6017404982030ec63eec0f1824f085644bc020803280bb083c029c00f0e16014c02e8803040624cc312808f04210176101800f049e0184093914700ba30da030c06100a6003c047c24f0d22023c9d3966f082a431c215812102da13fa029c203001e3b6c029408790c61a92029c00f00a641ec0304073942658a49154061b0c603cc3a2809880bb4ce47ba40538406014cb81800e80a7014c030805d00a7003c029824f0405014e0078053016e003c039820308560dfc1bb84270faa1b7c20a88ed1f6620c425784b3035901ce101800f084e1054209842b0e1631ac03c80b70d22021c0ab88cd1082430c0b68a3d1252039c1209863084e041c08b80732892065c24c8e8682db1adcae74157801e1c2c6358079016e149428a94a32c6e041c0394087801e109c209842b00f20484043838082431a44a5181ff022e5b9a05bc00f0242014e3e786912cde4834213842b224a430c1ae8415016e014c0b68025022e0d9426d824080a71f3c892912700a624a2090c00f0d2204843ea8841084e10ac1ae837f0faa105451e8fb331524a52090c00f084e105420986910ada0484420852722ae28f42aa8f8c8243231c09088c7001e109c21586910fcd04861018107001e109c03c842b022e0484314815730ee56040c741578d2209349594121801e1c2c635807900e7618c079812100e619cc88b815682bf098c95240f58d221f7442090dd10be05ac89290c7011e4cc40ff80f502da057c214416dadce11f446a8a3a82d7103420d838f2cae3b5c46c4017a812005c2e641658aae156446e41638d6e2024a1240b7881a105405b808700a628f205bc691016e528a0afc84111b62364113835f122a075432d852c82a302d45394145895e12d474e412382465ca209ec3c7196104ce27087cf010e15f4a4740cf89c24e4202bc7cf269a1eac4a58056819b1a4427081c10cc502de0ff80f5027a4c4c0ea405d801e02dc53680cd0d4e1ab4357805d010e28f452d40b78d221f3c90690c310b2228405b86ad0d5e033c043858122ae5d3c6d290c10279033e51e8039030d033612b951304aa1d442b78fc0816f544c12a856f148902d60148d848153536c20440a79446274451088eb1436263c97b820c8147029c06781d4802f09b4368400f913a005c0078771201e003c051809383c63d04897400991d60022007c89d002e003a030c1450405003e0518133001e01843bc889302c62532030c00f0146018443e868d24e260b43bc966f21ba07bc07188652eda44c486289072cc202d40494061801e04cc051870b20ca60b43bc840d2cde038c432885910c22204449976d218a444c1ac890700fa014c0548bb300c2228c50d80b5039e0094182832901e614a4224910c816b1a0c35b8a8481530d64939837b0d0657ca029c7cf007261aa007c1330146054400780b510fa1a3405b90dd00a602a40af860d1e8e499407d81651a6502a60518053113e1814066887302d6052407d8a1312ae499489583851e92458405481070b1e238c7f582891851014e932805282d7138484341638c0a4c9205ac1330242003e0a880cd0266)))) (q (q (ReplayFast.packedGroup 6 0x374032866926025cdc01c86b9019902b6025801705120e6c0564119870a0a247fe82e7029a27541b6895b30521092056c66900ca0374980973728d6005c1868061025602b411f81a105460b9c08c40ad8cd2019406e93012e6e430c42080ac82330a6c74440ad946623647c089b68097019406e8017061a19a44638119015a012c7ad877313224c2449e810902ae0ffc0db914082af36d43788017051222fc17381b08097005c1448065061a037445f80610f9e1f540ce81570de20b9c02583ff036349644af88892b7d012e89f804a82af1dcc0ab419d8ee6365a025c0170512012c3f09140815b0464b9b87d5015905ae37882e7070a0a2445f88c324b2151c4af896112ae27644a888e326d60c7c2d788131c21046600b828900ca0c3406e816b2e6e01843e7812b023206820b5c16b01ba191c09c416b802e0a2418680dd00f205ac6da810902333ff4173814d13aa0db44ad8119084905ae06e8017061a01e43ea869f21fe468400b828906de053407c41579c1a19cc72a40f999ee19cc67e40f586de0a0c3b9814c80cb1a7c62e40178d3e04e407c80dd0cd2019400b80f521ba094c121885b007211f2032c0dd027203e404a815700ca01744a34017827203e406e866921ba217442f885902da3e040b584ff002d066e66b8673196d055e07c81390cd21d2a09cc69f21f902b60568673036504ae6be86731b31045e0e285a72f9d01860308078821304246ba8d68821319cc66140f98d3e476a06ec69f20c9032e01c880c812b1a4443d90dc81231e144858109193d01c628094991cbd013634f8d5a803f1e143e9857b08ca1d4c0488fc88017223c8a2888b0336007a000c0cb00021b8c34583692b921ba4038809501ba0e941d3804d0256097c2128139001648bc08b40dd800221949f9800681971ba4065825d2205032e374800123be0eaa038d4d1104a1ba4095824b1e3e1564489401d974e044469440018dd2097437495c906d21b8c3458071019619fc46580dd01f20004910821d0f02129c8bf819680031b8c33f95c90dd20da43458071019603743008001006e2094a6884c72586462c00e8a2b03dd03e6371867f2b921ba41b4868b00e2032c06e86010002232c07c85eb006e48843c481ee81bb000404f813b006e232cb0a84bf097a2be406e92c32316209400c801d06824f3c27581151f0613f47cf81571f31000604f813b006e1f8405985590aaa1fccb0a8219097a135457c8763104a13f400081151bae311c6ef8f95062600c2065c0710dc619fc34583692b921ba45518f4d019602cc2ac84d5154604ec01b8f1f0f0a1e249178af9022a4f3c0008f9b1f3e3e647c184f902af190c6e340cbab921b8c33f8f4d0dd21a2c5518369027601c401b88cb101e1b040ab809524420d043c484b309322be408a8f971f2a3e6c7ce8f9f1d663e642a180cb0ba2481c92841578dd203e61af94d102ad01c637480f9104a5344038910f098a0d7c2ac81578496030207cc6e30d16232c1b495c90dd2025491080b505361e04c4f821d04da0a7c02184bf322a03e47019058819f11fc35387dd0d12217442c8661025a236c112836b019e0bec04495530bba038c19e4147960a2bf42b08b0c82630f1c640407580ea49d2091c37d28f500fe0ca803e80430084aca4115822a339c1428c18822b339c63740938df2504417c86a1132a0452035c295051a00aa028cba7185e07b468c40498f020ecc44c8032804309b401087d50af6024ca5f89090f0a1be4801402180420a6c43f804902620144342930880a301240988021053652fc026801d04da014418180bf09d649246264051809204c401082408093008414d887f297e0124026868b258e4c243589706804321ec3e9950d0f0a09b40988c9f00a2116c01092ed0b1215d4035894b028e3c8c4ba8b57053101ae3c2812280431e140988c9f04da00840a39373040e20da010c1310f0a1f4c1368c9f08b6014499b88310fe620e4035893503f6008414c413180f25c1a091c26d06064dccb8387f50f9620ca05cc60d25f5023e3df92a680970b9c18f8aab283900260048d61026200246b080610d9609ea004c80f009600245d3808f0d4e38da047c80f009600245d380611a0e22d46a6808f089235543df887309c21f3c0038f39191e356c1f98765275e19cc05c408f901e012c0048ba71aaa1efc27087cf2a2a30bc14180611a0e22d40038c8f070a3ce43c6808f1ab6056c69b8d290eca1644091404b80962e9c232806109c25454107404b83ae39da004c2651a9a3584270824d0f9e35543df80071e721e340258c8f1ab634dc2c7859907f61d9469481110c0e055c9958f850892269c0048d068097075c1268d6104d2112451d97cf09c21f3c0038f39191e356c1fd81b10fc2233c0ea921b2512355411e819d116a1574683948f0396012c21c41d584d21124be78a3b044e1e940ea8d071e2a22d4436823d10f635520eac269089228ecbe782f90602070c61783e72f7e35541418e6b047906c60038c8f07f61f3c2708f391ab6075c1268d6104d21124be781b103aa1ebc6aa82e30f7e0b3411e95d513be213c683895905f230bc1418251074109a6be78a3b044e06c427087cf156e01bc88e93131aaa036c3df80c1000e201c64787af05c60bfcaea8d0684cb075c23f419f87f60e140da8265033e) (q (ReplayFast.packedGroup 6 0x15e3aa885b00ad00863e5887b0df20084a358090810f108c51b82591d9901de8c1807e80bb1a7c6b040558d3e33f2013c201183100563538055004e097436b95510029009e02a86a70bba009c46e85871479009e2ee8587004e015407840278bba009c413835f2015015601386a705c219fc05f80b3017a01542ee85490ade153c051881080ab058c05e80b3017e009c353941905c219fc12e8257102215242aa969d02be1b8c46e800710c6015421080250572017425d804080bb4b6c0cb40278d4e0b8433f898d00ee021c08b80af0cbe009c05e854909ce1554b4e81cd0bba2374003802500322a6c21096db29ee0ce2013c67f0d4e0b8403b8087022e197c05780270226216446d805d025a248c36b87a706f2177406d843a810f01dc353951303822ac433f80871fc902be170867f019e4372013c67f0d4e0b8403b81170cbe13b401381cd0fd202bc35487511f81045e43185a71bfe236a03bc6a70cfe5f34331807710ba16948578555022613b206fc8e301b31a7c68340d78d6e155410d40cd8c6218cc00a40a78cea029a050c69f1abd02364778034802b001c03f4001811a00043c295eb0029023604687d3014207d421240a1811a000446a8422811b1ab435789128113007464740018f0a000431c801480031f4c43d90cf0fa61614000883080ff037c06640138d061f54547807f08e2004c26e808d14620282009c57b00261f5403f847101121a0c2968f5f01ae0364a364089838e0224a0d40a1919a022642f83ee80ff01fc27086830faa022400991308113196c466887f011901fe3ea957b0faa625442e92d707ca1a0c9c8866500fe15fc2b88583120e10a4816826080ff21749c892d700260f9434187d51ebe036406b842880271f5434180a1022e07241bd801306820cec04482f115023ecc41a4013822e1f5434188cd0392028403f82f1065a004a03fc37b10be1f5419e83e90112249c03f411781421f54341865b09b20474466885f06f641341f583ef126e02242c18116823b028426e84d90cb61f540128019072e291c82683ef126e0dd404483410d064f6c66894f68143028434187d50a12197a050c0a119a2023208bc7d5067a0d0467682f51499043634f8007191d037e0b4800701bd042e40092f280830104a45800680830104a4580de81bb568402640418d3e010444e80c701990106a458b0e802b22bc020801501ba0332084d5a11aa9037e34f80de81f324ac0da817d03223ae2073ce7b23890376457869f01ba037e1018f7e81bb22bc020801481971a7c1e28c04817304340858c7e808302e43458a5b2352095c1ae80cb2a2608b406080d903fe369446a88d32cde0102066c69f04062c3a065ca5b235202e40738a3c817302fc05e83d68147235c051886302a502b629d807480e321f444981f32b8a1a7c1cc840d00e10296442846f1b8a2a8405c855d0992447a04fc69f15cd022e34f820281032814a8d406b8d3e347a032c7d11b9501863e18877050206ec1da90b280bb1a9c096836b11b5010e15b8891288d000e001809f2b2a126c23684b11ed20df40aa888d2315000e109800500da000c017ce152489000e0218469114e116c03089032ada0014036846500d64e5c4bf826d04de126c31480031d561f8401789271d460dac2fd8a95019627f44b487a329c6431451c8c7501162afc6c680a500ba0134032800b1b1a358463a93b50376099a02ec00b03c6403c04c8c8b30c500be030804312fe09bc13683e900061f8423488a708b6240cab6800508ca01ac38e8717093612b43148eab10f600bc02681731126538c97f91d1274e020446d8d8d0b1e43e434a8249034a08c402e8e691bc2061c723405d96822f9c02680ad188e2f1402e825a815b5e3c117402f84de09b48b187e1005e403c04c83e910f6538c97f91d1274e02046c6800b30c602940f1856103d5010e002806d0c52010c4498a7d0ab2153c25e404390f6229c02180031d5600140368c9f00c2048c1be8a5f0c52001c449819911ae0a6435d8245205d022e28e814a80c321ec030849b09621c5c06f4065863a1db46014061800a01b40aa80250b46010c03097df10c23fc453e4061804e009450f405d8eda3782029c76d1c21012e6588126808304b493740139f66523a005c1390026002c34f805d2335005e34f804114e9004eb2080dc8017002c0258007031d002e030804b002e19a498080530f2e222c6d9800b27b61f343c389911b6a22a41b780128017037408f800b21f9014e33480dd26021f64032808b00a6002a045c0dd0cd24c043ec96f30c8e0184025808b002d01960328060811714c408e80f50335019606e864721fe0374b7991a10cd24c043ec801701ea466a030c04b00ca037400b830d0cd202b4980808b00c21f646498053001603e2045c10903ce1e5a025c06501ba005c1868669009621ec04580ad260258fc3e68079021102b600b830d01ba5cdc030812a81170e1406e804b2c825cdc00b80dd2c82019443d946b0f9a36d417388890cd24f6c4c888bf1186540c3f68db307fe0d82025c04b0d3e466a025c06501ba012ca35866901ba01940259301002e0c34b9b80610256022c0d080ad118604640b583ff10b21fb2045c0dd00ca19a402593012e6e04cc06e80650cd24c04b9b8117019a11f4433886910b621840458452819b) (ReplayFast.packedGroup 6 0x39425f402f8c3e436400d80768057187c09a811d0749008e0118029a4ca1a7c00d80db1d06187430f90d906f60de403b878b236e16342614023ac9a232ca8292650d3e006c06d833b0682426c96181968037187c932859710fa451c011861d2c9a3a0c85297b9023600a4015802f008e040c11183951196006c44981508037224c00d40479196121c04580b50682147c0428218805f011c247848b00520dec1bc91e7005d011e02392650c3e008c741861d009e0654261882f2716153c2a69244809f499401180470c3e18742fd854d06f64e2a023c5970c3e008c74184bf00da27f444985fe8057567c30095d709de12fca7e80b313f900a60118e8324ca429401480471e96165cbdc879302065a04b2688cb140e0dec714849d0f4e049a014c0290055011e0118e830b2e5ee43c9914700e100ae3e887070161008e063804f018a011c22c84690b2e281c8a3861f24ca1a042e1802304b201aa011c7d1016e48f417b8023005605540d397590159013e0278426818f011c3e892a0809f011c3e8887d119a0964123914724ca2a8c062804708b211a42cb8a070c3e1a042e1804f016f1f4414f827101630bdc05c404f82960384a6180c103a200ac24581552eb217fa023c597140e451c932887d009e031c05880471196032491e4047955e451c2cb8a07008e187c06280b68193224c13c40b7884a109c1b98379220e091cb7f80c0816302dc46580b12479031e30f9147008e11642348597140e21f44c48a3f132a2924ace82f527a61c2401540b191965d7418580b10a45013e22c8597140e187c43e889321de00ac5348155015a06aa023c4690b2e281c43e800711263cec8a392650c3e165c34f887d008e122c24c849b009e02c41bc80430581013e96a83db06ba0d8c19c4047881a224c2cb861f0bf21aec2ff8ea3000e281c8a3926510fa013c91e88cb155e441c27f842a8037011c00d812481731eb479987b0815b126c25897a6811b3cc4094408b8df65d02042c08501aa1a4c30f84be80eb1bbc3b4814e80d71e8c4498a45005e201c50840639d364e2c516405bb0da02e45cb810f16f901561b7817e807b24d453b4035806a022c34f803d0c1a05aa01ec69f0262022c06280358d3e2532008c4251d4224b41f44007800e4fac0038f59000e522c3c1800729161a7c0088173111208dc0c39145240a12bc25d8035007a016c031805506863aea02ac05b0d8e015202dc05b05860b24761405b9d7e0b6c7e8405581a205b4003948b21aa605c02d806b00ea3f5c7ea8ebf1fba14dc16a818b11aa3f2cc2a8fd300aa23cc10598e31f9d01d611882c91d9e2354213406b9fc20b24769405b81a208c40b6800729164354c0b91450fc2570402d8fd51d7e0b540c58fcb30aa015447788f31f9e25cc05680fd1e5a087c7ec405b81a208c416482bd06aa3b147638ebd085e1ccc02a869b03d23b044bd805b12fa3b5407e821f1d91018e00388890a0501569b997ab1d4100f60b980110d3e061c003816d291618c4005803511124514902860500aa2ccc57f8b07161a2c240a38b010ac6157c2c8803d15b653ec1ce80c713aa2c2c3f087e522721d9cae0810506222c0a01ec16d161a1efc003821519a22b1c581812311661a5c01e923700c50156003948b02da12ec31890d51112451411b860502ea01546938d211a3615840f38d090fda33dc03588b511fa0fdc1fa8b97028a307a02ac17502da001ca4590d500aa001c11b88890fda05bc99589a3139605d4366806b82ea05e42ec8edd1df610841618f0c80ab001c444816d228a522c3b18d351a6234bc0f385610dde1fb467c8d0b082a22d402a8c2107ea053a02accf9042e08540e88d2b01f22e6201ac00702e605b4a458187097612d4257869f1112451490290d5046e00d434a9551076e0154210806b00ea3bfc82a90511fb6062c11d808c80eb0b247658f1d02ea17645804035800e05cca4584bb096a1a7c11b83b7000e05cc0b6948b030e12ec25a84af0d3e22248a2920521aa08dc02a818f000e1f848a08421046e01ac7778191006a0b247658f1d02ea1ccc5844035b02e3bfc82a90511fb640fc064818b0a8a082403a88f3006906462069372831f001c0b9948b097612d434f823711121fb40c782c90f1e416a0c7cf2511aa3c9a035cedf0592405a02acf110592411a008c69f303a061c6a281e700aa22d40b980070c6201ac005914502da063c6a38d2d002206446a54011800e05cc318806b228a34b4a4587630c0a063c6a386ef068e343c44487ed082a12ec0f3823704fe0a0c1d28197184a21a41c5874b09fe0de43ee80112d3a0194bae41918b224db40e989dd070626a4b88418f9116001a0c3ca6b000d05f6bee8cca82e74364003416da7ea001a0b5c16b0c6a35320b5c0c5015d057e0668eb082bb175424d903682b71a7c0988d3682af1f4c43d80212835054e2cc916101a5031e3b294fb28023602045c0c7011505361bc842a8007000c263414b8fa208e209fc4690441016633c80588273004c13d41338cda5d32096c68302d904ae47a815a8253412c6794127919604fa091c66d03b9047e372842a823b0e1c62541178f8204a2078c7c11e85036e30f8ab8819f15840ae40bf8f764efa033d37300cd02be34f986281471a7c64240918df21f34b51844509d602fc05980bd0419))) (q (q (ReplayFast.packedGroup 6 0x19405087b70fc61bd487580532106012c00895652ff21e2c83182bd2075012eab6869f1a9a05dc06c90bd27da0e14025406d800e0064012802700621a7c01b8d4d0d2a1a5c46d889302b5017e01b801b000e009403f8019084e109412c82471d360e041af92b8806f001c01293fd00fd009e003802500fe4ff400380af0036412c012807f274e006434f83c70eee03ec64184270fda08c4449815b0c1a1a5c440913c8037001c012807f274e006434f91652aaa009c0b8815b02564ff400d8871002e02bc306912f078e228c6418b7d180a084450d88b3121a31f200dc0250032001c03f842500da1fb4430902d0ff6232c46e85530f561a5403e883110ca109c12393fd22ca0134013817102b655549d3803100364a8c3c2869f1a9a00dc0ad401b81421bd43b1955500a6338c4dd89bd13b227c43c280bf022a0b8c7fe83e90036017a036d165004a0134003807f0d3e4ff4013801929f2109c281824710b223b495c8841261249cc46e81651056028402985531f1e132c01840378d3e35546948c2f01123384a7d40318d3e350a013c37f0311009644487ec8033001c011869f002a08d400c948b21b222249fa87830f0e18f4318809f00161de457d8b0115fe2c24586812f160d0066003807f003200940188016804b00648b280070d3e555401b807f274e08d401280310536009c91a817b1c3a1adc35c8913010612e40cb40318f0a1f4cb6e902c804f001c03f80370d3e028400c955501b20454013807700da1f840188d5480ef0b9c6174027800e0064aaa829b022a4594026803700fe01b40138769249901b646e86b72059009e34f97c921763a92012c04d000e036434f80151a9a056c03f857b1e8e04e43ea821119ca47040508025022a0a6c01382e700da1d8c8ea8831060e6454812872f206101b65d38c8f070a02ac0d18e0680d31a7c1c281a31a5100d6b768d548033001c03f8077046a056c01b93a7002a1a7c00c8763006a35340bb806900ba036445a808500a63d1c3418087014200943db89d313c62804036878b0b9e224434a88d927da1f8411882ca80db001c05087b70ec61a7c3bf898d0256013437a87e30e720b0c0364087899a070c3c540858f8215849da80cf0fc20db446e80c3084501deab696691d21014e34f8d18806b00643b18007046a056c00a869f015e412c30688851146288451188eb13a200d404c898125ea03c201ac015000e01fc00b9669001621ec11a815b110a02bc30680190ec64e9c34f87d90d06437401a88d911ba218434a86b92aca44f496d88f70462059c0d24035800e005c43d868321ba01fc9d3846500de0054b34800b00321dfc11a815b110a02bc3068763006e00d44318861119e04b4ab2866123ce4b6caa4403591b6377434a835f02410066003823502b6005434f8019112223643f087ff00a6005c057904b03c600d444295a1114608ac04c40538032224446c87ff0fc2173c35c8163000e03bc11a803700fe4e9c00a806900a60304043837906da565c02e863300db028494181772ada07844628a0112a6206c031c69f05ae341c18f8c2e80a71ae4077869f0182021c12c806c804b1a7c302860702a634a200cc007046a056c01b807f274e005400c802510fa0334b349319214a166434080d30b8e5fe400b924f0226045414d903900a6131403191ef0845014e666815d1f990096012956d00161a7c095815b00a6005c09e88a3078e286c63f8b7d18f6268c2f1948503e20232029c69f009a35346838d29174e323c6b08089116a164430383850e6a3e140d18d550f8209fcc038d18804b1a7c89780ea803308d434f8037000e01fc9d38015017a059435b88db11ba218c43087e101ae20142aa812d0016199c32f9339039a05044658427084a009400c82311d3661e4bae94f70e3e112403b81e3009a353494181772ebe014cb598d3680ef1a7c0ad8815011202bc04c904b027a07da01bc00700fe4e9c11a80150d3e1de4c16966f0db2336c432886101c6091c1f583e90396241c35b812d11ba035c3fd880502023a6c01b82f51a9a028487697f91a5234dc68c84751aa901c60778163018101b635b86b931ba472a00dc1d1039e006400d403d85f21bfc085803d2a1d016ea9c80f723ad013e3b4953e8093012403a804c80673d04019404780021be47a589090d2501063038f20807b193c3e882f9015100be00380228057436431e809e80531a0c86e402382d201fc02090d9097605a403f90d900820f1434f80230052095c05186310c4e1e0c3c4878718fe32046448c8d190e00ac4a18c7c8057008c014825702d201fc43c83c50d3e1d5463d9641190e0f140b4807f0c8e14c443c869f2de6484464680f5019500a6015816900fe008c2138041078a436443c869f020e48c43188627095e1e0c3c38637001631fc64083ad1912321c9e1844f134e31f44ed921129f6032a011c023005200ae0c0816900fe436434f862703bd00a634f83c516fa05a403f90d90082229430286310c4e1e243c3863718fe016c6408c8d190e44042c887bf1f0a31ec01e982c804705a403f90d90c6204ea00dca3f01da0fb2002d145000a006c03f400580460a2c00284591dd24482011c00508d611644f9801b0055001674180232a0a006c0178a252c9a00a4a82801b1d06008c885861f085602740028233090e) (ReplayFast.packedGroup 6 0x1a7c0098c2f0736017c1e28b0f10ee006c02e80091abe1edc0088415081a341c1f98015009a00946a6801d003e28bc3b989a91aaa1f6cbc4846127f234a4020815a804b4f9438d84fe803f007c00a804d0d3e00442068d0707e6006c02e80091abe1edc02f88770d82033c00e81610212346200fc69f002a01344488011081a341c1f980091abe0f14587836d059e4f94215801d04b25bb451e81d91aaa12343bf94cc802b1a7c008840d1a0e0fcc1ff801b00ba00246af87b7002630bc02f83c5161e21dc3b6801506da0b3c9f2842b003a093cb768ba7118a35544b2887b0fb600da00ac69f0012357c1cd801b00ba1f8c3b68011081a341c20987b7002630bc1e28b0f003e056c00a801d010100566af86f50fc6097431c90c10e2a005468c8ba7052200c200fc0051472002c0404009803e1a7c0098c2f0fa200240be984080130e6c00d805d0d3e017c1e28b0f10ee01340048d55050a4db44ef8011082610344ac8d0711c60fcc012801d011d009634f825d0c721c5449980888013006c02e804d0eda002200fc01b0d3e1d8c00f8d5500131a7c0098c2f00661be402e805f078a2c3c43b80251a9a00740048d190f82158446293b512ca1f84008840d10520ffcbd48d0680131a7c049809500123cd46838ba7006209fc079819f1a5100ce34f83fb07e62e9c0df80d8803f1d8c34f8013185e0f14587870b0f16007c010c2590299007e34f8013185e0084012801f00d60632010c69f07f60fcc5d3803d01b1007e012801d00be1a7c1e28b0f00a6002469480bb1a31007634f8d4d078a00d4587401b8d3e004c61783c5008a2c3a009c69f004a353400980310cd60f14587801b1ac20fe4186805f10ee0074127842b084e0dfc1ff801f1a0e0e149ca8d5f0066013403a80211aa9007e186807902ae102c1ab8d5500ae012200ec69f004a353400980310cd60f14587801b1ac20fe4186805f008e00746aa8183111a4f6c00f8692803b1a7c0128d4d002600c433583f900be007403a8cdb0099011e0238d5500ea0134019c7810065007634f8ba7004a353400980310cd6006c6b08d07036a07e46af801d0f8e3554023c04727b5007634f839b004a353400980310cd6341c5d381b503f2357c00d8d6105020fe402f8877145e284caea89bf12ae276417191cf01be54e40ad8107003a013455d804f1aa9004e34f83c5161e014c012800b1a9a004c34f83c5161e006c6b0824f0856109c1bf868527b635541fc8415081a08fc0388d071abe01343b4811880271a7c1e28b0f00a634a400d8d6105020fe4186839b174e022402a815b0c0e4cac03489a7135603644a8893100263464028950902fd01561868629002210340b8890f035e03a200dc69f078a2c3c0128d4d003600d6335800b00a600ba00dc69f004a35341b787c305020fe4186805f10ee274c50a90b314022544171832500361dcc3b68d55009a568468c856100f620745d387e12f26357c03c8062803721dc3e1836f07f20a0485982e313a6280450989d90376045c3f08d1900364d3403086ed2796355200dc1bb1abe006c06e8034804b1a7c0328ba700e634a433d839b011201b402e83fb078a2c3c12e805f10ee18e48608d190f820954509895113e223ac4d28055185e4ff49f2811f004a19fc01840258b2604cc02c84491aaa1f6c9fc804d0eda076c6af840d00ce009202ac28100a901ce34f83c512662c3a036c69f078a2c3c03682751a5101b634f80011aaa0f14587825d1d0a30bc3e3839b022a01945d383fb00be21dc33d8111142a01cc4a882dd02fe430468c40658d3e0f1476d8b0e80a71a7c09b805300bf22d402180d880a721dc7a39669019a283c85290b71a3235549708ba708920a143e2810707f64804b148a12807f3d64086802d805a3d640ad802f0d3e21c41e380172d2a02bc3068697007e04a40c187850fa63eec63f8211180a003404c916b25b60afc3e4837d23ae06f405c8123222e01e45be403f8d2e19ac3068017078e1a7c3bb8aa1114644f42b08a1b046202644d181a9014a041c9c28c7e805b00bc7ac815b0b2a1a7c0a1803f078e02bc3068697005a1d8c89781e30eee00cc094403f8d3e3d640ad802f1a9a014c01f86071a523d640ad869710ee16547ac869f00bd00fe0298877005e3d640ad869f1a9a1a5c2ca803f00bf004420a840d24ba5f9c68381850b924f3468c8469174e35543e281b8807f21dc0ad86970d3e4ce44598011082a103492e8d0707e600fc5d38089036a3e2a01fc69f2672093c0fe81ad08561a4401f8d1906f6079402e40539eb20432025c22d27f900e634f84952bb100be01c802f078e00c2021c40d002100e6003869f190500be01790d90c4e18f401c863d160500e620894710f06222446d81930452026a01bd77f24b206d4171803100520872012c4150fa20de451e803910521ebc4308f8c80371f8c6af4019aaca0032008c0070d3e0064012807f274e006c013805d006e587401888b300da017c213823104b22a24123815b0b2a2b0c432886111022244026804311ba00e405087b70dea43ac0299083009600441f595650a565fe43c580891f6d010e003802500fe017c2138247084a1a7c00c803715122b0c44884ff004e013442c837310c6010c44088610062056c2ca8259046201b4459801b00ba4e9cb0e8263119e)) (q (ReplayFast.packedGroup 4 0x49940af803e80171a7c004801316fa008c04f90c1014619dc00b95a12bb2119427a889d000204a43bb800f0c26228c50d89a31372002c04687b70f8601bc602802f0126164ca4e8f3d18f600ec0da864b07aa27fa005c69f0012004c5be8023013e4304051867710e2178c001c04318f5000600b869f0012004c5be8023013e1e1400081831f76028c0058c7f180a184c00a82110af611943148002802b0ff400480170f0a3eec44680390d3e003404c80970f9201ec0738017225e078c6e2846d00b5004e34f80090046027c00980a3002a323c127801710f6261463f80190f0a00e474287d328d647f460281570292003404c87c9222e02440f184428033002400980a30d3e00546478023013e005c4c28c7f0c26075c53381290eee006cad0877f0132006405386290409006e004869f002a323c3bb80130146008c04f8017130a31fc30981d714ce576445180a72c82026200cc7770012028c00b80230d3e1bdcad080190132158405390911146402444096952f360aaa00ac009004600aa004c3c70011004e0118edb013d004634f8027081a31ec45a887b005200444c68bb901323224334853316f90026004948b21b20f1434f863d0c6218dc3c193f50f0e2c240058b0d160e290c14287bf15f603fc9b640118022105401080708013) (ReplayFast.packedGroup 3 0x700121a7c011809f00023d6464740018d3e00240098b7d10e2227400b80010252002c006809904fe00146028159116a000a002c69f0012001463f889d000204a400b887b0046027c3ed800f005e3e9c05186130021003e0028009113a0004094869f001602643e0801316fa19f400b877710e2008c04f88b3001e09749fe93e506da0de400a92b500961ab427f40158aba15cc977840907ee31ea007c6410d262632002c0170016003413f869f0132002444e8001025221c40098b7d0046027c0669669005e22cc0ac8c05000a04fc016400b802e1a7c0048023013e43040058c7f019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42490 : (runProg 6 (evenMask 217) (s42490,get4 s42490 0) p42490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h64 h69 h84 h94 h96 h100 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42490 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z2863,Z7307,(R u1 Z4 1)⟩,⟨(R Z703 u94 94),Z3827,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5052,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2240,Z5772,Z2240,Z2240⟩⟩,⟨⟨Z270,Z3018,Z7822,Z270⟩,⟨(R u20 Z875 20),(R Z4342 u27 27),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1790 u36 36),(R Z5318 u27 27),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2380 126),Z6183,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u65 Z430 65),Z3380,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1067,(R Z4804 u27 27),Z1067,Z1067⟩,⟨Z1936,(R Z5426 u27 27),Z1936,Z1936⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u28 Z558 28),Z3649,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1231 u84 84),Z4941,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2071,Z5552,Z2071,Z2071⟩,⟨(R u100 Z2698 100),Z7051,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2907,Z7484,(R u65 Z26 65)⟩,⟨(R u71 Z740 71),Z3862,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1640 96),(R Z5213 u27 27),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2272,Z5800,Z2272,Z2272⟩⟩,⟨⟨(R u7 Z309 7),(R u28 Z3091 28),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z915,Z4582,Z915,Z915⟩,⟨(R u100 Z1851 100),Z5337,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2427 u63 63),Z6718,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z476,Z3445,Z476,Z476⟩,⟨Z1100,Z4851,Z1100,Z1100⟩,⟨Z1966,(R Z5467 u27 27),Z1966,Z1966⟩,⟨Z2608,Z6867,Z2608,Z2608⟩⟩,⟨⟨Z585,Z3707,Z585,Z585⟩,⟨Z1313,(R Z4961 u27 27),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z5575,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2755,Z7096,Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z2937 57),Z7576,(R u65 Z63 65)⟩,⟨Z785,(R Z3991 u27 27),Z785,Z785⟩,⟨(R u65 Z1701 65),Z5262,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2295,Z5830,Z2295,Z2295⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u62 Z3192 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u20 Z974 20),Z4715,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1867 100),Z5382,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2454,Z6752,Z2454,Z2454⟩⟩,⟨⟨Z492,Z3503,Z492,Z492⟩,⟨(R Z1128 u94 94),Z4870,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5485 u27 27),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2645,Z6893,Z2645,Z2645⟩⟩,⟨⟨Z629,Z3741,Z629,Z629⟩,⟨(R Z1392 u92 92),Z5008,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2177,Z5725,Z2177,Z2177⟩,⟨(R u62 Z2786 62),Z7189,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2955 121),Z7628,(R u71 (R u65 Z126 65) 71)⟩,⟨Z806,(R Z4194 u27 27),Z806,Z806⟩,⟨Z1746,Z5290,Z1746,Z1746⟩,⟨(R Z2344 u125 125),Z5858,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z3319,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4775,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1905,Z5403,Z1905,Z1905⟩,⟨Z2493,Z6789,Z2493,Z2493⟩⟩,⟨⟨Z541,Z3594,Z541,Z541⟩,⟨(R u71 Z1167 71),Z4896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,(R Z5506 u27 27),Z2044,Z2044⟩,⟨Z2665,Z6925,Z2665,Z2665⟩⟩,⟨⟨Z658,Z3784,Z658,Z658⟩,⟨Z1484,Z5030,Z1484,Z1484⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨Z2825,Z7226,Z2825,Z2825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z2868 127),Z7341,(R u1 Z12 1)⟩,⟨(R u7 Z710 7),Z3831,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1581 96),Z5197,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2245,Z5779,Z2245,Z2245⟩⟩,⟨⟨Z289,(R u127 (R u121 Z3045 121) 127),Z7832,Z289⟩,⟨Z882,(R Z4354 u27 27),Z882,Z882⟩,⟨(R u100 Z1794 100),(R Z5322 u27 27),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2388 126),Z6354,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z444,Z3386,Z444,Z444⟩,⟨(R Z1074 u69 69),(R Z4808 u27 27),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1949,(R Z5454 u27 27),Z1949,Z1949⟩,⟨Z2556,Z6818,Z2556,Z2556⟩⟩,⟨⟨(R u28 Z562 28),Z3665,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1268 121),Z4946,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2075 100),Z5559,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u100 Z2709 100),Z7061,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2916,Z7493,(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z3873,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5217 u27 27),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u100 Z2277 100),Z5811,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3119 u92 92) u128 128),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z924 20),Z4614,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1855 100),Z5366,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2431,Z6725,Z2431,Z2431⟩⟩,⟨⟨Z480,Z3451,Z480,Z480⟩,⟨Z1105,Z4856,Z1105,Z1105⟩,⟨Z1972,(R Z5471 u27 27),Z1972,Z1972⟩,⟨Z2613,Z6878,Z2613,Z2613⟩⟩,⟨⟨(R Z595 u92 92),Z3713,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1339 u94 94),Z4969,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2131,Z5581,Z2131,Z2131⟩,⟨Z2764,Z7143,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z2941 57),Z7584,(R u65 Z67 65)⟩,⟨Z791,Z4018,Z791,Z791⟩,⟨Z1712,Z5268,Z1712,Z1712⟩,⟨Z2319,Z5838,Z2319,Z2319⟩⟩,⟨⟨(R u7 Z339 7),(R u126 Z3205 126),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4737,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1871,Z5388,Z1871,Z1871⟩,⟨Z2472,Z6758,Z2472,Z2472⟩⟩,⟨⟨(R Z514 u27 27),Z3522,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u7 Z1137 7),Z4876,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z5490 u27 27),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2651,Z6897,Z2651,Z2651⟩⟩,⟨⟨Z641,Z3758,Z641,Z641⟩,⟨(R u28 Z1410 28),Z5013,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2186,Z5732,Z2186,Z2186⟩,⟨(R u62 Z2792 62),Z7200,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z2962 121),Z7676,(R Z163 u36 36)⟩,⟨(R u1 Z823 1),(R Z4254 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1752 100),Z5296,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2348,Z5869,Z2348,Z2348⟩⟩,⟨⟨Z386,Z3328,Z386,Z386⟩,⟨Z1038,Z4785,Z1038,Z1038⟩,⟨Z1914,Z5408,Z1914,Z1914⟩,⟨(R Z2505 u128 128),Z6795,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z546,Z3609,Z546,Z546⟩,⟨(R u71 Z1174 71),Z4921,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u36 36),Z5535,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u20 Z2670 20),Z6939,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z676,Z3799,Z676,Z676⟩,⟨(R (R Z1495 u94 94) u125 125),Z5034,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2223,Z5758,Z2223,Z2223⟩,⟨(R Z2849 u63 63),Z7266,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2884,Z7390,(R u1 Z16 1)⟩,⟨(R u7 Z719 7),Z3839,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5201,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2252,Z5786,Z2252,Z2252⟩⟩,⟨⟨(R Z294 u69 69),(R u127 (R u121 Z3055 121) 127),Z7844,(R Z294 u69 69)⟩,⟨Z907,Z4413,Z907,Z907⟩,⟨Z1805,Z5329,Z1805,Z1805⟩,⟨(R u126 Z2394 126),Z6682,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨Z1078,Z4815,Z1078,Z1078⟩,⟨Z1954,(R Z5458 u27 27),Z1954,Z1954⟩,⟨Z2582,Z6834,Z2582,Z2582⟩⟩,⟨⟨(R u28 Z566 28),Z3675,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1276 121),Z4950,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z5564,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2735,Z7075,Z2735,Z2735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2925 u128 128),Z7505,(R u1 Z37 1)⟩,⟨Z758,Z3877,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5224,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u100 Z2282 100),Z5818,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨(R u71 Z321 71),(R u62 (R u57 Z3129 57) 62),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z964 u84 84),Z4666,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1859 100),Z5373,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2438,Z6733,Z2438,Z2438⟩⟩,⟨⟨Z484,Z3458,Z484,Z484⟩,⟨Z1114,Z4861,Z1114,Z1114⟩,⟨Z1976,(R Z5476 u27 27),Z1976,Z1976⟩,⟨Z2629,Z6884,Z2629,Z2629⟩⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,⟨Z1381,Z4974,Z1381,Z1381⟩,⟨Z2157,Z5710,Z2157,Z2157⟩,⟨(R Z2770 u125 125),Z7158,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z2945 57),Z7607,(R u65 Z71 65)⟩,⟨Z797,Z4034,Z797,Z797⟩,⟨Z1732,Z5274,Z1732,Z1732⟩,⟨Z2323,Z5844,Z2323,Z2323⟩⟩,⟨⟨(R u7 Z343 7),(R u127 Z3255 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z982 20),Z4744,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1894,Z5393,Z1894,Z1894⟩,⟨(R Z2480 u64 64),Z6762,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z519 u27 27),Z3531,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u7 Z1145 7),Z4885,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5495 u27 27),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2657,Z6901,Z2657,Z2657⟩⟩,⟨⟨(R Z649 u69 69),Z3762,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1455,Z5017,Z1455,Z1455⟩,⟨Z2194,Z5736,Z2194,Z2194⟩,⟨(R u126 Z2807 126),Z7216,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u57 Z2966 57) 62),Z7721,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z847 65),Z4295,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z5303,Z1756,Z1756⟩,⟨(R u62 Z2358 62),Z5977,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u1 Z398 1),Z3352,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1051,Z4792,Z1051,Z1051⟩,⟨(R Z1922 u69 69),Z5413,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2512 57),Z6802,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z550,Z3613,Z550,Z550⟩,⟨(R Z1206 u32 32),Z4928,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2059,Z5542,Z2059,Z2059⟩,⟨Z2677,Z6976,Z2677,Z2677⟩⟩,⟨⟨Z680,Z3806,Z680,Z680⟩,⟨(R Z1499 u125 125),Z5039,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2232,Z5763,Z2232,Z2232⟩,⟨(R u127 Z2853 127),Z7281,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2899 u64 64),Z7442,(R u65 Z21 65)⟩,⟨(R u7 Z725 7),Z3858,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),Z5206,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2261,Z5794,Z2261,Z2261⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z3059 121),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z911 u84 84),Z4546,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1847 100),Z5333,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2403,Z6713,Z2403,Z2403⟩⟩,⟨⟨Z469,Z3428,Z469,Z469⟩,⟨Z1084,Z4819,Z1084,Z1084⟩,⟨Z1959,(R Z5462 u27 27),Z1959,Z1959⟩,⟨Z2599,Z6857,Z2599,Z2599⟩⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,⟨Z1282,(R Z4957 u27 27),Z1282,Z1282⟩,⟨(R u121 Z2115 121),Z5570,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2744,Z7089,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2930 u128 128),Z7562,(R u1 Z42 1)⟩,⟨Z773,Z3939,Z773,Z773⟩,⟨(R u65 Z1694 65),Z5230,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u100 Z2286 100),Z5824,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R u71 Z329 71),(R u62 Z3182 62),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z969,Z4699,Z969,Z969⟩,⟨(R u100 Z1863 100),Z5377,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2443 127),Z6748,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z488,Z3472,Z488,Z488⟩,⟨(R Z1123 u94 94),Z4865,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5481 u27 27),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2635,Z6888,Z2635,Z2635⟩⟩,⟨⟨Z621,Z3735,Z621,Z621⟩,⟨(R Z1388 u92 92),Z5002,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2166,Z5715,Z2166,Z2166⟩,⟨(R u62 Z2777 62),Z7175,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2949 121),Z7622,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z801 96),Z4086,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1740 100),Z5282,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2334,Z5850,Z2334,Z2334⟩⟩,⟨⟨(R u71 Z363 71),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z986 20),Z4768,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1899,Z5398,Z1899,Z1899⟩,⟨Z2485,Z6780,Z2485,Z2485⟩⟩,⟨⟨Z529,Z3570,Z529,Z529⟩,⟨(R u71 Z1158 71),Z4891,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z5500 u27 27),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2661,Z6912,Z2661,Z2661⟩⟩,⟨⟨Z653,Z3778,Z653,Z653⟩,⟨Z1470,Z5022,Z1470,Z1470⟩,⟨Z2207,Z5743,Z2207,Z2207⟩,⟨(R u126 Z2815 126),Z7221,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩⟩,⟨⟨⟨Z247,(R u126 (R u121 Z2992 121) 126),Z7785,Z247⟩,⟨(R u65 Z854 65),(R Z4326 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨(R u62 Z2365 62),Z6031,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u65 Z422 65),Z3372,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1058,Z4797,Z1058,Z1058⟩,⟨Z1928,(R Z5422 u27 27),Z1928,Z1928⟩,⟨(R u121 Z2538 121),Z6807,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u28 Z554 28),Z3642,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1222 96),Z4934,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2067 100),Z5547,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2687 u36 36),Z7032,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z696,Z3822,Z696,Z696⟩,⟨(R u62 Z1518 62),Z5044,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2236,Z5768,Z2236,Z2236⟩,⟨Z2857,Z7292,Z2857,Z2857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2864,Z7321,(R u1 Z5 1)⟩,⟨(R Z704 u94 94),Z3828,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1578 u27 27) u32 32) u63 63),Z5054,(R (R (R Z1578 u27 27) u32 32) u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63)⟩,⟨Z2241,Z5775,Z2241,Z2241⟩⟩,⟨⟨Z285,(R u57 Z3020 57),Z7825,Z285⟩,⟨(R u20 Z877 20),(R Z4346 u27 27),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1791,(R Z5319 u27 27),Z1791,Z1791⟩,⟨(R u126 Z2382 126),Z6269,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u65 Z431 65),Z3382,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1070 u69 69),(R Z4805 u27 27),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1937,(R Z5427 u27 27),Z1937,Z1937⟩,⟨(R u121 Z2548 121),Z6815,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z559,Z3651,Z559,Z559⟩,⟨Z1235,Z4942,Z1235,Z1235⟩,⟨Z2072,Z5553,Z2072,Z2072⟩,⟨(R u100 Z2700 100),Z7054,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2908,Z7488,(R u65 Z27 65)⟩,⟨(R u71 Z742 71),Z3863,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5214 u27 27),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u100 Z2273 100),Z5803,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3092 u64 64),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z916 u84 84),Z4594,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1852 100),Z5338,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2428,Z6719,Z2428,Z2428⟩⟩,⟨⟨Z477,Z3446,Z477,Z477⟩,⟨Z1101,Z4852,Z1101,Z1101⟩,⟨Z1968,(R Z5468 u27 27),Z1968,Z1968⟩,⟨Z2610,Z6869,Z2610,Z2610⟩⟩,⟨⟨Z590,Z3708,Z590,Z590⟩,⟨Z1322,(R Z4962 u27 27),Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z5577,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2757,Z7105,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z2938 57),Z7580,(R u65 Z64 65)⟩,⟨(R u96 Z787 96),Z4006,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1703 65),Z5264,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2310,Z5832,Z2310,Z2310⟩⟩,⟨⟨Z334,(R u62 Z3193 62),Z334,Z334⟩,⟨(R u28 (R u20 Z975 20) 28),Z4722,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u100 Z1868 100),Z5383,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2459,Z6753,Z2459,Z2459⟩⟩,⟨⟨Z493,Z3505,Z493,Z493⟩,⟨Z1129,Z4872,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z5486 u27 27),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2646,Z6894,Z2646,Z2646⟩⟩,⟨⟨Z631,Z3754,Z631,Z631⟩,⟨Z1393,Z5009,Z1393,Z1393⟩,⟨Z2180,Z5726,Z2180,Z2180⟩,⟨(R u62 Z2787 62),Z7194,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2956 121),Z7632,(R u71 (R u65 Z127 65) 71)⟩,⟨Z811,Z4235,Z811,Z811⟩,⟨(R u100 Z1749 100),Z5292,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2345 u125 125),Z5860,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z3321,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1023,Z4777,Z1023,Z1023⟩,⟨Z1908,Z5404,Z1908,Z1908⟩,⟨(R Z2501 u128 128),Z6791,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z543,Z3595,Z543,Z543⟩,⟨(R u71 Z1169 71),Z4898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2050,Z5532,Z2050,Z2050⟩,⟨Z2666,Z6926,Z2666,Z2666⟩⟩,⟨⟨Z663,Z3786,Z663,Z663⟩,⟨Z1485,Z5031,Z1485,Z1485⟩,⟨Z2219,Z5754,Z2219,Z2219⟩,⟨Z2826,Z7236,Z2826,Z2826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z2869 127),Z7346,(R u1 Z13 1)⟩,⟨(R u7 Z713 7),Z3833,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1582 96),Z5198,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2246,Z5781,Z2246,Z2246⟩⟩,⟨⟨Z291,(R u121 Z3046 121),Z7835,Z291⟩,⟨Z895,(R Z4358 u27 27),Z895,Z895⟩,⟨(R u100 Z1796 100),(R Z5323 u27 27),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2390 126),Z6395,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z452,Z3388,Z452,Z452⟩,⟨(R Z1075 u69 69),(R Z4809 u27 27),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1951,(R Z5455 u27 27),Z1951,Z1951⟩,⟨Z2560,Z6827,Z2560,Z2560⟩⟩,⟨⟨(R u28 Z563 28),Z3666,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1270 121),Z4947,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2076,Z5560,Z2076,Z2076⟩,⟨(R Z2714 u84 84),Z7064,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2917,Z7496,(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z749 71),Z3874,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5218 u27 27),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2278,Z5812,Z2278,Z2278⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3120 u92 92) u128 128),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z943 u27 27),Z4631,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u100 Z1856 100),Z5369,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2433 127),Z6726,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z481,Z3454,Z481,Z481⟩,⟨Z1106,Z4857,Z1106,Z1106⟩,⟨Z1973,(R Z5473 u27 27),Z1973,Z1973⟩,⟨Z2619,Z6879,Z2619,Z2619⟩⟩,⟨⟨(R Z596 u92 92),Z3715,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1340 u92 92) u94 94),Z4971,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2136,Z5582,Z2136,Z2136⟩,⟨(R Z2766 u125 125),Z7146,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z2942 57),Z7585,(R u65 Z68 65)⟩,⟨(R u96 Z794 96),Z4026,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1718,Z5270,Z1718,Z1718⟩,⟨Z2320,Z5840,Z2320,Z2320⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z3207 126),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4740,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1879,Z5390,Z1879,Z1879⟩,⟨(R Z2475 u64 64),Z6759,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z515,Z3525,Z515,Z515⟩,⟨(R u7 Z1139 7),Z4881,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z5491 u27 27),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩⟩,⟨⟨Z644,Z3759,Z644,Z644⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5014,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2187,Z5733,Z2187,Z2187⟩,⟨(R u126 Z2800 126),Z7202,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R u121 Z2963 121),Z7680,(R u100 Z182 100)⟩,⟨(R u65 Z840 65),Z4274,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z5299,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 Z2351 62),Z5899,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨Z387,Z3335,Z387,Z387⟩,⟨Z1044,Z4788,Z1044,Z1044⟩,⟨(R Z1919 u69 69),Z5409,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2506 u128 128),Z6798,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z547,Z3610,Z547,Z547⟩,⟨(R u71 Z1175 71),(R Z4922 u27 27),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u36 36),Z5536,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2671,Z6944,Z2671,Z2671⟩⟩,⟨⟨Z677,Z3801,Z677,Z677⟩,⟨(R (R Z1496 u94 94) u125 125),Z5036,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨(R Z2850 u63 63),Z7267,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2885,Z7393,(R u1 Z17 1)⟩,⟨(R u7 Z720 7),Z3840,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5203,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2254,Z5789,Z2254,Z2254⟩⟩,⟨⟨(R Z295 u69 69),(R u127 (R u121 Z3056 121) 127),Z7848,(R Z295 u69 69)⟩,⟨Z908,Z4414,Z908,Z908⟩,⟨Z1817,Z5330,Z1817,Z1817⟩,⟨Z2396,Z6683,Z2396,Z2396⟩⟩,⟨⟨Z461,Z3424,Z461,Z461⟩,⟨Z1079,Z4816,Z1079,Z1079⟩,⟨Z1955,(R Z5459 u27 27),Z1955,Z1955⟩,⟨Z2585,Z6835,Z2585,Z2585⟩⟩,⟨⟨Z573,Z3677,Z573,Z573⟩,⟨(R u121 Z1277 121),(R Z4952 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z5566,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2740,Z7080,Z2740,Z2740⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2926 u128 128),Z7508,(R u1 Z38 1)⟩,⟨Z759,Z3878,Z759,Z759⟩,⟨(R u1 Z1672 1),Z5225,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u100 Z2283 100),Z5819,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u71 Z322 71),(R u62 (R u57 Z3130 57) 62),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z966 u84 84),Z4675,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1860 100),Z5374,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2439 127),Z6734,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z485,Z3469,Z485,Z485⟩,⟨Z1115,Z4862,Z1115,Z1115⟩,⟨Z1977,(R Z5477 u27 27),Z1977,Z1977⟩,⟨Z2632,Z6885,Z2632,Z2632⟩⟩,⟨⟨Z606,Z3729,Z606,Z606⟩,⟨Z1384,Z4975,Z1384,Z1384⟩,⟨Z2159,Z5712,Z2159,Z2159⟩,⟨(R Z2771 u125 125),Z7165,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩⟩,⟨⟨⟨Z87,(R u57 Z2946 57),Z7612,Z87⟩,⟨(R u96 Z798 96),Z4038,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1734 u36 36),Z5275,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2325,Z5845,Z2325,Z2325⟩⟩,⟨⟨(R u7 Z344 7),(R u127 Z3256 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z983 20),Z4746,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1895,Z5394,Z1895,Z1895⟩,⟨Z2481,Z6763,Z2481,Z2481⟩⟩,⟨⟨Z522,Z3534,Z522,Z522⟩,⟨(R u7 Z1146 7),Z4886,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5496 u27 27),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2658,Z6904,Z2658,Z2658⟩⟩,⟨⟨(R Z650 u69 69),Z3763,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1461,Z5018,Z1461,Z1461⟩,⟨Z2196,Z5739,Z2196,Z2196⟩,⟨(R u126 Z2809 126),Z7218,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 (R u57 Z2970 57) 62),Z7725,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),Z4298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5305,Z1757,Z1757⟩,⟨(R u62 Z2360 62),Z5979,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u65 Z415 65),Z3353,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1053,Z4794,Z1053,Z1053⟩,⟨(R Z1923 u69 69),Z5415,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2516 57),Z6804,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z551,Z3620,Z551,Z551⟩,⟨(R u96 Z1210 96),Z4931,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u100 Z2061 100),Z5543,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u20 Z2679 20),Z7017,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z682,Z3808,Z682,Z682⟩,⟨(R u62 Z1507 62),Z5040,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2233,Z5764,Z2233,Z2233⟩,⟨Z2854,Z7285,Z2854,Z2854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2900 u64 64),Z7472,(R u65 Z22 65)⟩,⟨(R u71 Z733 71),Z3859,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),(R Z5208 u27 27),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2267 u36 36),Z5796,(R Z2267 u36 36),(R Z2267 u36 36)⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z3060 121),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z912 u84 84),Z4554,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1848 100),Z5334,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2423,Z6715,Z2423,Z2423⟩⟩,⟨⟨Z470,Z3430,Z470,Z470⟩,⟨Z1087,Z4820,Z1087,Z1087⟩,⟨Z1960,(R Z5464 u27 27),Z1960,Z1960⟩,⟨Z2602,Z6858,Z2602,Z2602⟩⟩,⟨⟨Z579,Z3691,Z579,Z579⟩,⟨Z1288,(R Z4958 u27 27),Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z5572,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2745,Z7090,Z2745,Z2745⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z2933 57),Z7566,(R u1 Z44 1)⟩,⟨(R Z779 u32 32),Z3955,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1695 65),Z5231,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2287,Z5825,Z2287,Z2287⟩⟩,⟨⟨(R u71 Z330 71),(R u62 Z3183 62),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z971 20),Z4703,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1864 100),Z5378,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2444 127),Z6749,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z489,Z3475,Z489,Z489⟩,⟨(R Z1124 u94 94),Z4866,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5482 u27 27),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2640,Z6889,Z2640,Z2640⟩⟩,⟨⟨Z625,Z3737,Z625,Z625⟩,⟨(R Z1389 u92 92),Z5004,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2167,Z5718,Z2167,Z2167⟩,⟨(R u62 Z2780 62),Z7176,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2951 121),Z7624,(R u7 (R u1 Z101 1) 7)⟩,⟨Z802,Z4103,Z802,Z802⟩,⟨(R u100 Z1741 100),Z5283,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2336,Z5854,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z364 71),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z4769 u27 27),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1900,Z5399,Z1900,Z1900⟩,⟨Z2487,Z6785,Z2487,Z2487⟩⟩,⟨⟨Z531,Z3589,Z531,Z531⟩,⟨(R u71 Z1161 71),Z4892,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z5501 u27 27),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2662,Z6915,Z2662,Z2662⟩⟩,⟨⟨Z654,Z3780,Z654,Z654⟩,⟨Z1471,Z5026,Z1471,Z1471⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨(R u126 Z2816 126),Z7222,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩⟩,⟨⟨⟨Z267,(R u126 (R u121 Z2996 121) 126),Z7789,Z267⟩,⟨(R u65 Z856 65),(R Z4330 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,(R Z5313 u27 27),Z1779,Z1779⟩,⟨(R u62 Z2367 62),Z6095,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u65 Z424 65),Z3373,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1060,(R Z4799 u27 27),Z1060,Z1060⟩,⟨Z1930,(R Z5423 u27 27),Z1930,Z1930⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z555,Z3644,Z555,Z555⟩,⟨(R u96 Z1223 96),Z4935,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 Z2068 100),Z5548,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2693,Z7038,Z2693,Z2693⟩⟩,⟨⟨(R Z699 u94 94),Z3823,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1519 62),Z5045,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2237,Z5769,Z2237,Z2237⟩,⟨(R u127 Z2859 127),Z7294,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z2865 127),Z7330,(R u1 Z7 1)⟩,⟨Z705,Z3829,Z705,Z705⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5193 u27 27),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2242,Z5776,Z2242,Z2242⟩⟩,⟨⟨Z287,(R u57 Z3021 57),Z7828,Z287⟩,⟨(R u20 Z879 20),(R Z4350 u27 27),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1792 100),(R Z5320 u27 27),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2384 126),Z6271,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z436,Z3384,Z436,Z436⟩,⟨(R Z1072 u69 69),(R Z4806 u27 27),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1945,(R Z5428 u27 27),Z1945,Z1945⟩,⟨(R u121 Z2550 121),Z6816,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u28 Z560 28),Z3661,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u57 Z1242 57),Z4944,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2073 100),Z5555,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u100 Z2704 100),Z7055,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2911,Z7489,(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z3866,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z5215 u27 27),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2275,Z5805,Z2275,Z2275⟩⟩,⟨⟨(R u7 Z314 7),Z3105,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z917,Z4603,Z917,Z917⟩,⟨(R u100 Z1853 100),Z5363,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2429,Z6720,Z2429,Z2429⟩⟩,⟨⟨Z478,Z3447,Z478,Z478⟩,⟨Z1102,Z4853,Z1102,Z1102⟩,⟨Z1969,(R Z5469 u27 27),Z1969,Z1969⟩,⟨Z2611,Z6875,Z2611,Z2611⟩⟩,⟨⟨(R Z593 u92 92),Z3710,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z4963 u27 27),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2126 121),Z5578,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2758,Z7116,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z2939 57),Z7582,(R u65 Z65 65)⟩,⟨Z788,Z4010,Z788,Z788⟩,⟨(R u65 Z1704 65),Z5265,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2316,Z5833,Z2316,Z2316⟩⟩,⟨⟨(R u7 Z336 7),(R (R u62 Z3194 62) u64 64),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z976 20),Z4734,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1869 100),Z5385,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2461,Z6756,Z2461,Z2461⟩⟩,⟨⟨Z500,Z3519,Z500,Z500⟩,⟨(R u7 Z1132 7),Z4873,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z5488 u27 27),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2648,Z6895,Z2648,Z2648⟩⟩,⟨⟨Z632,Z3756,Z632,Z632⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5010,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2183,Z5729,Z2183,Z2183⟩,⟨(R u62 Z2789 62),Z7197,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z2957 121),Z7671,Z141⟩,⟨(R u1 Z814 1),Z4245,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),Z5293,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2346 u125 125),Z5864,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z3326,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1025,Z4782,Z1025,Z1025⟩,⟨Z1909,Z5405,Z1909,Z1909⟩,⟨(R Z2503 u128 128),Z6793,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z544,Z3596,Z544,Z544⟩,⟨(R u71 Z1171 71),Z4899,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),Z5533,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2667,Z6929,Z2667,Z2667⟩⟩,⟨⟨Z664,Z3787,Z664,Z664⟩,⟨Z1487,Z5032,Z1487,Z1487⟩,⟨Z2220,Z5755,Z2220,Z2220⟩,⟨Z2832,Z7246,Z2832,Z2832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2874,Z7350,(R u1 Z14 1)⟩,⟨(R u7 Z714 7),Z3835,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5199,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2248,Z5783,Z2248,Z2248⟩⟩,⟨⟨Z292,(R u121 Z3047 121),Z7838,Z292⟩,⟨Z897,(R Z4362 u27 27),Z897,Z897⟩,⟨(R u100 Z1797 100),(R Z5324 u27 27),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2391 126),Z6443,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z453,Z3390,Z453,Z453⟩,⟨Z1076,(R Z4810 u27 27),Z1076,Z1076⟩,⟨Z1952,(R Z5456 u27 27),Z1952,Z1952⟩,⟨Z2576,Z6832,Z2576,Z2576⟩⟩,⟨⟨Z564,Z3670,Z564,Z564⟩,⟨(R u121 Z1271 121),Z4948,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z5562,Z2080,Z2080⟩,⟨Z2719,Z7066,Z2719,Z2719⟩⟩⟩,⟨⟨⟨Z35,Z2920,Z7498,Z35⟩,⟨(R u71 Z751 71),Z3875,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5219 u27 27),Z1659,Z1659⟩,⟨(R u100 Z2279 100),Z5814,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3121 u92 92),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z958,Z4642,Z958,Z958⟩,⟨(R u100 Z1857 100),Z5370,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2435 127),Z6731,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z482,Z3455,Z482,Z482⟩,⟨Z1108,Z4859,Z1108,Z1108⟩,⟨Z1974,(R Z5474 u27 27),Z1974,Z1974⟩,⟨Z2620,Z6880,Z2620,Z2620⟩⟩,⟨⟨(R Z597 u92 92),Z3716,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1378,Z4972,Z1378,Z1378⟩,⟨Z2151,Z5584,Z2151,Z2151⟩,⟨(R Z2767 u125 125),Z7147,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z2943 57),Z7586,(R u65 Z69 65)⟩,⟨Z795,Z4030,Z795,Z795⟩,⟨Z1720,Z5271,Z1720,Z1720⟩,⟨Z2321,Z5841,Z2321,Z2321⟩⟩,⟨⟨(R u7 Z341 7),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z980 20),Z4741,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1885,Z5391,Z1885,Z1885⟩,⟨(R Z2477 u64 64),Z6760,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z3527,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u7 Z1141 7),Z4883,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z5492 u27 27),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2655,Z6899,Z2655,Z2655⟩⟩,⟨⟨(R Z646 u69 69),Z3760,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1447,Z5015,Z1447,Z1447⟩,⟨Z2188,Z5734,Z2188,Z2188⟩,⟨(R u126 Z2803 126),Z7213,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R u121 Z2964 121) u125 125),Z7683,(R u100 Z185 100)⟩,⟨(R u65 Z843 65),Z4282,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z5300,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2354 62),Z5907,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u1 Z389 1),Z3337,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,Z4789,Z1046,Z1046⟩,⟨(R Z1920 u69 69),Z5410,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2507,Z6799,Z2507,Z2507⟩⟩,⟨⟨Z548,Z3611,Z548,Z548⟩,⟨Z1182,Z4923,Z1182,Z1182⟩,⟨(R u100 Z2057 100),Z5539,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u20 Z2673 20),Z6946,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z678,Z3803,Z678,Z678⟩,⟨(R (R Z1497 u94 94) u125 125),Z5037,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2226,Z5761,Z2226,Z2226⟩,⟨(R Z2851 u63 63),Z7276,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2888,Z7398,(R u1 Z18 1)⟩,⟨(R u7 Z722 7),Z3841,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5204,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2255,Z5790,Z2255,Z2255⟩⟩,⟨⟨(R Z296 u69 69),(R u127 (R u121 Z3057 121) 127),Z7849,(R Z296 u69 69)⟩,⟨Z909,Z4535,Z909,Z909⟩,⟨(R u100 Z1845 100),Z5331,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2401,Z6695,Z2401,Z2401⟩⟩,⟨⟨Z466,Z3425,Z466,Z466⟩,⟨Z1081,Z4817,Z1081,Z1081⟩,⟨Z1956,(R Z5460 u27 27),Z1956,Z1956⟩,⟨Z2586,Z6837,Z2586,Z2586⟩⟩,⟨⟨Z574,Z3679,Z574,Z574⟩,⟨(R u121 Z1279 121),(R Z4955 u27 27),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z5568,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2741,Z7084,Z2741,Z2741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2928 u128 128),Z7520,(R u1 Z39 1)⟩,⟨Z769,Z3879,Z769,Z769⟩,⟨(R u65 Z1689 65),Z5228,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2284,Z5821,Z2284,Z2284⟩⟩,⟨⟨(R u71 Z327 71),(R u62 (R u57 Z3131 57) 62),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z967 u84 84),Z4686,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1861 100),Z5375,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2440,Z6744,Z2440,Z2440⟩⟩,⟨⟨Z486,Z3470,Z486,Z486⟩,⟨Z1118,Z4863,Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z5478 u27 27),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2633,Z6886,Z2633,Z2633⟩⟩,⟨⟨Z609,Z3732,Z609,Z609⟩,⟨Z1385,Z4976,Z1385,Z1385⟩,⟨Z2161,Z5713,Z2161,Z2161⟩,⟨Z2772,Z7168,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2947 57),Z7613,(R u7 (R u1 Z89 1) 7)⟩,⟨Z799,Z4042,Z799,Z799⟩,⟨(R Z1735 u36 36),Z5277,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2330,Z5847,Z2330,Z2330⟩⟩,⟨⟨(R u71 Z361 71),(R u127 Z3257 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4748,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1897,Z5395,Z1897,Z1897⟩,⟨Z2482,Z6764,Z2482,Z2482⟩⟩,⟨⟨Z523,Z3550,Z523,Z523⟩,⟨(R u7 Z1148 7),Z4887,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z5497 u27 27),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2659,Z6909,Z2659,Z2659⟩⟩,⟨⟨(R Z651 u69 69),Z3775,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1464,Z5019,Z1464,Z1464⟩,⟨Z2198,Z5740,Z2198,Z2198⟩,⟨(R u126 Z2812 126),Z7219,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u62 (R u57 Z2971 57) 62),Z7728,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),Z4306,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5307,Z1758,Z1758⟩,⟨(R u62 Z2362 62),Z6029,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u65 Z418 65),Z3355,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1054,Z4795,Z1054,Z1054⟩,⟨Z1924,(R Z5420 u27 27),Z1924,Z1924⟩,⟨(R u57 Z2518 57),Z6805,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u28 Z552 28),Z3632,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1212,Z4932,Z1212,Z1212⟩,⟨(R u100 Z2062 100),Z5544,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u20 Z2681 20),Z7020,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z689,Z3809,Z689,Z689⟩,⟨(R u62 Z1509 62),Z5042,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2234,Z5765,Z2234,Z2234⟩,⟨Z2855,Z7288,Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2902 u64 64),Z7479,(R u65 Z23 65)⟩,⟨(R u71 Z736 71),Z3860,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1597 127),(R Z5211 u27 27),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2269,Z5798,Z2269,Z2269⟩⟩,⟨⟨(R u7 Z305 7),Z3071,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z913 u84 84),Z4562,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1849 100),Z5335,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2425 u63 63),Z6716,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z472,Z3441,Z472,Z472⟩,⟨Z1088,Z4822,Z1088,Z1088⟩,⟨Z1963,(R Z5465 u27 27),Z1963,Z1963⟩,⟨Z2605,Z6864,Z2605,Z2605⟩⟩,⟨⟨Z581,Z3692,Z581,Z581⟩,⟨(R u28 Z1291 28),(R Z4959 u27 27),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2119 121),Z5573,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2748,Z7091,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z2935 57),Z7567,(R u1 Z45 1)⟩,⟨Z780,Z3986,Z780,Z780⟩,⟨(R u65 Z1698 65),Z5232,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2288 100),Z5826,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨(R u71 Z331 71),(R u62 Z3190 62),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u20 Z972 20) 28),Z4713,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u100 Z1865 100),Z5379,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u127 Z2446 127),Z6750,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z490,Z3500,Z490,Z490⟩,⟨(R Z1126 u94 94),Z4868,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5483 u27 27),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2643,Z6890,Z2643,Z2643⟩⟩,⟨⟨Z626,Z3738,Z626,Z626⟩,⟨(R Z1390 u92 92),Z5005,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2169,Z5722,Z2169,Z2169⟩,⟨(R u62 Z2781 62),Z7177,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2952 121),Z7625,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z803 96),Z4114,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1743,Z5288,Z1743,Z1743⟩,⟨Z2339,Z5855,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z365 71),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4773,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1902,Z5400,Z1902,Z1902⟩,⟨Z2489,Z6786,Z2489,Z2489⟩⟩,⟨⟨Z535,Z3591,Z535,Z535⟩,⟨(R u71 Z1163 71),Z4894,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z5503 u27 27),Z2030,Z2030⟩,⟨Z2663,Z6919,Z2663,Z2663⟩⟩,⟨⟨Z655,Z3782,Z655,Z655⟩,⟨Z1472,Z5027,Z1472,Z1472⟩,⟨Z2212,Z5747,Z2212,Z2212⟩,⟨(R u126 Z2818 126),Z7224,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩,⟨⟨⟨Z268,(R u126 (R u121 Z2997 121) 126),Z7792,Z268⟩,⟨Z859,(R Z4334 u27 27),Z859,Z859⟩,⟨(R Z1787 u36 36),(R Z5316 u27 27),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2368 62),Z6155,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u65 Z427 65),Z3375,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1062,(R Z4802 u27 27),Z1062,Z1062⟩,⟨Z1931,(R Z5424 u27 27),Z1931,Z1931⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u28 Z556 28),Z3645,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1224,(R Z4937 u27 27),Z1224,Z1224⟩,⟨(R u100 Z2069 100),Z5549,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2694,Z7040,Z2694,Z2694⟩⟩,⟨⟨(R Z701 u94 94),Z3824,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1520 62),Z5049,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2238,Z5770,Z2238,Z2238⟩,⟨(R u127 Z2860 127),Z7300,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z2866 127),Z7337,(R u1 Z10 1)⟩,⟨(R u7 Z707 7),Z3830,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1580 96),Z5194,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2243,Z5777,Z2243,Z2243⟩⟩,⟨⟨Z288,(R u57 Z3032 57),Z7830,Z288⟩,⟨(R u20 Z880 20),(R Z4351 u27 27),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 Z1793 100),(R Z5321 u27 27),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2386 126),Z6342,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z440,Z3385,Z440,Z440⟩,⟨(R Z1073 u69 69),(R Z4807 u27 27),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1948,(R Z5429 u27 27),Z1948,Z1948⟩,⟨(R u121 Z2551 121),Z6817,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z561,Z3663,Z561,Z561⟩,⟨(R u121 Z1265 121),Z4945,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2074 100),Z5557,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u100 Z2706 100),Z7060,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2914,Z7490,(R u65 Z32 65)⟩,⟨(R u71 Z746 71),Z3868,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z5216 u27 27),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R u100 Z2276 100),Z5809,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3118 u128 128),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z921 20),Z4610,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1854 100),Z5365,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2430 127),Z6723,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z479,Z3449,Z479,Z479⟩,⟨Z1103,Z4855,Z1103,Z1103⟩,⟨Z1971,(R Z5470 u27 27),Z1971,Z1971⟩,⟨Z2612,Z6877,Z2612,Z2612⟩⟩,⟨⟨Z594,Z3712,Z594,Z594⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z4964 u27 27),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2128 121),Z5579,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2761,Z7126,Z2761,Z2761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z2940 57),Z7583,(R u65 Z66 65)⟩,⟨(R u96 Z790 96),Z4014,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1706,Z5266,Z1706,Z1706⟩,⟨Z2318,Z5835,Z2318,Z2318⟩⟩,⟨⟨(R u7 Z338 7),(R u126 Z3204 126),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z977 20),(R Z4736 u27 27),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z1870 100),Z5386,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2463,Z6757,Z2463,Z2463⟩⟩,⟨⟨Z506,Z3521,Z506,Z506⟩,⟨(R u7 Z1135 7),Z4874,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5489 u27 27),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2649,Z6896,Z2649,Z2649⟩⟩,⟨⟨Z635,Z3757,Z635,Z635⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5012,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2185,Z5730,Z2185,Z2185⟩,⟨(R u62 Z2790 62),Z7198,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R u121 Z2961 121),Z7674,(R u20 Z155 20)⟩,⟨(R u1 Z817 1),(R Z4253 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1751 100),Z5295,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2347 u125 125),Z5866,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z3327,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1032,(R Z4784 u27 27),Z1032,Z1032⟩,⟨Z1911,Z5406,Z1911,Z1911⟩,⟨(R Z2504 u128 128),Z6794,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z545,Z3606,Z545,Z545⟩,⟨(R u71 Z1172 71),Z4901,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u36 36),Z5534,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2668,Z6933,Z2668,Z2668⟩⟩,⟨⟨Z675,Z3789,Z675,Z675⟩,⟨Z1490,Z5033,Z1490,Z1490⟩,⟨Z2222,Z5757,Z2222,Z2222⟩,⟨Z2848,Z7263,Z2848,Z2848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2878,Z7381,(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z3837,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1585 96),Z5200,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2249,Z5784,Z2249,Z2249⟩⟩,⟨⟨Z293,(R u121 Z3048 121),Z7842,Z293⟩,⟨Z899,Z4403,Z899,Z899⟩,⟨(R u100 Z1799 100),(R Z5325 u27 27),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2393 126),Z6681,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z456,Z3413,Z456,Z456⟩,⟨Z1077,(R Z4811 u27 27),Z1077,Z1077⟩,⟨Z1953,(R Z5457 u27 27),Z1953,Z1953⟩,⟨Z2581,Z6833,Z2581,Z2581⟩⟩,⟨⟨(R u28 Z565 28),Z3672,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1274 121),Z4949,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨Z2729,Z7069,Z2729,Z2729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2923,Z7499,(R u1 Z36 1)⟩,⟨Z754,Z3876,Z754,Z754⟩,⟨(R u1 Z1663 1),(R Z5220 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2281,Z5817,Z2281,Z2281⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3123 u92 92) u128 128),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z961,Z4655,Z961,Z961⟩,⟨(R u100 Z1858 100),Z5371,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z2437 127),Z6732,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z483,Z3456,Z483,Z483⟩,⟨Z1109,Z4860,Z1109,Z1109⟩,⟨Z1975,(R Z5475 u27 27),Z1975,Z1975⟩,⟨Z2623,Z6881,Z2623,Z2623⟩⟩,⟨⟨(R Z598 u92 92),Z3718,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1379,Z4973,Z1379,Z1379⟩,⟨Z2154,Z5709,Z2154,Z2154⟩,⟨(R Z2769 u125 125),Z7156,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z2944 57),Z7587,(R u65 Z70 65)⟩,⟨(R u96 Z796 96),Z4031,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1729,Z5273,Z1729,Z1729⟩,⟨Z2322,Z5843,Z2322,Z2322⟩⟩,⟨⟨(R u7 Z342 7),(R u127 Z3254 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u20 Z981 20) 28),Z4742,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1893,Z5392,Z1893,Z1893⟩,⟨(R Z2478 u64 64),Z6761,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z518 u27 27),Z3530,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u7 Z1143 7),Z4884,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z5494 u27 27),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2656,Z6900,Z2656,Z2656⟩⟩,⟨⟨(R Z647 u69 69),Z3761,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1453,Z5016,Z1453,Z1453⟩,⟨Z2189,Z5735,Z2189,Z2189⟩,⟨(R u126 Z2806 126),Z7215,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z2965,Z7716,(R Z188 u84 84)⟩,⟨(R u65 Z845 65),Z4286,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5301,Z1755,Z1755⟩,⟨(R u62 Z2356 62),Z5931,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u1 Z392 1),Z3351,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1049,Z4790,Z1049,Z1049⟩,⟨(R Z1921 u69 69),Z5412,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2509 57),Z6801,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u28 Z549 28),Z3612,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u20 Z1195 20),Z4927,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2058,Z5540,Z2058,Z2058⟩,⟨(R u20 Z2675 20),Z6960,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z679,Z3805,Z679,Z679⟩,⟨(R (R Z1498 u94 94) u125 125),Z5038,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2228,Z5762,Z2228,Z2228⟩,⟨Z2852,Z7278,Z2852,Z2852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2897,Z7418,(R u65 Z19 65)⟩,⟨(R u7 Z723 7),Z3854,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1592 127),Z5205,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2258,Z5793,Z2258,Z2258⟩⟩,⟨⟨(R Z297 u69 69),(R u121 Z3058 121),Z7851,(R Z297 u69 69)⟩,⟨Z910,Z4545,Z910,Z910⟩,⟨(R u100 Z1846 100),Z5332,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2402,Z6702,Z2402,Z2402⟩⟩,⟨⟨Z467,Z3427,Z467,Z467⟩,⟨Z1082,Z4818,Z1082,Z1082⟩,⟨Z1957,(R Z5461 u27 27),Z1957,Z1957⟩,⟨Z2596,Z6838,Z2596,Z2596⟩⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,⟨(R u121 Z1280 121),(R Z4956 u27 27),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z5569,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2743,Z7088,Z2743,Z2743⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2929 u128 128),Z7550,(R u1 Z40 1)⟩,⟨Z771,Z3881,Z771,Z771⟩,⟨(R u65 Z1692 65),Z5229,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u100 Z2285 100),Z5823,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨(R u71 Z328 71),(R u62 Z3181 62),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z968 u84 84),Z4695,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1862 100),Z5376,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u127 Z2441 127),Z6746,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z487,Z3471,Z487,Z487⟩,⟨Z1121,Z4864,Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5479 u27 27),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2634,Z6887,Z2634,Z2634⟩⟩,⟨⟨Z620,Z3733,Z620,Z620⟩,⟨Z1387,Z4977,Z1387,Z1387⟩,⟨Z2162,Z5714,Z2162,Z2162⟩,⟨(R u62 Z2774 62),Z7170,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2948 57),Z7621,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z800 96),(R Z4062 u27 27),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1739 100),Z5278,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2332,Z5848,Z2332,Z2332⟩⟩,⟨⟨(R u71 Z362 71),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4749,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1898,Z5397,Z1898,Z1898⟩,⟨Z2484,Z6774,Z2484,Z2484⟩⟩,⟨⟨Z525,Z3566,Z525,Z525⟩,⟨(R u7 Z1149 7),Z4890,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5499 u27 27),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2660,Z6911,Z2660,Z2660⟩⟩,⟨⟨Z652,Z3776,Z652,Z652⟩,⟨Z1469,Z5021,Z1469,Z1469⟩,⟨Z2200,Z5741,Z2200,Z2200⟩,⟨(R u126 Z2813 126),Z7220,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u62 (R u57 Z2972 57) 62),Z7780,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),(R Z4314 u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5308,Z1763,Z1763⟩,⟨(R u62 Z2364 62),Z6030,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u65 Z421 65),Z3359,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1056,Z4796,Z1056,Z1056⟩,⟨Z1925,(R Z5421 u27 27),Z1925,Z1925⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z553,Z3635,Z553,Z553⟩,⟨(R u96 Z1217 96),Z4933,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2064,Z5545,Z2064,Z2064⟩,⟨(R u20 Z2684 20),Z7029,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z691,Z3820,Z691,Z691⟩,⟨(R u62 Z1510 62),Z5043,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2235,Z5766,Z2235,Z2235⟩,⟨(R u127 Z2856 127),Z7290,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2904 u64 64),Z7481,(R u65 Z25 65)⟩,⟨(R u71 Z739 71),Z3861,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),(R Z5212 u27 27),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u100 Z2270 100),Z5799,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u7 Z306 7),(R u28 Z3081 28),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z914 u84 84),Z4571,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1850 100),Z5336,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2426 u63 63),Z6717,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z473,Z3443,Z473,Z473⟩,⟨Z1098,Z4824,Z1098,Z1098⟩,⟨Z1965,(R Z5466 u27 27),Z1965,Z1965⟩,⟨Z2607,Z6865,Z2607,Z2607⟩⟩,⟨⟨Z583,Z3696,Z583,Z583⟩,⟨(R u28 Z1302 28),(R Z4960 u27 27),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2121 121),Z5574,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2749,Z7092,Z2749,Z2749⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z2936 57),Z7573,(R u65 Z62 65)⟩,⟨(R Z783 u32 32),(R Z3990 u27 27),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1700 65),Z5233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2291,Z5828,Z2291,Z2291⟩⟩,⟨⟨(R u71 Z332 71),(R u62 Z3191 62),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z973 20),Z4714,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1866 100),Z5380,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2449,Z6751,Z2449,Z2449⟩⟩,⟨⟨Z491,Z3501,Z491,Z491⟩,⟨(R Z1127 u94 94),Z4869,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5484 u27 27),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2644,Z6892,Z2644,Z2644⟩⟩,⟨⟨Z628,Z3739,Z628,Z628⟩,⟨(R Z1391 u92 92),Z5006,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2171,Z5723,Z2171,Z2171⟩,⟨(R u62 Z2783 62),Z7186,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2953 121),Z7626,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z804 96),Z4190,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1744,Z5289,Z1744,Z1744⟩,⟨(R Z2342 u125 125),Z5857,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R u127 (R Z3263 u125 125) 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z989 20),Z4774,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1903,Z5401,Z1903,Z1903⟩,⟨Z2491,Z6788,Z2491,Z2491⟩⟩,⟨⟨Z540,Z3593,Z540,Z540⟩,⟨(R u71 Z1165 71),Z4895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,(R Z5504 u27 27),Z2038,Z2038⟩,⟨Z2664,Z6920,Z2664,Z2664⟩⟩,⟨⟨Z657,Z3783,Z657,Z657⟩,⟨Z1473,Z5029,Z1473,Z1473⟩,⟨Z2216,Z5748,Z2216,Z2216⟩,⟨Z2821,Z7225,Z2821,Z2821⟩⟩⟩,⟨⟨⟨Z269,(R u126 (R u121 Z2998 121) 126),Z7821,Z269⟩,⟨Z864,(R Z4338 u27 27),Z864,Z864⟩,⟨(R Z1788 u36 36),(R Z5317 u27 27),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2377 126),Z6181,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u65 Z428 65),Z3376,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1064,(R Z4803 u27 27),Z1064,Z1064⟩,⟨Z1934,(R Z5425 u27 27),Z1934,Z1934⟩,⟨(R u121 Z2544 121),Z6813,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z557,Z3647,Z557,Z557⟩,⟨(R u96 Z1228 96),Z4938,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2070,Z5551,Z2070,Z2070⟩,⟨(R u100 Z2695 100),Z7049,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R Z702 u94 94),Z3825,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1553,Z5051,Z1553,Z1553⟩,⟨Z2239,Z5771,Z2239,Z2239⟩,⟨(R u127 Z2862 127),Z7305,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42490 ok42490)
