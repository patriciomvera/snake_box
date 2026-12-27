import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s36750 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 1026938372113596502) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 8855446060660679245876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181475939) (lf 7969876220142187741192) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 8633941003393546321948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 8412724209487914467392) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498665) (lf 8781415867995595816972) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 7822257249148155150376) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 9371981933915436531796) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 8560262109091584475156) (lf 1957999) (lf 1957999))) (node (node (lf 88521223397517) (lf 954857688062918700) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 9371810775139363586092) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762043093) (lf 7231754255613330292744) (lf 136903762043093) (lf 136903762043093)) (node (lf 811059) (lf 1071965570347876388) (lf 811059) (lf 811059)))) (node (node (node (lf 1204363) (lf 3195163) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 1144039659006836836) (lf 15503532199) (lf 15503532199)) (node (lf 5436399685) (lf 9372026952319524274228) (lf 5436399685) (lf 5436399685)) (node (lf 1603338648727339076) (lf 8781695088973470040072) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647185) (lf 3391829) (lf 647185) (lf 647185)) (node (lf 129754184655018) (lf 8634031075386093895708) (lf 129754184655018) (lf 129754184655018)) (node (lf 6376005711) (lf 9150639008433912496192) (lf 6376005711) (lf 6376005711)) (node (lf 8121032745) (lf 7305586274501646270484) (lf 8121032745) (lf 8121032745))) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532083) (lf 8265060171711282511912) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 9150621006130030886998) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735787) (lf 8191246163922941165590) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 4228112407) (lf 1035926877187244043) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 9150666019036560490540) (lf 140200686117023) (lf 140200686117023)) (node (lf 794709) (lf 8191020976244990836744) (lf 794709) (lf 794709)) (node (lf 2007253) (lf 8781587021274110623786) (lf 2007253) (lf 2007253)))) (node (node (node (lf 882786900221427845) (lf 3162411) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128485) (lf 7822176177757792567324) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973352457) (lf 8486511182484352008250) (lf 5973352457) (lf 5973352457)) (node (lf 57731273252903) (lf 8781316788803793485836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 8486511192379956658252) (lf 16040714439) (lf 16040714439)) (node (lf 1117024664621465768) (lf 7305631310497920057364) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 2214780937) (lf 1053928084040663068) (lf 2214780937) (lf 2214780937)) (node (lf 16577454247) (lf 8855446054063609479208) (lf 16577454247) (lf 16577454247)) (node (lf 122609976631495) (lf 9150666047623862812768) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762366017710) (lf 891800691847495712) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6509830173) (lf 1116994971498381370) (lf 6509830173) (lf 6509830173)) (node (lf 12953567392) (lf 8486367063997741006900) (lf 12953567392) (lf 12953567392)) (node (lf 17114603743) (lf 7231844327605877866504) (lf 17114603743) (lf 17114603743)) (node (lf 16577781975) (lf 8781587036667273412678) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 756683911430455428) (lf 3424565) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 7896017197248293535772) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772262603) (lf 9371864829330008408128) (lf 15772262603) (lf 15772262603)) (node (lf 131407143526567) (lf 720652908609404940) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 3441003) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 8633850937998068514856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353681) (lf 8412679184486756958292) (lf 132506252353681) (lf 132506252353681)) (node (lf 1071986469458690250) (lf 7969759133148945661972) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10404224882845061103626) (lf 1008898684836642856) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120705065) (lf 7822230229749414133804) (lf 8120705065) (lf 8120705065)) (node (lf 66526963769431) (lf 9372063010803357253738) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192107185) (lf 882798990016725028) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1008911880453079184) (lf 1026932874555457612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8338874188302428700867) (lf 8412670159695316156468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338081) (lf 7231871349203642138632) (lf 6510338081) (lf 6510338081)) (lf 1720444884563509310)))) (node (node (node (node (lf 286739) (lf 3293453) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 1026943869403299936) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 8634103146174271488052) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 7969885227341442498568) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 3342663) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 7822338307344378200092) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 9150593972437638709312) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121032807) (lf 7969876222341210996748) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 7527136365566029725736) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544182333624451366932) (lf 9150666041026793046100) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826572574823) (lf 7674566193072293806102) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 87971467575444) (lf 837768496066019380) (lf 87971467575444) (lf 87971467575444)) (node (lf 69823216705583) (lf 8855355984270085161004) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117015867454570708) (lf 8559919828922833928200) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007267) (lf 1071984262045827108) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1117019159478976523) (lf 1384489) (lf 1384489)) (node (lf 7047094343) (lf 8412580091001303466042) (lf 7047094343) (lf 7047094343)) (node (lf 130307766132963) (lf 666609713080860684) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 9372062987713613070400) (lf 7449731147) (lf 7449731147)) (node (lf 128108608659625) (lf 693635708891643924) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 954862087049461892) (lf 136348770959367) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 9150503887250951602216) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 9372062999808240975958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192058063) (lf 8560262110191096102934) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805829783) (lf 1053941275965161483) (lf 10805829783) (lf 10805829783)) (node (lf 17114325167) (lf 8264979113515059462196) (lf 17114325167) (lf 17114325167)) (node (lf 696349) (lf 675614713312362504) (lf 696349) (lf 696349)) (node (lf 8121147495) (lf 8560181059691454447664) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 581639) (lf 3375405) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 9150341751067296202780) (lf 3288670217) (lf 3288670217)) (node (lf 12101532535097922191368) (lf 9371972912422530613306) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 108203214755541699262988326) (lf 6493929530858903093260) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 9150638988642703196188) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 9371954907919625748556) (lf 6510223437) (lf 6510223437)) (node (lf 1630363545429098570) (lf 747678904554389524) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5972877321) (lf 1144000076588236828) (lf 5972877321) (lf 5972877321)) (node (lf 135252682358950) (lf 8634103139577201721384) (lf 135252682358950) (lf 135252682358950)) (node (lf 135804653068439) (lf 9150621013826612281444) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372022478413690945710) (lf 7674728328156437577760) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6510092321) (lf 1008911876090232839) (lf 6510092321) (lf 6510092321)) (node (lf 4765294659) (lf 9371810779537410097204) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 8191075019440519381000) (lf 140202833862863) (lf 140202833862863)) (node (lf 1693419988264484952) (lf 8781695123058330501190) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 8633886960198017777692) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772246211) (lf 8486457142587358347328) (lf 15772246211) (lf 15772246211)) (node (lf 131407143297191) (lf 7305631306099873546252) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 3260783) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491159056) (lf 6862999535715749363752) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670224) (lf 8486511196778003169364) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1071985919098699946) (lf 7453367392674450538516) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12550643867) (lf 1053934681110429736) (lf 12550643867) (lf 12550643867)) (node (lf 34638576050203) (lf 8486313016404165951532) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901719) (lf 134700106809364) (lf 8120901719) (lf 8120901719)) (node (lf 132507057856721) (lf 1044928579017981988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2885984291) (lf 1008922873824018516) (lf 2885984291) (lf 2885984291)) (node (lf 6778626117) (lf 9150539922645040398388) (lf 6778626117) (lf 6778626117)) (node (lf 12986944728738332016672) (lf 8560036922513145774088) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 140204310388927)))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 1138821) (lf 1138821)) (node (lf 10846892702916925472774) (lf 1117015861950873696) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127007486173379) (lf 8634112153373526245428) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772475619) (lf 7969930263337716285448) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552966797) (lf 3162443) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 8486421093999130017820) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 8855464081656258527296) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584161893) (lf 8560226075896518934540) (lf 7584161893) (lf 7584161893))) (node (node (lf 3557007381) (lf 3506553) (lf 3557007381) (lf 3557007381)) (node (lf 8855301943827497320592) (lf 8412580081105698816040) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307415701) (lf 8486511197877514797142) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438324327) (lf 792716001010810902) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302559) (lf 954862086377865268) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9150539918246993887276) (lf 12953575611) (lf 12953575611)) (node (lf 14967005339) (lf 666607514057605128) (lf 14967005339) (lf 14967005339)) (node (lf 2023635) (lf 7305793449980110340134) (lf 2023635) (lf 2023635)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 1117024658043895920) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047012361) (lf 8486421110491804434490) (lf 7047012361) (lf 7047012361)) (node (lf 9003074085041039229124) (lf 7010429357724455305228) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187975) (lf 3178845) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 8634031101774372962380) (lf 14027448523) (lf 14027448523)) (node (lf 136905372803301) (lf 7305604288900155785236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5838659603) (lf 918820095219302428) (lf 5838659603) (lf 5838659603)) (node (lf 3557072917) (lf 8486457129393218813992) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 9371972933313251541088) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773485287) (lf 6272613645666841002010) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12819095707) (lf 1080962875944468532) (lf 12819095707) (lf 12819095707)) (node (lf 4362592305) (lf 8855274923874838855732) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701911) (lf 7674521149379438624776) (lf 69825498701911) (lf 69825498701911)) (node (lf 7986798679) (lf 7674737355146901635140) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1630343) (lf 3522861) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 7822194192156302082076) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175202411205714526218) (lf 7822338327135587500096) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643271) (lf 7674521151578461880332) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288473613) (lf 3359079) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 6641602578033813061672) (lf 16040583343) (lf 16040583343)) (node (lf 7583965201) (lf 9150611993433217990732) (lf 7583965201) (lf 7583965201)) (node (lf 131407546245347) (lf 882786895388770324) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 729109) (lf 837761898996252712) (lf 729109) (lf 729109)) (node (lf 1107989973884518550) (lf 8855473075661373751336) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076770979996205891734) (lf 9150666049822886068324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129856716849) (lf 8191327234213792120864) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 123708011454623) (lf 1026926277485690944) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 8412634130898297126964) (lf 13624713411) (lf 13624713411)) (node (lf 14967038111) (lf 792708304429416456) (lf 14967038111) (lf 14967038111)) (node (lf 1121531563521933528) (lf 8781695128555888640080) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 614411) (lf 3244351) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 8264979100320919928860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448843) (lf 9371900858127027437632) (lf 5436448843) (lf 5436448843)) (node (lf 8781695141208057757862) (lf 909804095509135372) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7674638256168252833928) (lf 3375473) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783081) (lf 7896017203845363302440) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839151171) (lf 9371954912317672259668) (lf 5839151171) (lf 5839151171)) (node (lf 15906726061) (lf 7674737328758622568468) (lf 15906726061) (lf 15906726061))) (node (node (lf 1286173) (lf 1116985075625295912) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 9371756731943835041836) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901717) (lf 1103509465208782916) (lf 8120901717) (lf 8120901717)) (node (lf 1085498367919587536) (lf 909823886718533668) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15235080355) (lf 1035944469373550603) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 8486466143189543338036) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 7453250292487068925960) (lf 123709622460577) (lf 123709622460577)) (lf 140204243271870)))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1035953267949748324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 8855491096656953032756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442787) (lf 8191327221019652587528) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 3342667) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 9371864809538799108124) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062963875027648652) (lf 8855473088855513284672) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7047258153) (lf 5903633724897170210836) (lf 7047258153) (lf 7047258153))) (node (node (lf 99516339626131) (lf 3359103) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 9150449844055423057960) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 8486529212276024311894) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 110621361578709332567638062) (lf 7453367393773962166294) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6375612447) (lf 1008905279020367883) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8855446056262632734764) (lf 12953575599) (lf 12953575599)) (node (lf 14899888282) (lf 7305577260705321746440) (lf 14899888282) (lf 14899888282)) (node (lf 1728691) (lf 7969786166841337839658) (lf 1728691) (lf 1728691)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 6346436651858344083484) (lf 2751782921) (lf 2751782921)) (node (lf 7047159877) (lf 9150539925943575281722) (lf 7047159877) (lf 7047159877)) (node (lf 1099008067021611204) (lf 7674512144379207122956) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1302667) (lf 3342687) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 9150593952646429409308) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 8265105227498765598796) (lf 13893198023) (lf 13893198023)) (node (lf 1117024664621465828) (lf 720657306655916052) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14429642899) (lf 1008892087766876188) (lf 14429642899) (lf 14429642899)) (node (lf 12819259559) (lf 8412679160297501147176) (lf 12819259559) (lf 12819259559)) (node (lf 122610110881943) (lf 9371981940512506298464) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203773485231) (lf 8781587012478017601562) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14966841503) (lf 1144013270459334708) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047604256) (lf 7822284277342989189172) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424395685918) (lf 5903651732698609958920) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2040055) (lf 8560262135479863541828) (lf 2040055) (lf 2040055)))) (node (node (node (lf 335881) (lf 3260721) (lf 335881) (lf 335881)) (node (lf 96768366002312) (lf 6862999529118679597084) (lf 96768366002312) (lf 96768366002312)) (node (lf 13893214411) (lf 8486421113790339317824) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777063) (lf 7231817308207136849932) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 3506535) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 7895981175048344272936) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 9150666036628746534988) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411962059) (lf 1044916484390027284) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 729097) (lf 954855489308098600) (lf 729097) (lf 729097)) (node (lf 434217) (lf 9372026945722454507560) (lf 434217) (lf 434217)) (node (lf 5973401685) (lf 9150666050922397696102) (lf 5973401685) (lf 5973401685)) (node (lf 1657386792661942320) (lf 882796790993436708) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 123708011454609) (lf 1116998270033264704) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 9150503893848021368884) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 999873890375467016) (lf 140202699579551) (lf 140202699579551)) (lf 2089087))) (node (node (node (lf 1663115) (lf 3375425) (lf 1663115) (lf 1663115)) (node (lf 129204227498147) (lf 7896071240443822080028) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167996941) (lf 8634040102376557953088) (lf 5167996941) (lf 5167996941)) (node (lf 1908841) (lf 7453250294686092181516) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 8633886966795087544360) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916691) (lf 9371972926716181774420) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 7674755343157132083220) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888187405) (lf 810742494416699399) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 7896071249239915102252) (lf 102816351084699) (lf 102816351084699)) (node (lf 794713) (lf 5903588682303826657288) (lf 794713) (lf 794713)) (node (lf 1085497268139327664) (lf 1071953475719790628) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 55528357404707) (lf 1144030862645379156) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311429) (lf 9371909858729212428340) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976446263456) (lf 8560081958509419560968) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227907))))) (node (node (node (node (node (lf 155659) (lf 3178765) (lf 155659) (lf 155659)) (node (lf 55528088969221) (lf 1035945568885194763) (lf 55528088969221) (lf 55528088969221)) (node (lf 1026937276495052932) (lf 9150593965840568942644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778806339) (lf 8191237149027105013768) (lf 6778806339) (lf 6778806339))) (node (node (lf 112709673787525) (lf 3227975) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913991695816810634) (lf 8855301932278463594524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323595) (lf 8486511185782886891584) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642343) (lf 7969786150348663422988) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3473779) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 8633913988392851816488) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 8855491114249139077204) (lf 1728659) (lf 1728659)) (node (lf 62129856929895) (lf 8781623037976501747732) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86322065875085) (lf 1026915282369413164) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 7453115184498247565320) (lf 136904298930391) (lf 136904298930391)) (node (lf 679987) (lf 1044949469739221028) (lf 679987) (lf 679987)))) (node (node (node (lf 1335435) (lf 3244315) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 1053968763756265483) (lf 15503515811) (lf 15503515811)) (node (lf 7047012421) (lf 9372062981116543303732) (lf 7047012421) (lf 7047012421)) (node (lf 1603338648727339044) (lf 5534689831825006821388) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 385035) (lf 3473749) (lf 385035) (lf 385035)) (node (lf 1062946280693907596) (lf 8855392004271011168284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 9371999937318829768768) (lf 7449747535) (lf 7449747535)) (node (lf 108807751488355205487820840) (lf 7674521155976508391444) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 810733704834072708) (lf 3506559) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466531) (lf 8412634124301227360296) (lf 1466531) (lf 1466531)) (node (lf 52232641470487) (lf 9371981935014948159574) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507192090831) (lf 7674755344256643710998) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6375596055) (lf 1035926879670681652) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 7084387492795500675124) (lf 12819325103) (lf 12819325103)) (node (lf 794701) (lf 8559955857719852957704) (lf 794701) (lf 794701)) (node (lf 2007221) (lf 8560262121186212380714) (lf 2007221) (lf 2007221)))) (node (node (node (lf 73735) (lf 3195179) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 7895963154052764991516) (lf 2751766537) (lf 2751766537)) (node (lf 7047094281) (lf 9150593969139103825978) (lf 7047094281) (lf 7047094281)) (node (lf 61029808136231) (lf 5682272791614206427148) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 9371972895929856196636) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 8634085144969901506636) (lf 16040845519) (lf 16040845519)) (node (lf 1117024664621449384) (lf 7453205263087864905748) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 270359) (lf 1080949681804935196) (lf 270359) (lf 270359)) (node (lf 16577454231) (lf 9150593959243499175976) (lf 16577454231) (lf 16577454231)) (node (lf 118211661586583) (lf 9372026976508780085344) (lf 118211661586583) (lf 118211661586583)) (node (lf 8855513644349823500462) (lf 936836688792289312) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 53328528777233) (lf 954868679756480519) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115624206496) (lf 8633941016587685855284) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321375) (lf 7305631303900850290696) (lf 15101321375) (lf 15101321375)) (node (lf 2023655) (lf 8560262136579375169606) (lf 2023655) (lf 2023655)))) (node (node (node (lf 92368171745412) (lf 3473717) (lf 92368171745412) (lf 92368171745412)) (node (lf 127555161366664) (lf 8264952078723155656732) (lf 127555161366664) (lf 127555161366664)) (node (lf 13893198019) (lf 7896161332227578953792) (lf 13893198019) (lf 13893198019)) (node (lf 127008828350631) (lf 6125039685380314759180) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 3457387) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191848) (lf 8855211866882985787432) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080987069898670284) (lf 8634040113371674230868) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1071986469458690218) (lf 7305703368091958116372) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 102815008792731) (lf 1026913083346157608) (lf 102815008792731) (lf 102815008792731)) (node (lf 991297) (lf 7896017206044386557996) (lf 991297) (lf 991297)) (node (lf 6510288983) (lf 9372063014101892137072) (lf 6510288983) (lf 6510288983)) (node (lf 132507192074449) (lf 909820588183601188) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1008911880453062800) (lf 1035940071326973963) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1613893) (lf 8486457135990288580660) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 7305658325498614562824) (lf 53332690018385) (lf 53332690018385)) (lf 1720444884026638398)))) (node (node (node (node (lf 548899) (lf 3162383) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1035951068658057312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912860231) (lf 8855464075059188760628) (lf 6912860231) (lf 6912860231)) (node (lf 15772459235) (lf 8191246156226359771144) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293049477) (lf 3424585) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 7896125283639350624284) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 9371954901322555981888) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500754985) (lf 7969885229540465754124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7084346957107568115856) (lf 7822284270745919422504) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311307530437) (lf 9372026969911710318676) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856897071) (lf 7969714098252183502870) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 87971467575436) (lf 864790093561856052) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732417495893935505438) (lf 9150503889449974857772) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136354006221012) (lf 5534689829625983565832) (lf 136354006221012) (lf 136354006221012)) (node (lf 2007251) (lf 7674611237864660615206) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1117019160754192486) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436399625) (lf 8486367067296275890234) (lf 5436399625) (lf 5436399625)) (node (lf 128108474425541) (lf 6124985642184786214924) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 647215) (lf 3424599) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8412679153700431380508) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 8265096220299510841420) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803303) (lf 6125012668180596998164) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822230220957683957892) (lf 756690508633669660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 9371864816135868874792) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 8486529217773582450784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192058031) (lf 8781695096670051434518) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819112095) (lf 1053941278180196404) (lf 12819112095) (lf 12819112095)) (node (lf 17114325151) (lf 8412553066105004310580) (lf 17114325151) (lf 17114325151)) (node (lf 630813) (lf 6272568599774962565128) (lf 630813) (lf 630813)) (node (lf 8121147479) (lf 8781587024572645507120) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1122439) (lf 3391789) (lf 1122439) (lf 1122439)) (node (lf 7046832169) (lf 6641602571436743295004) (lf 7046832169) (lf 7046832169)) (node (lf 12101532535098593296392) (lf 9371981919621785370682) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 108203214782563847118569510) (lf 7231799293808627335180) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7600842271574581133446) (lf 3457381) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 9150666010240467468316) (lf 16040452267) (lf 16040452267)) (node (lf 7583965261) (lf 8486529206778466173004) (lf 7583965261) (lf 7583965261)) (node (lf 1630363545429098538) (lf 765693303332306964) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 729111) (lf 774711504212951080) (lf 729111) (lf 729111)) (node (lf 135252682358934) (lf 8855464068462118993960) (lf 135252682358934) (lf 135252682358934)) (node (lf 9076798002144061571270) (lf 9371981942711529554020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1974385) (lf 7674737335355692335136) (lf 1974385) (lf 1974385))) (node (node (lf 87046201075363972919820304) (lf 1008911878707740736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 7822338320538517733428) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 8560009900915381501960) (lf 140202833862815) (lf 140202833862815)) (node (lf 1121531563521933528) (lf 7969930299621600002122) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 106507) (lf 3440955) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 8855247889082935050268) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634004080183119200394) (lf 8634031095177303195712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805189808295) (lf 7453205258689818394636) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 7084360464600666636328) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898653840) (lf 8634085149367948017748) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175177963) (lf 7674728321559367811092) (lf 16175177963) (lf 16175177963))) (node (node (lf 12550660251) (lf 1080956277062172679) (lf 12550660251) (lf 12550660251)) (node (lf 1414164371814629418) (lf 8633886968994110799916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288981) (lf 1103500665894404116) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856689) (lf 1071950177184858148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2886000675) (lf 1008922874092453972) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 9371900851529957670964) (lf 6778691653) (lf 6778691653)) (node (lf 123710025179345) (lf 6494019600652427411464) (lf 123710025179345) (lf 123710025179345)) (lf 140204310257855)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1117015862219309152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 8855473082258443518004) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007363) (lf 8191291192222633558024) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3195211) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 8633995046589074866204) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 936861435992506508) (lf 9150611986836148224064) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454227497) (lf 8781587004781436207116) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5704491029) (lf 3187075) (lf 5704491029) (lf 5704491029)) (node (lf 8855301943827497287824) (lf 8486367057400671240232) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1098997070630109380) (lf 8855446079352376918102) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 61030076833871) (lf 882787994900398102) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214846491) (lf 963869285364187188) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 9371900847131911159852) (lf 106115691405487) (lf 106115691405487)) (node (lf 14966939803) (lf 6272559592575707807752) (lf 14966939803) (lf 14966939803)) (node (lf 2023603) (lf 7674728331454972461094) (lf 2023603) (lf 2023603)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 2483134469) (lf 2483134469)) (node (lf 3288670247) (lf 1117024658312331376) (lf 3288670247) (lf 3288670247)) (node (lf 5973352517) (lf 8633995063081749282874) (lf 5973352517) (lf 5973352517)) (node (lf 1099008067021611234) (lf 7231790286609372577804) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1302673) (lf 3162463) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8486511165991677591580) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 8855392030659290234956) (lf 14027448519) (lf 14027448519)) (node (lf 132506789388457) (lf 7453178241490100633620) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5838725143) (lf 954848891969896476) (lf 5838725143) (lf 5838725143)) (node (lf 1387137825643986964) (lf 8634031081983163662376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748119) (lf 8634112177562782056544) (lf 119311441748119) (lf 119311441748119)) (node (lf 131407411994831) (lf 7231844337501482516506) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14966579355) (lf 1116991672695062580) (lf 14966579355) (lf 14966579355)) (node (lf 4362592289) (lf 9150422829054728552500) (lf 4362592289) (lf 4362592289)) (node (lf 69825364418591) (lf 7969669054559328321544) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114800375) (lf 7969885260326791331908) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 8264916049926136627228) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291179273090748661770) (lf 7896125303430559924288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 693631310845132812) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473609) (lf 3408231) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 7084324435803647606824) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 8855473095452583051340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407546245323) (lf 891794094777729044) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 270345) (lf 864783496492089384) (lf 270345) (lf 270345)) (node (lf 4362510377) (lf 9150620980841263448104) (lf 4362510377) (lf 4362510377)) (node (lf 9076798002144061472918) (lf 9372026978707803340900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129454063665) (lf 8560262115688654241824) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 106113677893777) (lf 1035933474257109003) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 8486421107193269551156) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 882780298319003656) (lf 17114587343) (lf 17114587343)) (node (lf 136905574121688) (lf 8560289168072744091736) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1155211) (lf 3277119) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 8265105220901695832128) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 936825693676011532) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 8264952085320225423400) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 8486529211176512684116) (lf 14430150867) (lf 14430150867)) (node (lf 16175177957) (lf 7969885233938512265236) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143888236565) (lf 1116985075893731368) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 7896044227642150830124) (lf 105015911276715) (lf 105015911276715)) (node (lf 729173) (lf 1103509466550960216) (lf 729173) (lf 729173)) (node (lf 1085498367919587504) (lf 936845484885409828) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013887651) (lf 1053958870097805396) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 8634040095779488186420) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958062288) (lf 7674611221371986198536) (lf 123709958062288) (lf 123709958062288)) (lf 140204243140798)))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 1053967666459263076) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575395639430) (lf 9150639001836842729524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8634112179769926238370) (lf 8560262102494514708488) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980775231620) (lf 3375437) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 8265096193911231774748) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 9150620994035402981440) (lf 1695823) (lf 1695823)) (node (lf 8121098345) (lf 675621310382129172) (lf 8121098345) (lf 8121098345))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482931) (lf 9371810772940340330536) (lf 1482931) (lf 1482931)) (node (lf 1098997070629994644) (lf 8855464093750886432854) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 110621361578709332299202606) (lf 7674728322658879438870) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2080595991) (lf 1026919680147488820) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 9150593961442522431532) (lf 12953575583) (lf 12953575583)) (node (lf 14899822746) (lf 7453151213295266594824) (lf 14899822746) (lf 14899822746)) (node (lf 1108019663920054450) (lf 8560081977201117233194) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 6641584557038233780252) (lf 7046766631) (lf 7046766631)) (node (lf 5973254153) (lf 8486466146488078221370) (lf 5973254153) (lf 5973254153)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 3375457) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 9371954881531346681884) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 8855401037858544992332) (lf 14966972619) (lf 14966972619)) (node (lf 9150666052579048063144) (lf 6125039689778361270292) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429708439) (lf 1026906486007955484) (lf 14429708439) (lf 14429708439)) (node (lf 12819259543) (lf 9150548923247225389096) (lf 12819259543) (lf 12819259543)) (node (lf 135804250415303) (lf 8855491120846208843872) (lf 135804250415303) (lf 135804250415303)) (node (lf 140203773452495) (lf 747685501624156192) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1318945) (lf 1144013269854748683) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 7896071253637961613364) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357382309134366) (lf 6272586614173472079880) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17114783975) (lf 7969930297422576746566) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 92918464454789) (lf 3309873) (lf 92918464454789) (lf 92918464454789)) (node (lf 127555161366694) (lf 7084360458003596869660) (lf 127555161366694) (lf 127555161366694)) (node (lf 129206509478091) (lf 8633995066380284166208) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805324288199) (lf 7305604284502109274124) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436219409) (lf 3342697) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 8264916056523206393896) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 9372026965513663807564) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411962027) (lf 7969741118750436147220) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10330573015638220111880) (lf 963862688294420520) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 8120606761) (lf 9372062974519473537064) (lf 8120606761) (lf 8120606761)) (node (lf 66526426882133) (lf 9372026979807314968678) (lf 66526426882133) (lf 66526426882133)) (node (lf 1657386792259289136) (lf 936839987327189028) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 864779649745649808) (lf 954875280517398604) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235342531) (lf 9371864822732938641460) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918370892693662) (lf 1044909887320260616) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 69826438225983))) (node (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 8265006121918684200988) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 8855401031261475225664) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243941) (lf 7674611223571009454092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 8855247895680004816936) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761491) (lf 8634112170965712289876) (lf 1761491) (lf 1761491)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214830093) (lf 810742494416699403) (lf 2214830093) (lf 2214830093)) (node (lf 104466155454634) (lf 8265006130714777223212) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120967257) (lf 630578717038575624) (lf 8120967257) (lf 8120967257)) (node (lf 974947) (lf 1044942872669356068) (lf 974947) (lf 974947))) (node (node (lf 55528894275619) (lf 1008923970718318599) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 8412724202890844700724) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709555343520) (lf 7305793433487435923464) (lf 123709555343520) (lf 123709555343520)) (lf 3318163))))) (node (node (node (node (node (lf 286731) (lf 3195149) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 1080981567373705302) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 9371954894725486215220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806307) (lf 8560172030501967134728) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293082253) (lf 3260743) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 9150449837458353291292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 8634085138372831739968) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161895) (lf 8560081960708442816524) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 9150422822457658785832) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 9150639019429028773972) (lf 1744981) (lf 1744981)) (node (lf 69826572574827) (lf 720658406167543830) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88521223348365) (lf 1035922479140667403) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956091) (lf 8265060173910305767468) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930389) (lf 7674476113383164837896) (lf 136904298930389) (lf 136904298930389)) (node (lf 1666396739890462770) (lf 1071971067906097188) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1597579) (lf 3277083) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 1080990361923141643) (lf 15503581351) (lf 15503581351)) (node (lf 4765294601) (lf 7822284280641524072506) (lf 4765294601) (lf 4765294601)) (node (lf 1603336999258325028) (lf 5682263784414951669772) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385031) (lf 3490133) (lf 385031) (lf 385031)) (node (lf 129753983303820) (lf 9150539909450900865052) (lf 129753983303820) (lf 129753983303820)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 132506789404901) (lf 7969669061156398088212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 954848892909928580) (lf 3539327) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466515) (lf 8633995053186144632872) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 9150666042126304673878) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192090799) (lf 8191291199919214952470) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6375858207) (lf 1053941275965161479) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 7527109350565335220276) (lf 12819325087) (lf 12819325087)) (node (lf 794653) (lf 8781316786604770230280) (lf 794653) (lf 794653)) (node (lf 2023543) (lf 8781695107665167712298) (lf 2023543) (lf 2023543)))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 8264898035527627112476) (lf 7046766629) (lf 7046766629)) (node (lf 7047159817) (lf 9371954898024021098554) (lf 7047159817) (lf 7047159817)) (node (lf 108203214782563847118798918) (lf 675616912335618060) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 9150620974244193681436) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227))) (node (node (lf 5972959255) (lf 1116978478555529244) (lf 5972959255) (lf 5972959255)) (node (lf 16577257623) (lf 9371954888128416448552) (lf 16577257623) (lf 16577257623)) (node (lf 135804653068487) (lf 9372063005305799114848) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372026984762365821102) (lf 1044923081459793952) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 53330676293661) (lf 954868683179196480) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953452704) (lf 8855301945472603127860) (lf 12953452704) (lf 12953452704)) (node (lf 123710025162959) (lf 7674566185375712411656) (lf 123710025162959) (lf 123710025162959)) (node (lf 2023639) (lf 8781623065464292442182) (lf 2023639) (lf 2023639)))) (node (node (node (lf 92368641532038) (lf 3522869) (lf 92368641532038) (lf 92368641532038)) (node (lf 1400875) (lf 8412526031313100505116) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 8265096213702441074752) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726941383) (lf 6272613637970259607564) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 3539307) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 9150359772062875484200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322190992) (lf 9150548947436481200212) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1071986469458493610) (lf 7969786154746709934100) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10671595675) (lf 1035920280117379083) (lf 10671595675) (lf 10671595675)) (node (lf 991273) (lf 8264952087519248678956) (lf 991273) (lf 991273)) (node (lf 8120901719) (lf 1103509461182251016) (lf 8120901719) (lf 8120901719)) (node (lf 132507192074417) (lf 936842186350477348) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1335331) (lf 1117004866834595916) (lf 1335331) (lf 1335331)) (node (lf 6778560579) (lf 8634031088580233429044) (lf 6778560579) (lf 6778560579)) (node (lf 53332689952801) (lf 7674593206973476683784) (lf 53332689952801) (lf 53332689952801)) (lf 14093884494345342271550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1035951066443415563) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912925767) (lf 9150611980239078457396) (lf 6912925767) (lf 6912925767)) (node (lf 15369789635) (lf 8560181037701221892104) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479093893) (lf 3457353) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 8265060165114212745244) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 8486529200181396406336) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047274537) (lf 8560181039900245147660) (lf 7047274537) (lf 7047274537))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320616) (lf 7896071247040891846696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311307530389) (lf 9372062998708729348180) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826572574799) (lf 8191075027137100775446) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 86321998758028) (lf 864790093830291508) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732696719620923834398) (lf 8265096202707324796972) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 136354476007638) (lf 5682263782215928414216) (lf 136354476007638) (lf 136354476007638)) (node (lf 2007219) (lf 8781415882289246978086) (lf 2007219) (lf 2007219)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1144040757645852683) (lf 2751782949) (lf 2751782949)) (node (lf 7047159879) (lf 9150449853951027707962) (lf 7047159879) (lf 7047159879)) (node (lf 130307497681093) (lf 6272559594774731063308) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 81605370723245044590002182) (lf 3473751) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 9150548916650155622428) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8412670172889455689804) (lf 7449731143) (lf 7449731143)) (node (lf 132506789404841) (lf 6272586620770541846548) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 954862087519248516) (lf 810733703893778460) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557187621) (lf 8265096200508301541416) (lf 3557187621) (lf 3557187621)) (node (lf 103367511405016791359471638) (lf 8855464099248444571744) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203907735759) (lf 720660605190799386) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14966595743) (lf 1080962874132037639) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751483038) (lf 8486340042399976734772) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1567305452520833052) (lf 7231799291609604079624) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 8523800679) (lf 8560262124484747264048) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1237127) (lf 3440941) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 7084324429206577840156) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098593280008) (lf 9150666026733141884986) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 108203214782563297027211302) (lf 7305586270103599759372) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 9372026939125384740892) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 8634103159368411021388) (lf 62128917192781) (lf 62128917192781)) (node (lf 1630363545428901930) (lf 792714901499183124) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 270357) (lf 810740300963545128) (lf 270357) (lf 270357)) (node (lf 135251876954262) (lf 9150611973642008690728) (lf 135251876954262) (lf 135251876954262)) (node (lf 8191327264458147414166) (lf 8855491123045232099428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129856913489) (lf 8191291205416773091360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 106113677910173) (lf 1008911876090232843) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 7896125296833490157620) (lf 5033746499) (lf 5033746499)) (node (lf 14967038159) (lf 747672307484622856) (lf 14967038159) (lf 14967038159)) (node (lf 136905708437736) (lf 8560262142076933308496) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 221195) (lf 3473723) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9150395794262824747036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 7969714092754625363980) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027071633) (lf 3309935) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 7527082322370501181480) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 8855446078252865290324) (lf 1728595) (lf 1728595)) (node (lf 15906726117) (lf 8191237155624174780436) (lf 15906726117) (lf 15906726117))) (node (node (lf 12550627475) (lf 1080956277062172683) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814629402) (lf 8855247897879028072492) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 1103509461987557396) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507057660081) (lf 882802288551657508) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11476983971) (lf 1026937272333533268) (lf 11476983971) (lf 11476983971)) (node (lf 6778560517) (lf 8265105214304626065460) (lf 6778560517) (lf 6778560517)) (node (lf 123710025179297) (lf 7010528434717234380808) (lf 123710025179297) (lf 123710025179297)) (lf 140203773386943)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1144037459715145824) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 9150620987438333214772) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 8560226073697495678984) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 3244363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 8855355975473992138780) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062963875027697804) (lf 9371972915721065496640) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121032805) (lf 8560262104693537964044) (lf 8121032805) (lf 8121032805))) (node (node (lf 5704687637) (lf 3219847) (lf 5704687637) (lf 5704687637)) (node (lf 8855301943827363070096) (lf 8633941009990616088616) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1098997070630109332) (lf 9150593984532266614870) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826438324303) (lf 6494019608349008805910) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214846487) (lf 963869285632622644) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 8265105209906579554348) (lf 106115691405471) (lf 106115691405471)) (node (lf 14161633435) (lf 6493920521460625080328) (lf 14161633435) (lf 14161633435)) (node (lf 1859795) (lf 7674737338654227218470) (lf 1859795) (lf 1859795)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1144046255808168048) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047094341) (lf 9150503897146556252218) (lf 7047094341) (lf 7047094341)) (node (lf 1099005867797004484) (lf 7305577262904345001996) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1433745) (lf 3277151) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8634085118581622439964) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 9150539935839179931724) (lf 14966989007) (lf 14966989007)) (node (lf 136904835899561) (lf 7969687075554907602964) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10256777031044682629126) (lf 954848892238331932) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16376045746) (lf 9150539916047970631720) (lf 16376045746) (lf 16376045746)) (node (lf 122610110881991) (lf 8855473106447699329120) (lf 122610110881991) (lf 122610110881991)) (node (lf 131407411994799) (lf 7305631313796454940698) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12819095703) (lf 1116991672963498036) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 9371783757939645825076) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 8191029983444245594120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 16712130791) (lf 8560181070686570725444) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 73733) (lf 3211569) (lf 73733) (lf 73733)) (node (lf 128104447402121) (lf 8412490002516081475612) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328513094859710474) (lf 8265060184905422045248) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 135805726957799) (lf 6125012663782550487052) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957257) (lf 3424615) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688749) (lf 7527046293573482151976) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573325) (lf 9150621000632472748108) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407546245291) (lf 936830091722522644) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5972959241) (lf 864783496760524840) (lf 5972959241) (lf 5972959241)) (node (lf 532533) (lf 9150638995239772962856) (lf 532533) (lf 532533)) (node (lf 9076798001593970114710) (lf 9372063007504822370404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792662138960) (lf 8781695102167609573408) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 123705863938193) (lf 1080969472745799744) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 8633995059783214399540) (lf 15235326147) (lf 15235326147)) (node (lf 17114587295) (lf 891787497707962376) (lf 17114587295) (lf 17114587295)) (node (lf 2007277) (lf 8781695132953935151192) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1269899) (lf 3309887) (lf 1269899) (lf 1269899)) (node (lf 129204361732267) (lf 7527136358968959959068) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996997) (lf 8412679173491640680512) (lf 5167996997) (lf 5167996997)) (node (lf 9076870068535266164902) (lf 972854491231846412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 8412526037910170271784) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 8855464092651374805076) (lf 1745107) (lf 1745107)) (node (lf 16175177933) (lf 8560181044298291658772) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143888236557) (lf 1144006673389568040) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 9371783753541599313964) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 5460866824533992112136) (lf 8120901717) (lf 8120901717)) (node (lf 1085498367919390896) (lf 972874282441244708) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 8855401024664405458996) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958062240) (lf 8191120055436793167880) (lf 123709958062240) (lf 123709958062240)) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 1080989264223535204) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575865442438) (lf 9371999930721760002100) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1876069) (lf 8560289124092278980616) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3391821) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 8412670146501176623132) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 9371981922920320254016) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642281) (lf 6272568606372032331796) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136283283) (lf 3408255) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 7822338313941447966760) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 9150611998930776129622) (lf 1761367) (lf 1761367)) (node (lf 110621361574202983892762670) (lf 7674737329858134196246) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 4228112411) (lf 1026919680415924276) (lf 4228112411) (lf 4228112411)) (node (lf 17114341567) (lf 8855464070661142249516) (lf 17114341567) (lf 17114341567)) (node (lf 14094516378) (lf 7674512142180183867400) (lf 14094516378) (lf 14094516378)) (node (lf 2040053) (lf 8781442906086034505770) (lf 2040053) (lf 2040053)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 7084306414808068325404) (lf 57727112241161) (lf 57727112241161)) (node (lf 7046995977) (lf 8855401027962940342330) (lf 7046995977) (lf 7046995977)) (node (lf 61029942616135) (lf 8191020978444014092300) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 3408225) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 8486529180390187106332) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 9150548943038434689100) (lf 16040714443) (lf 16040714443)) (node (lf 1080992019110461608) (lf 6272613642368306118676) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 963857191810515078) (lf 1035913683047514123) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12013854871) (lf 8412724196293774934056) (lf 12013854871) (lf 12013854871)) (node (lf 119311441649815) (lf 9150639026026098540640) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773452463) (lf 792721498568949792) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6509830175) (lf 1144013270727770164) (lf 6509830175) (lf 6509830175)) (node (lf 106115624206496) (lf 8265006135112823734324) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321431) (lf 720650709586149384) (lf 15101321431) (lf 15101321431)) (node (lf 17114783959) (lf 8191291226307494019142) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 756683911430455428) (lf 3375413) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 7527082315773431414812) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13758980291) (lf 8855355995265201438784) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 7969687071156861091852) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731940489) (lf 3359083) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 8412490009113151242280) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 9372062994310682837068) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411765419) (lf 6494019607249497178132) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269787) (lf 963862688562855976) (lf 1269787) (lf 1269787)) (node (lf 991285) (lf 7084360466799689891884) (lf 991285) (lf 991285)) (node (lf 5973401685) (lf 9372063008604333998182) (lf 5973401685) (lf 5973401685)) (node (lf 132507192107241) (lf 999890383049900068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1008894837821505680) (lf 1008918473160097799) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161633475) (lf 7896161325630509187124) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 6272640657369000624136) (lf 1843297) (lf 1843297)) (lf 1720444884563640414))) (node (node (node (lf 42334217805837) (lf 3473729) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 8412580074508629049372) (lf 129205167022243) (lf 129205167022243)) (node (lf 5167947789) (lf 9150548936441364922432) (lf 5167947789) (lf 5167947789)) (node (lf 66527500755045) (lf 7969759128750899150860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 9150395800859894513704) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 8855473099850629562452) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 8191291198819703324692) (lf 15906480301) (lf 15906480301))) (node (node (lf 10477894764999764770828) (lf 810742500255236140) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104466155454618) (lf 8486367059599694495788) (lf 104466155454618) (lf 104466155454618)) (node (lf 991321) (lf 6272523563778688778248) (lf 991321) (lf 991321)) (node (lf 974899) (lf 936857579513495588) (lf 974899) (lf 974899))) (node (node (lf 29140078370853) (lf 1008923973335646294) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964839618) (lf 8486511179185817124916) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859683) (lf 7453367386077380771848) (lf 1859683) (lf 1859683)) (lf 3350935))))) (node (node (node (node (node (lf 548875) (lf 3244301) (lf 548875) (lf 548875)) (node (lf 55528357404677) (lf 1117010364392734806) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026937276964839556) (lf 8486529193584326639668) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181492323) (lf 7674737322161552801800) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 9371810766343270563868) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243881) (lf 8781442889593360089100) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 9371783751342576058408) (lf 132503030800529) (lf 132503030800529)) (node (lf 5704818709) (lf 9371999948313946046548) (lf 5704818709) (lf 5704818709)) (node (lf 62129856929871) (lf 7231844335302459260950) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 720662262378037388) (lf 1116987274916986924) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956063) (lf 8486421102795223040044) (lf 69823350956063) (lf 69823350956063)) (node (lf 123159866687700) (lf 7969624018563054534664) (lf 123159866687700) (lf 123159866687700)) (node (lf 2023669) (lf 1044953867785797668) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1117019160485757030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352519) (lf 7896071256936496496698) (lf 5973352519) (lf 5973352519)) (node (lf 1603338648727093284) (lf 5903624713299868942348) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (node (lf 129754184654988) (lf 9371900838335818137628) (lf 129754184654988) (lf 129754184654988)) (node (lf 6375989323) (lf 9372026958916594040896) (lf 6375989323) (lf 6375989323)) (node (lf 136904835916005) (lf 8781325800401094754324) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 954862087519248530) (lf 126452897726475) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824099) (lf 8855355982071061905448) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 9372026971011221946454) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203907735783) (lf 8191327228716233981974) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805829787) (lf 1053941277911760948) (lf 10805829787) (lf 10805829787)) (node (lf 17114325179) (lf 7822257255745224917044) (lf 17114325179) (lf 17114325179)) (node (lf 696397) (lf 5903633718300100444168) (lf 696397) (lf 696397)) (node (lf 8523817079) (lf 7969876242132420296752) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 319495) (lf 3326251) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 8412471988117571960860) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098593296452) (lf 9150611983537613340730) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 108203214782563847118798886) (lf 6272568601973985820684) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 9371981903129110954012) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 9150593979034708475980) (lf 7583965263) (lf 7583965263)) (node (lf 61030076604459) (lf 8781370836397368541204) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 188425) (lf 1116978478823964700) (lf 188425) (lf 188425)) (node (lf 104465551376534) (lf 8486529186987256873000) (lf 104465551376534) (lf 104465551376534)) (node (lf 122609976533143) (lf 8855473108646722584676) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762097385646) (lf 7305793446681575456800) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4362346513) (lf 954868679756480523) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 7969714090555602108424) (lf 140202833862871) (lf 140202833862871)) (node (lf 2039929) (lf 8560289158177139441734) (lf 2039929) (lf 2039929)))) (node (node (node (lf 92368641532036) (lf 3359035) (lf 92368641532036) (lf 92368641532036)) (node (lf 58827026571307) (lf 8486313007608072929308) (lf 58827026571307) (lf 58827026571307)) (node (lf 15772278987) (lf 8412670166292385923136) (lf 15772278987) (lf 15772278987)) (node (lf 135805726941351) (lf 7231844329804901122060) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 3162479) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 9371720700947792756776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080978823360118928) (lf 8412724220483030745172) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1062978719843958954) (lf 7305793440084505690132) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10537361555) (lf 1035920282600914984) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 8412526040109193527340) (lf 1531963) (lf 1531963)) (node (lf 729175) (lf 1103463281961631756) (lf 729175) (lf 729175)) (node (lf 132507191877809) (lf 972870983906312228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2617548835) (lf 1144026464598868044) (lf 2617548835) (lf 2617548835)) (node (lf 5704884293) (lf 8855392017465150701620) (lf 5704884293) (lf 5704884293)) (node (lf 53332287299617) (lf 8191102041038283653128) (lf 53332287299617) (lf 53332287299617)) (lf 140204310388959)))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1080987064931844192) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 9371972909123995729972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 7674755336560062316552) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 3490121) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 8412634117704157593628) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 8634103152771341254720) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642341) (lf 7969930265536739541004) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5704425491) (lf 3473785) (lf 5704425491) (lf 5704425491)) (node (lf 8855234388183685070992) (lf 8265006128515753967656) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117112149942421) (lf 8412724221582542372950) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574767) (lf 765694402843934742) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87971467526284) (lf 954862086109429812) (lf 87971467526284) (lf 87971467526284)) (node (lf 11732696719070832476190) (lf 8634031084182186917932) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136354476007636) (lf 5903624711100845686792) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1117021359777448042) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973270537) (lf 8265060181606887161914) (lf 5973270537) (lf 5973270537)) (node (lf 130307766132933) (lf 6493920523659648335884) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1187979) (lf 3490135) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 9371909845535072895004) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8486457149184428113996) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915945) (lf 7231817312605183361044) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1237015) (lf 810733704162213916) (lf 1237015) (lf 1237015)) (node (lf 3557187605) (lf 8412670153098246389800) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 9150612004428334268512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203907735727) (lf 6125039693076896153626) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671579287) (lf 1080962875676033076) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 8633913994989921583156) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 8523800663) (lf 8781695110963702595632) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1368199) (lf 3457325) (lf 1368199) (lf 1368199)) (node (lf 7046766601) (lf 7527046286976412385308) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 9372062984415078187066) (lf 1663051) (lf 1663051)) (node (lf 131407277777123) (lf 7453160222693544607756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 2214731789) (lf 3539301) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 9372062967922403770396) (lf 16040452263) (lf 16040452263)) (node (lf 7584096337) (lf 8855464088253328293964) (lf 7584096337) (lf 7584096337)) (node (lf 1630361895557480490) (lf 855765297221894164) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 172041) (lf 810740301231980584) (lf 172041) (lf 172041)) (node (lf 135252682260630) (lf 9371972902526925963304) (lf 135252682260630) (lf 135252682260630)) (node (lf 9076798002144061571222) (lf 9150639028225121796196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856913457) (lf 8781587015776552484896) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123705863954589) (lf 1026926277217255488) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 8265060178308352278580) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 765686706262540296) (lf 17114587351) (lf 17114587351)) (node (lf 136905708437720) (lf 8781623070961850581072) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 352267) (lf 3522875) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 9371756723147742019612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 882782497342259212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027202705) (lf 3342703) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 7822230227550390878248) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 15906726093) (lf 8560172037099036901396) (lf 15906726093) (lf 15906726093))) (node (node (lf 6862900449933387776138) (lf 1080956278874701864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814563866) (lf 9150395803058917769260) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510288981) (lf 1103500669115629636) (lf 6510288981) (lf 6510288981)) (node (lf 132506789224625) (lf 891809487940616228) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013854883) (lf 1026937272601968724) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 8412679166894570913844) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 7305676339897124077576) (lf 123710025113761) (lf 123710025113761)) (lf 140204243271902)))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 1035953265466703883) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 963883583311200390) (lf 9371981916323250487348) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772442819) (lf 8781587002582412951560) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 3260747) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 9150503880653881835548) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062962225558880396) (lf 8634112159970596012096) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66527500738601) (lf 8781695091172493295628) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 9371954913417183887446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 110620845065368920025317422) (lf 7305793441184017317910) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4228128799) (lf 1008905281637974068) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117051) (lf 8412724198492798189612) (lf 140200686117051) (lf 140200686117051)) (node (lf 14899888330) (lf 7231790284410349322248) (lf 14899888330) (lf 14899888330)) (node (lf 1859763) (lf 8781587019075087368230) (lf 1859763) (lf 1859763)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 1144050653854679160) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436383241) (lf 9371864826031473524794) (lf 5436383241) (lf 5436383241)) (node (lf 1099008066820260036) (lf 7453151215494289850380) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 8855446047466539712540) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 9371900864724097204300) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803241) (lf 8781343814799604269076) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546515) (lf 1008892087498440732) (lf 10671546515) (lf 10671546515)) (node (lf 134152566751380) (lf 8265105207707556298792) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653084887) (lf 9150621011627589025888) (lf 135804653084887) (lf 135804653084887)) (node (lf 140203773485263) (lf 7969714100451206758426) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14966579351) (lf 1144013269854748679) (lf 14966579351) (lf 14966579351)) (node (lf 4362477601) (lf 7527136372163099492404) (lf 4362477601) (lf 4362477601)) (node (lf 12913288357932668928030) (lf 8559964864919107715080) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 16712130775) (lf 8560226106682844512324) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 139273) (lf 3244337) (lf 139273) (lf 139273)) (node (lf 128104984289417) (lf 9150359765465805717532) (lf 128104984289417) (lf 128104984289417)) (node (lf 12175328513094792527882) (lf 8412634137495366893632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604689) (lf 3457383) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 7822194198753371848744) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 9150639015030982262860) (lf 132505178595533) (lf 132505178595533)) (node (lf 130307900334283) (lf 972858889278357524) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 729121) (lf 954855489039663144) (lf 729121) (lf 729121)) (node (lf 8120705077) (lf 9150666016837537234984) (lf 8120705077) (lf 8120705077)) (node (lf 1777753) (lf 9150639029324633423974) (lf 1777753) (lf 1777753)) (node (lf 1657386792662138928) (lf 792724797103849508) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 123708011454621) (lf 1116998269764829248) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 8855355988668131672116) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 936823494652755976) (lf 140202699579599) (lf 140202699579599)) (lf 1999084))) (node (node (node (lf 1400971) (lf 3350935) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 7822284264148849655836) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 8486466149786613104704) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 1044912086343516172) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422740499) (lf 3457393) (lf 3422740499) (lf 3422740499)) (node (lf 106114751766697) (lf 8486313014205142695976) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 16175177901) (lf 8781541973183208931348) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944730714125) (lf 1144006673658003496) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 7822284272944942678060) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 5682227753418909384712) (lf 8120967257) (lf 8120967257)) (node (lf 1085498367650955440) (lf 1044931877552914468) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1017911383730471075) (lf 1117009265149542484) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 117111747289221) (lf 9150548929844295155764) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709957996704) (lf 8781415865796572561416) (lf 123709957996704) (lf 123709957996704)) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1117018061242564708) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 9150666023434607001652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 8781650052977196253192) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3342673) (lf 385041) (lf 385041)) (node (lf 96768634470540) (lf 8486457122796149047324) (lf 96768634470540) (lf 96768634470540)) (node (lf 5436465223) (lf 8855491103254022799424) (lf 5436465223) (lf 5436465223)) (node (lf 7584161833) (lf 7231799298206673846292) (lf 7584161833) (lf 7584161833))) (node (node (lf 117108525670533) (lf 3441023) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 7896125290236420390952) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 9371972927815693402198) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192090855) (lf 7969885235038023893014) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6375596059) (lf 1035926879402246196) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 9150611975841031946284) (lf 140200686117039) (lf 140200686117039)) (node (lf 122059885199514) (lf 7969660047360073564168) (lf 122059885199514) (lf 122059885199514)) (node (lf 2007269) (lf 8781541985277836836906) (lf 2007269) (lf 2007269)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 7527028272577902870556) (lf 3288670245) (lf 3288670245)) (node (lf 7047159889) (lf 9371909862027747311674) (lf 7047159889) (lf 7047159889)) (node (lf 61029942616103) (lf 8559955859918876213260) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 3473761) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8855464061865049227292) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 8412724216084984234060) (lf 14966972615) (lf 14966972615)) (node (lf 1117020816129425576) (lf 7231844334202947633172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 188437) (lf 1053928083772227612) (lf 188437) (lf 188437)) (node (lf 12819161239) (lf 8634085125178692206632) (lf 12819161239) (lf 12819161239)) (node (lf 135804250415255) (lf 9371999954911015813216) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372026984762366017742) (lf 882793492458536992) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4362346525) (lf 1035930175722176523) (lf 4362346525) (lf 4362346525)) (node (lf 12953567408) (lf 8412580087702768582708) (lf 12953567408) (lf 12953567408)) (node (lf 15101321423) (lf 6125039683181291503624) (lf 15101321423) (lf 15101321423)) (node (lf 2089207) (lf 8560226107782356140102) (lf 2089207) (lf 2089207)))) (node (node (node (lf 79174032212100) (lf 3391797) (lf 79174032212100) (lf 79174032212100)) (node (lf 127554691580040) (lf 7822230220953321111580) (lf 127554691580040) (lf 127554691580040)) (node (lf 129206375243971) (lf 9150503900445091135552) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526599) (lf 8191048000041778364428) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 3391851) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 8486276985408123666472) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579089) (lf 8265105231896812109908) (lf 132505178579089) (lf 132505178579089)) (node (lf 129207851638955) (lf 7674611227969055965204) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10404098780955983101962) (lf 1008898684568207400) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532521) (lf 7527082324569524437036) (lf 532521) (lf 532521)) (node (lf 6510288983) (lf 9150666053121420951658) (lf 6510288983) (lf 6510288983)) (node (lf 132507192107217) (lf 1044926379994693668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1008911880453079196) (lf 1008918473160097803) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235375299) (lf 8265096207105371308084) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 6494001586253917896712) (lf 6510338129) (lf 6510338129)) (lf 1720444884563640382))) (node (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 8486367050803601473564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12248998395249496195084) (lf 9371909865326282195008) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7047274597) (lf 8560054939110678544396) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 9371756729744811786280) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 9150621005030519259220) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 8560226080294565445652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88521223397525) (lf 864785690750451719) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 9150449846254446313516) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509781) (lf 6493884492663606050824) (lf 123709622509781) (lf 123709622509781)) (node (lf 811091) (lf 1044943972181000228) (lf 811091) (lf 811091))) (node (node (lf 55528357437477) (lf 1008923970718318603) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 8634085131775761973300) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913040483) (lf 7674728314962298044424) (lf 6913040483) (lf 6913040483)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p36750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac4174831922a20c23c2c9030f091fe647f87848b5b22c42d6400d8ff2003287ec369033a0ad41c550d3808e434a87dc0dd006a017244fc4b3113d1f3e3db87cea05301dc814502b80ee40aa806c79d20193fd60288ff49ffb03a47fe500781da401a04dc0730135025e03980968c671e7c319446b80f211aa113c04f044d0a1e03b828684ff01dc13f428180ee0a02141c07705053fbe03b8fee850b01dc14245158f42145220cc051083101960258064812b01cc04a409380e6024a04cc073013104f6026813c8c631e7c31846398f3e18e231ac79f0c6918de3cf86368a371e8428d45178f42145a289c7a10a2514663d08518866f1e8c19b47cd8f3a1f323e8c79d0fa105be03a816e8837014420d441d80a2107220bc051082d1f2e3da87ca863b1e8c18e501587ae405287cc03920153b0e0c28ec2a1ef0b4484e4841908209ba87ac6f90fad43ce30b802ca1e31bbc3eb484f91f2213a877c60b0dcd3b0e06f8073012a3fa40494e6b9cd605d40b98e369cd739ac0bb8ec2a10f0abc06b83b505c1210e8438842a1db006c0148418a1d717c427450e9835a17b40ee441f80a2107a873c5db217b13ec2ce4875916e21d2835c2b9008e067485e883920d50e3e15c819d06d241ac1c7883990722414438489990ee2262872c0fb0059438e0d480ca9fe301dc7f850e180723fda86fc2cb0e91437614880d120d10866023821890231a1481240ad902202b286dc0ef0966032a86cc0ef21af12d4065480390060202030c25700c1019e01c825700cd017e065801100bd227e027889e9203191448088d2a1ab0f34860485b90b602b2869c2b320d5434607790ce9127245444950cf80ee0afc06550cd8602032a865c0eb03b943263ed85ba986703848634c31986630dc3888c30a18f013c16080caa18b067403680f52101430e2ee85b8a0ef41dc0564815902a02b2860c6c708ad42fe2d285b69017202c056506fa0de084a480c91712021e1285ec369071542ee1da82e890b7216c10b507d8fb60e32439c8eb10e51fde00680ad20fa1fda422c8b7108942e61628748a16f14f433b50b5809a06dc29c813c911321dc4444803900602b2406c80d015942ce1628770a1630b0c1d6426d80de09b2857c91d10d3245c434489f8cba10723fec7fd113d42b61c183c0921724344854813902602b2855c8af1186248a450c9171141407618c836c9083210480e82e0a15308741a450a783ae0f0a852c7af0b621f82851c7af0fc1428601a80dd1165419606f90649233246c48c9050a13f2b5c2d48a38a13b12dc065509b806e018a84cc1eb0c86086284bc9051071420602280ad210204d2433c91b10cd425607685f103c10b96421908705c9424e83382e4a1233f9446250798f0a41e4462508f922a210a42dc85b107142360eb83c4a117011c84548039016244c40147fd815a1ff440a480f901e02b2441c905110520f641e88b7110d422e0f58212a1130f34293840e900b00dc805407f80fe0b844029087922a2152842c0790962032a40bc905102d420e06b83b720d1420640b885b920a203a3fdc7fb10b54196039818520c920964758824a0ff0edc170405d80960172410c915104141f648a880ca0f70eec1d65077a0ee204a40cc81911d620ea83cc91b11fd41b603b906ca0ef084483ac7fb107941ce0eb85f6a0e3247446fc91711bd41be41e80ad0ff6204a836c2c9050541ae0f58210a0d30b84833c0ad10a6244c40550658076024a811d0230fbd018e025806291ef24843ab87ff8ffe23da831c7a70fbe3f9e7f387c89ff700e47fd5061898a124282fc3cf2002106425f85f2a0bb1c9c3f847cf8f4216043e7505b83de07c43cd5059881217f433b50578f421f5a82ac0870931414e3d486890f9141463d387e090bf245c42f504b8f46412a827c7b1081a14a2826c52f028e112a825c31b066d41260dc83ad0192176a823c7b920851f2e3ce87caa08b1c242068fc0a0871e743e7504189be1dd240fc7b30fe12006400881ea07f1e7435587b50f991f2e35587caa07b03ac18548a79236229a81dc37d06fe0c9c1405039a0661e6a430c90d10c140de18482f5019540d63ae87d6a067009c014861aa063021c0ea818aa05f074c043818aa05b1e243eb502b859209fa814c2c70501409e3778461092140963ee90238eaa13ae48c891b11e1138e27180b709d53e9e009802907fd3a2674482911f4d40862a3854102150cd63d18334885b10b470884291c1110b621f8e15085a381a80fc2e5106b20d480ec91310a5406e05b80c703b910fe21f84271c19406647588188cb71064328c6510cb61e6a18ec31d0669405e05e80c3005915363e0854d00a212e420c501580a212e420b501381ca06a40ed50118ee21de4162900f8986032a806c7b50fa1402e07288b38096017a0f1c9131165077e0f180b303bd1f4e3ce87d2a0131e743d987cea00f17bc802c4b509d1400e16287468aa7154c3c8854ca00312cc7ffc051079e10627fec4b309d13fee02580e900c13fe602584b308313fde02580e900bd3fd625984169fe71e2c3eb4ff185960a0a7f7c1ed04fd3fb648488c7922e231a7f5c78b1fd31bf43eb4fe7920e3f9648d89189fc713dc27c802c9fc30b743ad4fdf8abe13247eb4fdd8aca15dc6394fdb85ba0a4a7ecc4cb099e331a7ebc40d088d) (ReplayFast.packedGroup 6 0x1c1436651cd8c161b828e5c38302d20df43c687d6a39321ac516806d00de0dbc1c1838513a6471e0eb83c0a38b11842cb51c391b6226a8e0c1690b3146fe307802ca37b04841ae89a0a3770c141e251b985920eb28d3c79f21e9467e1f18620a2b3047c28c50cd8c1e18340164e7989ea165a72fc5a713e10bbe17790cc9c8745643f7486fa36617da435c86b233e28342e0886f0f221fbc390872d0e5e1fcc493806900da01c4035806f0a0213ec281841f140639e42cd846b09b617dc0d5917b1cbe396c293813d1c8539e628187910fde1cb439787f30b2a06c48db80cb02de13841bb85f722f639e2437c86b233e28342e0892700d2469c49e859910de05948db87f490df0e0c8d3893d10d6467c50685c1124e01a4036806f0b3205a40b289bf236e1fbc3c3886f06dd46de397872d019646cc27085f6a34f469c2d489f0a35f1cbc06551a790d61e848d7886b233e28342e087a1234e1fbc396872f124e01a48d985f70ebe1f5a8d9c1d5039e032a8d3c7930f4221ac8d391af927a1f5c37a85ab13c5469e3d0806b00de1f5c37986f7230e285c4c288e510a20a5c10289a102420cda437c86b10da23748c387d690d7467c50685c100da01bc43791a713c6169c2d589f1127a13d42cc8169137e46cc8cf8a0d0b8221bc51291a713c6169c4f887a109ea165c435890b235e1f5c36987eea35f1e943de87b3140628a434d91a8a3570b7414a51a788c246ac2cb486f944646bc4f18a2510de1e1c3d287bd0f66280c8d38a2890df288c036807100de1fcc3f783830e021b34472886f06de0e9c4df51b585a21d0a8d3c69b2352242446f91a6a35f467c506806d00de169c2d589f1127a170427a859902d226fc8d791b386de0e0c8d8c7bf0fe546be038806f10da2374366870122a546b68628a28a3571e2c87851a98ad21f228d3d19321ea285a8d2c2ff0789468e35887cca34309ec371519fa32216848cd519d8f3e1f5a8cdd05713e1466613d837aa32f0bfc3ba51958dde1be45118a17232701c40379184a32301c4035806f0b4616942d089e3127a27c437e86ef0df226145118a170c021b3c4728851052e08144d081212095463e48588e0a31b0bdc1df518b85a606ec1e15189896a1384065518780e201bc37986eb142e288c8c2c6010d9d460e37887d6a30312f43a1517f808e221c4419075101e0014109517d80e212a4405517b80e6037c0655179a05e032c039818aa2ef00f404a5175835a03b486b5173855e0ed41c551718c221b8201ac03501291d9e162876722df12dc3a1516d8b9a45ae27d8596a2d306bc080816ea2cf1bf424b5165816e02d485d86110e89458e3de87f0a2c30b0c88b830e80cf039c033515f89f616f42cb515d81f6069c0bf816ea1df1bb4877410982de04242cb42e5851607a4172515b861e0324273507780da011c15c819d20ed45663c387d6a2af14742dc50f38c3243ca332c65f0cca1e6a8aac0ad116216d28a9c7bf0fdd45461ed83d90f35453e2598418a29b13cc289448d853a12328a5c72d0fdd45262608418a28f0c6c19a51458ed61f5a8a1c04d036a032a8a0c5ef03c144fe3de85c70fe544f637786e6a2771d2c38b51398c1618c289bc7210dc944d615981eb00de011c83b5133858a1d94187513184520172871c04d21c544be3b687d6a25b00240b0512b875a44a61908380a24f1bdc1524395872a032a892c2c303724362807c1b9201d448e092812d01fa0cd2890c7470e8a447e30886e6a23b039c459511b8e46032a88cc51d0279445e37a87d6a1ef06d402690f6a22b18ec20c5113827a00a420b511187aa100a881c4c32205443e1e78416a21b0d0c19d879aa2170ab431f874f0e2d403e168900ea20f12fc88351098c2219ca883c5470839441625f8416a2071fb485d510188061be424a50ff8a8e105a86ec7690fad436e1e790d58a6a105a864c02b080143163ce87d6a03f0ab431f874f203e084a860c527026942ee1688746891b123404b50998f7a1fba844c2d120df130406542e585560b94137505f879e1002420c06f051607a442043d587aa0f4c3cd4ec38f7a171c3f7491b9042057a03fc0d100660a4403f4917a12e434a48ac03b1d850d3e09e87c506910d1e1a38793069d2106155884080ff01ac03f491380d64372401c06b10052436023906e90b7011c42d465b80a2196a482c037116515362a6854e871f011c1c74903855e42ea47fc071218123e603890d491df12bc86448ed85724312475c0492131239e253908891c7014482f442d8cf210b2030c05100c1235602890da887f110421f4211808e0842040c06b010109be037826e82bf01b40af416180da0582229c07108a5103e024840e842b011c10a4213808e084a10bc047042d04d6022813488a301c4228445580e21152138c06f04e1115e03884569193243446a48ab921a22aa445c90d1115230e48688c8913b245c44e484b922e212a414c91710510036482800c90672414419480b9226202a448c91311cd2206489889090ff220443f486f910221ba432c88110c9214644088509183230c46048af918622ba452c8c31149223e461888e91bb23e447148d791f2235a446c8f91119232e47c88ca8ff3246c3fc48db92362372468c91b11a121de43b88ee917321dc46d48b790ee22e245ac8b711d922c647588b4905f)) (q (ReplayFast.packedGroup 6 0x1e403a85c10b35395e03b8e571cca05d40bb8ebc9ccb395c03980771c5a05cc732523783ae062a91ac07900ea48c2919d233022604444c85233925e045449a523189ea1672798c64f0f353ab637b82a290db09a41b886cb11ba21b272bc07300ee01d472b8f3102f23ab2917c07900ea13ec2e7859ea26f01e403b9136a45b13a424a522b80f201d485e522980e6489e03a818a9cdb05dc7365225858e07b411352238de61f5a910c03d012d487e59783e9163948763bd877f0a51486e0f981f50f3548663cd81f50701485e03782ab1025485625483cd0c86103a909c071094e202a908c2b9034a203a2f1c5e30b71483e3d687dea41b03ac905c1ab0195482624287d6a40f03ac0d680caa40b130420e5203857e0a0418786eb0dc148063b784b309cd37e69008df904723e3a900c24b046609246f449199232241a2a9c04d0aa547fe27d91c0a3fb180431251fb88e611bc71951f78eae47a63ff890ea39f38ec0a48e228aa701442a951cb89821fba8e1c0ed01be38e28d5c6c70e31468e03b82c90195465630991918f861e6a8c3c0b7016a1fb43a24a2d85fa1bf4421c089054509b615582e1108609b2514c2ab03d20a2c1374a25819202dc511c227142f005402e4a0d8ea20ba2501c53513e312fc20e49e38972280a4e9c37720550c5614e80e1012d0c3618a80b5061926861c8832106f52616048818e92cb25944c28afd0d2630324c2c69d0d1e2bd24b2cc1f15f61a5c605493d878a44942fd486b8bfe188a426c6470f4b234446244878f72468a203c4fb0b3104b607d816e824f04b40098126823b1c143ef406b80d624f42438a290b52169408e406b890e28a43ce87d7080e28944358a2d00d601bc4268a170df6473c376898511ca2374511885112421c1414a886b145a121c51482d305ba0b6c4e989650d6a0efc3e683830f4a1f7a426c4871452213437e89e32322169c08eca0d13e2161408e49278b7e11aa426c985124e04342438a29230e46544f191910b4e28344f8858509ea048428989a107c621328c3c407144a01ac03788e510a20a548d5919105a6274c8468a0c880f249c2438a290f3a01ac03787d70dee1bcc8c386f5130a285c47289e310a2169c14b840713e1249e2438a290f3a470c4938a0ca387121c51491cb235b16148cd4e5f8dd61f5a501c3d70831249e8c887d691371bec3eb411d823a472c424c4f50a250c7e31088c311c10476424811d130a1bf48d6411d9092280c8e5803f07c60434493806907ea0fbc50b884d13420474016831f06692136035806f040a0a5c426886111860ccc3c0862490930f8c5018487145201c4035806f13c6397c28785ab127a04844d091c3130a47a48fb884911360a5414b847f05a607f426284cb12ca289435a91f98de61de28fbc48714521e7446d91cf0fad47a64c289a1007e01c40358a17080208141e8859d030639c28e1c48714521e74038806b0fae1bec37b86f1142e289451184cb2326470c23f4407840a04844d043fd87fa005c20351df8f1e18ca8e9c6b10fa5280e50191cb93e2169c4f191ad0dea1bbc8ca86f9144a288c4708a17239318044618691237b0fac31051ad890e46b2748c7b72085280e28a8791090e410c5144487a37a3a444f884870aae145427985651405466e27a85149d2315c4243d1e9142e121c484886b145a1e9c8ef49bf88c2457a243d1e9142e237c8e98487137e283446f918723d2285c748893d0b52466a748c7d70f161e848e48e5f93e2169c4f149bf90d2231c8f48a17237a01b403785a30b4a16844f1893d13e2118427a859d0a3205a41f189bf06e21a543c08620890f47a450b8a250d1e237c46391bd10d628b43d387c700d6397c50685a113e213d428c851507c6155c2d186210f92278c2fe890f232a1ffc35c84cf0eaa1c04370848709023a4272fca25237a472c4f18e5f113a01c403584f50a320f8c265847ea39747a450b8a250d1e237c46391bd10d646548e589f109ea14641f186210bfa118437386e10b2e0b2c2df8746a39747a450b88df232a11841f591e9142e1a3c4358a2d0f4e01b48af8a030ab61f244838fe510d2231c03786210b5217f43c0893d0dc20dc438089bf23961f7a8fac4f50a3146ae035806f235547a68f4890911be46748e7c86b145a01c403786f30dda473c51251eb8f4e182c230859723d61b828f9c3f50a3147c612d860b059e1d228f7c7c50aa947b63e2834a8a2f13cc28b51eb8e0216bc3ee51e990d628b43d3857d0f921a6c51291e78de646728f2c7950c6547762798514a3af236c42451bd90d628b43d391bd13e2169c4f191d723ba13b43ca91e5142e1be48f389090f9219e431951e7821a228428483e30c6d47968ee84ed23ae46f44f8810d23ca242445083eb0a1147968ee878b23ae46f44f885a713c621ac51687a70f921a3c88b8a24a3bb475c8de89f10b5224f42d389e30b4228344358a2d0f4e477450b91c91212477a8e4c86911be47248c989bf1446478e0b491e188c216728eed1bd13e2169c8d389e2a3af46f42b889f0a37b21ac51687a709ea46f449e91d70b56278c8ee8a170df20fd428985570f9219e431c51df8d2a1f228eed1bd23ae21ac51691db8f4e1a548ecc57d0f91475e49e85ab13c61e8448488df232a1f5a8eac3f50c6d474e8c98a22a3a31e8c3eb51cf9446) (q (ReplayFast.packedGroup 6 0x1c24426532f8f1e1e243ca825320b60b04113532d906220da752c03d0125367e6cf81471d4920262ae8563100f15a4677420b807222ca040c2ad03ce0a440408807101220cc3fd820b06aa0b82995c0e7259d4c8e0328063016e005c20b5311809a4c8c212842b1e351d7606180c10eba1d12976c1e726211216061801f001e121497684009cbb05e40b98e5c9f633ec421b843d1f7d3ec67d884431f694ca631887950a314c9e2c7858d264b13cc28c4dc59b8237142108dc2a64701340258dad264310846d8530788524c1a98fd1e90ea94c7637c86b89057030c058876909ce1be436140818522020240ec6090c611ff645b881c83c720ac0f185b489a71ff4269531b8e121912980d301088d3ece98d8fb3088a3ed298dc43b087a3f0a98cc425086210bc7dc5317885e10ac2188fcca62b07ac486508b8566422a6c7c0c3016212246c784e6a6271bdc3eb531184564b2a987c7b30fa14c0e14682911b9d3d2628893030a223d22986c01b001e1e8c3d081289b0b383c23b8d84a59305a4964521da43a1912985c0c301621da424184e69e93007c00784030df20ffa7a3cf4708563d22984d3090882110c7e153099f7611147df5307884637fa982c6090c654c0e00d800f23a204a2980c88f12214bfe36186c10c1218da79ac0c101621dac36186fb061d19d62ff86208ce319d43c786709cb7396c79a81771cd1396e0bc81731cb54bf63c1877d0a5147ce27991f2a5f71e9c3ee52f988c21b826dcc6fd012212626c7c01f001e1bd437984009af3030c00f89ca9aef35dc6c78d7502ea36326bbcd771af205dc6dc4d7782f205cc6bb4e1d840a189a6d0c0bf0162078470149cb8dea1bac23545378a6e368470e92f90d6e272c97a8355135e133c4cb49cb9396133c4ea52f99b424bd44a952d98f661f3270ec5370f9a4b6470e4fc789de413a6d0c5370f3a0144026804b0036003c97092f51b4204a43eb8fc725d6053c97c8421027e36ba97cc04d009604fc6d652eb80a24bac97bc42b086e3b9a975c051009636666cc84211b2d380e026804b25d5368682392d10a6e030c05f85810bb63c84026804b085610846da8e03027e14446d04fc7803e003c31784029c3b01440258e1d1f8e110c7054e1d885610a470e4f2180a201340258e0b028e3c8297ac7b925b94bce3db92f2a5c7030c05f8051009a4b8c2ed52f380a201342798550a5b3030c05f87b725b14bc60ee8ec49c330144026804b1c3236d42908e0a8a6f14dc82352e389f6154296cc7b30bb5369e0a58da68a6f4b6429b92e2a5d73a64975814d25df050c6c552eb809a3a6402592e99b4e04fc6c74e9982a6053c0a38e98826b086440c81348a6f030c05f85db0b0214dc3ce801b001e1f5c97292eb25d24b7409452ed8dda11aa975c04d0096053c09f8db0a5d301340258d9d028e3a8a971c79d25c64b9e3eb92e5818602c427486f509c94b8e026804b25c54b5605880c325a94b8e79281471c254b863dc87cca5bf05a40c452dba5a2254a96cc7b30f9a1e7496d90dd25b14b76027804d06360d324a9d2dd12a60d544a652dd86be0d644c552d9817e02c496c52db818602fc05884e925b33c2496881e09e1301340258f091b62050c6e24f0982a6051c78452d78c1219ca96ad0dd09d14b4e02792d30492090c7ab52d3809e012c6ef823f1b99255e2d08956a4a3030c0589250a5a3013c026839d068d4b3e12b8064a2e7065c8b952cd876208cc17452cb855a2432964c32106f94b1e29e813ca58b079c15d8212a587144c09452c18072018a95fd01708314af606380b703c14aee39986110cd94ae63df87f0a56f0ec412582e8a56b066c07a8134a56713f41ef879aa5630acc10c52af807e1002956c1a102694aae22c916ca47f48fc38b52a986be0d5457e52a787f618da94fc1d9253d492e25e86d907be11aa32fc5c71d8644fc2bf924b0be60cec27987a10a96144c800865f0f354a960ae844f0b354a8e1ab8bf4a5431704941529f89ba17da94ec44f0d914a6e94d8111022a2a7294dca6502262f8294cd299125a04544995299822604444c75297809a04f401080caa52b013c113802301954a4e4638620a5231c9c947c7bb0fdd4a363d487c8a51713cc944c7c50f354a1e1f592858c021882941c7bf073a1fca940c4fb0b2e278c2aa527f87d21a54310527d89ea17bc2f8859922ba466a93dc1ab234549e636490710fb949de3d387c8a4eb062c0c4803b012d49ce2308496a4e31f142a5526f8c020c7e18f86c8a4db231446d86c8a4d71c0c30386c885471bf404882a2a4d300f404d511f80f201dc88f52678c3a1af2932c3bf24c70b4c3ab5261918623d292fca2b0d0e25ca92ec07300ee1bec152510180f201cc01280112202124a92dc205052549662d089f6a0bb1eec82e525783fe189a92ac4cb0ea9394603c80750b35392e92a8e5108de392a92ac47308ee3c6a929c7b50f9949463b184e8a49f0c3c1e2524d8b063a42925c4f30b8e1ef42a752499fca1f7a922c07900ee43bc039802500221bbc92251378dd644da923c6e70dd21bac3a352398dea48e2922c403092d490e46588629d5b01cc03b82ff1d5948de0398075246d49062bf91dca47f22d4409523d9d7205d4714523ba47607f41028962a477253c0ff899ca47301e403984db09293af630086229ccb) (ReplayFast.packedGroup 6 0x293c169925aa6eb4df49b989330b4e16a49b5902927124dd40b491ff0316118c80b859903e61e449c0834ca71316a42d39448a6e324dc547536b926e2972763c27312660de4132844f17962f945f08601230a43144708be9118649fa655c32107220df24f4c7c326b924de0b48129031924ce013802926e10de69b9837907be0f4431b437988d6405c0fa830187fe18da139cec708b2431403c827326d605ac0b4942f285a0c041bc85a527110de69d08bde860316842d490c500f250b49d18a6284e73b1c22c807904e64f04180893706f216944998caa86f324dc763830113d23fac1bc859893d309cc22c807913d232ae065938b074a50c249bcec700f20c0422c93c1218a16842d487d70f161e1c2cc938b009a014449b855527512a6ea2a8cab1512168c54d4cab8b4a16ac65554558b4e16842d48a8c9d8f4ecc8629455285e3b1aa2ad3b300f2515417f87d7278a1e2c2358599003e0ddc9c583c301be0a9aa2ad0c51d8f3b1ca2c945528b72a942d58cb4a8b331442d58a76a8af32c42d58aa0a8ab51541ab8a5ea8ab16ac1ab8bca9d8f43142d385a91d8e29729c4d38914bd514e17d82a0a8a31c445e0544f8c423fb493b544d8f5631faa25c58f24e14e4e1ab93929d8f29d41ab8a969d6f3adc76381751c8151261ab8a74a88f0d5c62c54458c121a9431953c589624f12a21c50302da1662a20c391077d50fe258846aa87b1c44907943b87060efaa1cc3a7236150de1ab8c56a86b0c848ca543387ae12e423554318b321e641be53b382d24eca9b2d3650fe550b626d87d70f1a1e1c1bd942d009a013c1a6542d85de50b41688774a85f0bfc150542d85de210c065542b802a100aa14c4811091509e25884e8a84b1ed433b54238d421a245a354218f8219daa0fc77505f61afaa0ec4b10be5506e03c8fe30a2614541e8811b00595066935918f27e54dde03c802d02464ddaa0bc35519254f2e9e58ca0a1cb01e4289851507a24392a0ac3551941503e00b83d1281d504e1fb9158a82323844619284a81f146407d8122a81b022424c540b83620eb2a04c029002e04a2a03c15d031550161aa8ca8a807133c34f8754a80313f401653ff844219c29fec2ef0ee9152e3db854aa7f708b432353f9914a23329fbc7bb0ced4fd60fa8632a7e71a0c94653f186ae32629f7c69b0f914fb633c9276a7d71c243419062a7d30d5c63453e781da13a29f2c68f0ead4f8e35a8638903b1a9c40e4e918aae3a429f0c8df27bf23cc3aa53dd85ee0a9a9edc6a724a5340e3d687090fb933ee67d8d02a7b303bc18953d78f6a19b267dc70919f534d638287111a694f56382871119f94f4e382871118254f4627f879a887f1ecc8a5442d885a10fa9e7c35719dd4f3627f813923dd4f2e1a9835716a94f2686e86309adf0fac6b753c789ae4f1625e8774a7870bf415353c182d23fac2cc4d018e0634029dfc40d0c894ef647086cea77749dc3e487ab17f14ee63848ef7881a3bda9dbc4170ced4ed6097852aa7673fcc2cc53b18e0a418a9d7c92121494eb646e89210fbd4eae1fc86368603022418053a989b6162c2f953a78e12483a9d2c1a701950de622c807906f20ddc3eb93a52716137404485f701d60a9a9d2c787009a013c1a853a395720d5c53d53a199de0d5c632539f85a60a9a9cec3f909310c0618082a6a7370d5c64053998c823f9a9cbc3571a094e568c7928ca7270d6c58a53918d224a1a9c7c2ff077d07160f682c7050d045e08b81c51d894e363d987f2a71709cc0b580caa7132a949c3c35714ed42be85787dea70b0e0c1e151eb8dde47aa426c67b10994c6e3d6931aa59b0abc96652b7855e4ada506c0db1419484602392108bc712842f1507f81ae41fa80fc237203d4c660748904a6131314984530788624c1a7d9d3191f654e0e0cf8160a5530d8c954528b8f424a2a900c0ef24014836161920c9207035c48148f9894a23e2477c1a511dd23ae15b88ea91cf0124473533d893a4cf29c0c1a90279197e3de865ea6ff19ec435448d81c61232030c0e700c1473637691cca65f194c99752f38b024bca7f7c2c71fdd4df69b49373012d4dee3568418a6f311ac27a937787a214629bac46b00560f748e08284a6e7005400b937185020324235536f82d2166a9b6c16926d716643cc8380a6d302d405b8281005611aa9b3c4c30596032a86dc4bf21b54d963c9837aa6c7081414b536182d24d129afc6a70f994d761908348a6b71eac3e453598d5e494a9abc39d25714d5647987568d031a040ff886aa6a71e5c33953518c161bb4319534f8f320d32843c28b210d4d360f3822d04214ac60f592b09e6f1ef427d85cf0a9539b62e784069cbb39747368f369b171ec43d587af1ab905460a88d8aa6971a449a353178d221a1434d8d48a61310ac7d8442da61210b221fd3091c2a10fc70d5309a62e4c229a4c7c50a8e0d329a3c69f0d362d3206ec1e70572084201ac0dd00694d1627a8598a68706cc09653418f360f5499fc61500593f9e3d38fe70fb94cf61e5846f08a14cee32b9148a05307b481453398572216a99bc0e500c94cd68a983aca6671bbc30b845f0dc1295699993351496080452a533583fa07fc53253339472291c1028a3aa66303ac185931306251d0603c804d068a0cf482d879b07be00b239fc73f01921d02426c5ff10d6)))) (q (q (ReplayFast.packedGroup 6 0x1e6a8cbc6f7232d4e5623e867d27294e1e1f4944ea6e311f483889e8a6d31bd48624b93840a08045694a8986c62f0a4f9c363179127a638887ad0fb924fe1c88937844227a2340c0df012509cea1c868104e61bd437b893728ae4da413986f70dea24dc3409371154e2e4c552844f0de62a7437b8a51040a24fc30086f515120fa431288c511b611f43648a9f0e0227ca5c9c7c7270e0ebc5c953a98a4e38f29b8d37126d209cc34085ab0dea1bdc65a93a926e631429d4c6f506a624cc58e5371a6d21a0413986f50de635e437b87d5275216aca21938b040a4dc422789a1237e099465791850cfa2384461886aa7531bdc37a936d8b562e0a9b4c2730dee1bd449b8681179616ac52f53658b5229a2340d4390d011fd62d38a96887f1bd46bc86f700f21fd49b284bd0e5e4da406543dd8f664e3421f87ef08d6492c1ee859906ea1e6a340c2730dea1bdc49b86810b524dae2d38a928d03169c34051d7a5da38aa340d36d23ae09cc37b86f5126e16a437a9443089e1a049b5903f152d4dae22787d50dee35e437a93a90d031bcc37a8a8f040a1804548936b11c2230c3408623147e19f44998a96a75346fca24539784022b9a9b6c2730dee1bd449b85a726d94dce19089a107221ee48148348a6db1bd437b926d8b52293a8ebc2730dee1bd449b85a70dea16a452e51bf8f8601e465589a10b2a4dcc90d94350059463e2d887dc926f24dc9b649f58f720d224f9c6f528661bdc33889f3205226824f9c7c30dea50cc37b866d0ce20f7c112822108d602dc258830b0eed24ee3c887f291cb463c3644379921e235c3224273a8724674472893b06f209cc22789f309b617cc9d98557154e29445508a5f153a081430091d7118a232c46d890f08fa1b2454f87010ee219e43559277154927ce86289f2927f180433c86ab0c4624fc54f49f3889e24ec47289f513e64ecc5c9caa514ee0d6ca3c8a4093e7113c49d88e513ea4e5c227893b11ca27d41ab8aa51a1a33dc677816923fe4db4300832119ca09944f986ce93eb2f9452f8beb17c22f7c0b491ff26da16645ee82650f3246144f9c37d11ba0e0c9d749ed8c0e1c449df49818c7218cc1fc91be91cb467449d837908b209cc9d490c509b617cc2ab85f700f2113c4728b9324da26044f6820513ea27cca2a8c6a93eb136c03c844f0c02475c46288cb11b6243c36487010ee21dd433c927713ea51b463749ed89b617dc4f6945518cd260626d85f7130251545bb526d89b617dc4c7945517712e4e26d8079089e2fac68389f9172633e4638946d040a18043ba926d23ad23969e788e5272e51d41ab8cf7040a18048eb88c511b611f43648cff0e021dc43568353166923969e78b6117ca2f845f4860111ca19e493b8909118e237c8eb847d03fe2f8c3568aeea79f2fac1ab8d0ca7534314139893b279e16949d48c64a8f30e44a3bc305077d4f3ea3985a5279d51d61ab8b90a8e716945ef546f8b4a33c2859d0b30ef151ae3598778a17342e43bc546386424fb63e1834c950f1edc3e8493ba33a24ea526c4fb24e124ee2d4837908b21174139893b28d6136c2fb93b328e629349f69463040a51bc26d8079089e18048eb88c5119e236c42886c90e021dc43ba82d3053201ec24c8403001e51b45428a870d5611f453f547386aa4fb2a38c35514c951ae49d85a928d551be8628ac8a8d74ecc86294678b422ae2a31d0c514ad4fb68628a6c949b4ecc8628ac0927f231446d847c927716a41bc845900f2518c49d8a4d09b617dc9d9893f06ae51545404a4da766168455a493ba8c616a41bc845904e601e4a33946b09b617cc9d985571276136c2278601149a08148eb88c51196236c48791850d92099438089a10ee24fb45434a4da752293249dc4db0bee29f449d9454a8d7519c2d48273276616849d48a7aa8cf0d5ca31c5a928c64ecc53454638b520de4a3584db0be6155ca33844f28c551b60e89036a8d74ecca34c5a114c5518ea3193c0a8cf4ecc532546593420e44a1648e583760ebc3b887790e020b143a482d301d61b243e1830b11ca088443f83b907064d728ebc60123fa188c1f1867909321dc43bc807b0e020b4c36491d70531518e30088c51196236c48791850d920994380936d0ee24fb453754558fae4a7c3c69454a8c30c143ba545583a240dc065877507265152a2fc4db0bed517681b83c492671ee4499545585960deaa28c4db0ee150c618382f3019550bea288bc8a85b40a49ae53c18d2a4a1a9d4c9a107221f5c814878726b94e8e602871117f94e863d987eea71716ac65653898b562f2a936c70124d94df62d38a8ea6eb169c53a437986f226841bc936d26ea4df452f8a7706ae4314552537d86f24dd42d58bcb26da4df48628cb4a6fb0d5c4d09458a6eb4db42d385a914ba4db42d485a726ea431454b537593424e229b8c35718a14dae54c847d1521496e1ab8a7c9d8f1ac43b849338d6e1f3223ec6070e221b221bcc273089e09944998379218a496c9b58ec7126e11f4550493792664dcc9be893688fb29445448a9d040a461447088e5118621448fe847d052d4dae0b885ab28ae2e0c5e58cad196a18048c2820511c2230c34a8622a4b743142d385a926d6496c9d98a92a6d74ecc54b525b889e0994139937d26e624cc1bc85a70b524dc48c288e510a24dac9ba93b32882) (ReplayFast.packedGroup 6 0x14483754f9840a19fc435523182d248c2a7bc8cd111e1132a72c015004e5392a7ac0b70bb521f63ff887ca9e7113c9355061889e4182a78c4fd0f3553be22783e3092153b62d88d02a9d7230447d4097812e063601e818ca9d316bc2aa54e787fe18d2a72c129012d538e16e8756a45b0054013922c99e323444784cc999e2169c66454e18b4e331269cc7031a71537e37c90c4a9bb16842d18bca998f2f7c2d38bce996b32d466354db82d232aa65ac5a10b4632d2663ccef0b4e331aa6cc4bb08d547a6a1491e927e5535e48788d70c8d53563048634a88b1bcca2254d38de618e204bc189031a037c04b54d1802a00ac1ff54cf807209728c8c79f0c124642a66c60f0c6d4e7637c808d273953162bb8cf0a9630b6c149522d825252c281dc0b92075337e25d85da901301cc03c80af017a48b21bfc07500320dfa403c8070ad615ec4048ce4900f201c2b894c4900f201c66f54cb882e19c2a64c4df0929531e03a8023288553162ac8d14a98704f41a354c18096013c13054bf82361462a5ec4bb097a4e82a5dc6070e061b2aa5cc69b0d0a3052a5bc5a317a952d6265931ea96715ec2b48beca317462c3ad54b1a9460df40d58188a95f1a6c3508afaa95b1a6c60c54ab8b1a144a1bfc37d06fe01dc193432980ea01dc1bf4327864e0ca401654a980ea01cc0c654a78c1e07da8d6c169235952962678fe0a94706240c680df03c1528615f8280a93f0f84016549d872e1fcaa4dc5a319ad52661fa949787a211aa97dc70525f5494e33c9252a92b1f0c11086090d5219ba9aec39126b9524e27985810a2550a638486830ea9503e339866f2793130420b503b818a06e481d437b86420dea40ec6f910394abe357900ca35b0c841d3837c95272a4c2d085a515412a4e67585a915692a2e206931a90c32a4c9e4454b87220f0218fc4f30a9509ce13987a109ea218418f8585235a17cc289942915164aba18fc27326c20c7c21f940f14d2520e2d58bd4a81f503c1ae8ac8a81f10fc2d5835d19ad2186139831f10c24d849e49361152716942d18a92a793330c2d58ab495171bcc258846b07be0f449e443dd85e6096218fc273063e0f742c285f3096250a423584f507a2144a1eec31f04e61e84545911707b92a2e18f903f04e613d42cc831f10c250cc2a59361281e11ac25884bd1d8e113c9b08a8f26c2515ca4985a30b4a2a2ca418a90a927524c2d58aa929062acaa49ccb929063302a48c5a514dd523e102820115b5152e2c0854aa91b1e04199542d840a18921bdd42d06f5522e3e186150f3552261b18bc09af31e543c88d78a90b0fdc24c547583061462a21c38106fa0b2414053879fda1f228dfc321251535e6111867690c309cc21fc7a1222d0c7e9c38273063e1e843eb86f526c22184a3d87a10fae1bcc9b08ac10dee13d42cc816b087e2b3c37a8d792886113ca3e857f155a520c8df8ac490c34e1c13984f50b3205ac18f87a10fae10fc37a948528e9189643088c30666520431254858f421f5c37a86f31af21bdca219361089e51ec2d58cd128fa15fc65e9483237e3352a41c7af0c021c4423e840d0cfe23844648644a8eb16ac66e5387863e09cc27a859902d61e843eb843f0dea1bcc9b0835d28921804a3e855728ea16ac5378695270d51d613984f50b3205aca2193610f421f5c37a835d28aa10fc6bc86f717b651d48df8bd2a8fb13d4a415475889e11f4470890b28ea0f4423584b1274617caa3ac5132747155c829443f872e10fa9bbcc890b4a2a129a0c6b30c7143963078632863f09cc18f88e58de6415a18fc27309ea16640b5944326c22394872831f26c2390e1aa8a84863f09cc47284f526c2510c2cc816b21ca505c22785a51c860c7c1aa8c88a1cb113c60690e528fe0c7e37a8601063d43965368e43a6ee51d2472d47d06ba2392496c7c10f35239613984f50b3205aca219361290a11744728a650d2a50e453790e51c8615dc49650e5a6c213d42cc8a65287229bc34a845d02d6510c2ab892d94ca180449686f50f4201e42279277272a242453388c711be0c843e186230c421b243cd8a5507c61c0430a86ad044214640168671006e00ec12e849905e62352472c27309ea4d842cc944302d6521437a844f0b4a521c3008e430aae52245de84db0bee15fc34a81db177603ac3d587750f921c044724e4384e613d437a94290a260fdc2f984f50a260f8c300859928861e8403c844f132e439434a8327250a231446588db121e1b243808e43180a4e8c93b93410aca1f045f654898c0213d49b085990dea05ac2279489063f136c2fb81db01d6037c3ba877909321c0433c83e3063d522627a859902ba2d9434a948928723012a44c5570c02113c93b8909118e20a446f86230c42461414783e30a3204340df817ca90f0d8c5df5485a6ee5152a41c51323364abe1e892aea6ef520c235802b003e005c9bb5483816e12c40ed85f6a9030f8c0868518a8ff300c2d28a6ca8fb1bdc82b8272a8f751d454b85a3157151d62d585a5198d2a3ea3a85a30b4a2a3a53aca7518aa16ac53d4a758b46169453a5475997e16ac558546d8f864d02a2bd457199216ac55d54578b46169454c5455a8aa2f3c2d58a62a8ab168c2d28a5ca8932f442d58a64a79f1adc9d9c30504b541c6388847d20e2483a763c6f31d8d4ebe3ce83210f72)) (q (ReplayFast.packedGroup 6 0x1fbc168938cac17160c3e856098b821fca8d4c7ab2351581e2f59042ac0b1eec39e87f0ac0703bc1e25601a5221c9c82e86a5224a1dcaaffc7010ea957f6076909ca35f0b741dc472d8e5a46baafdc4bd2bf304242cd439f873e1fc43f983c1077e0e861629206873f0e841cf80caabef17042fb50b9a1721dc2671cce30b7a15c42bb8cea9233246493b55f5854e0a941768286abe70d741b28aeea78702149e155f1816a02dc3a255ef818a031c3a255ed8dc63fbc33b55afab5e0c3aac9c07300f2125a7d9c07500f21672700cfb31c02564c70d55eb93c6453c248559982721544acc854eabd31f0c11081390699579e344948986ba5222abed5752af944ae03a80790172439c72843f98de60fe49a0437f80ea01dc05c80bb22560dfaaf2c6092bbd578e4ec95e186aa26d2aefc7c30442503aaeec60d07e618c2aedc1d723755766741859cabaf18e4319860d07fd575631995d38f2e1e3c1a555d1843607da690c7a71a41199e333879aab9f075c0c755cd83720eb2ae5c5970b3a45b40d980caab931f0c33955c783a60f129fad3f5050d567e01f8128a9e348acac6802c8603183c18052a989fa0f827b8c7c529e1348e6c58d2296332c64954959e8233063c0c581191ee1571639286e2852709a414955c38b7a101aae0c57715e556fe02c8448ab531034694554d898a3f5aaa4c5a7176d4f461f984f70a313e6638f86e29eeb1f049e84f7180ea00b27b1cfef2a910e0603a8077070139c67388f71051a3d8a180c6f306013d9e02c894a999355346644e8380f256a273ec1b906f939d673a8f991d060a3c7ba4e759cea0a2c1488e7c9ceb39d41468f66ab7b0e141b655bb8b422c2aadcd575251156de85e859b2b6b12d42ed55b3976a305c60e8b710c0e09a436755498ce2552480a555582ce5552ad8c2bf05054a2627d9288a9975524a6555af857e0b1437155ad857e09faad5c1af0279367e6cf814f027e36caad4c3d10059547e1ae951e860300540158300ab4f0bfc15355a585920a1a137c6c704dd568e1a68349036a04f2690cd8b1a4156861668226ab3f0d741b28aeaab3b337c2ce559b85a21d22accc4bf0831565e22e8490ab2b0c6c944434f869e0d1aac9c4231c1156468a791490eed563628181672b1a563ea6c859cab1b165c2cc846b02ce405aac5c1650b3156263e195750f35561e63785a1191156161a69583820a1e6aac0c0b501660eb2abfcbb304d2306aabec7c527a155d61919574aaaf013c0609556aaf714fcabcc5330f3555de05a80b70e9155d6192802caae712d42725571859e089aab7c4f50b3a060c8cd556d8ae615e4677542fa85e2f0aaa6c5a10b4632da2aed54d0ab955ae3e284ff064a1e6aab4cfe3005a046c28a55678d122c4aab2c68915ed5316ab2857129895586ab08c6ea80b024424a50afa4e21f14654c799069127ce65489f3280932a6654835d179127ce1ab89f286df0e14857836eaacb34342b58d44aac7132c7eb554586aa2bfa1eac03f07fe04a418d83d49633551495483591631558659a835317d1557e0b2859caabb04ec8f74df99bf2093c125823b1bbd556e3dc955881fb03f407f879aaab30c941a45557809a02fc1d68346aaab140c2cc4d238f52348aa8ed51d18e10e56274849887270e4c1ca455d8aba31baaa6c5752a99554e280846aaaa31c148124f1b8ae63c6a2aec55d18f9553e48e88c72509338e2b8856519c555362b28c62aa97120c3eb55498f8219ba78dc56719c9349e78d8dad08563c5a00ec3210039249e93b87c906ae513219ac7a70f56349a00ec335003a249aaa3c1690b39505637f9056a0630d5464d49278fd613d40b4892682c7505460d401d8fd605a49b0837d28860e0481881630b7e00748d14d218f5a3482493d4430056249aaa2d2a9178d249e9b089270b39550e22786cea7974f2c60d5405a80a308aaa0c5f30ebe1fbaa9fc5f30bf617248d9553d879e106aa9dc691183d54e630086c8aa6f19fc6ac51f78e0a47dc93b433586420cd28fec20523f953962d38be4a77f1c0c9df51ff8b7a47fa9efc8c727bd531e1aa8be8866b531c19a503b87d22f2a19ac16928860cd4a72416382c640eaa9ac58b0be954ce2d79072a98f05a41be83a3074a531c3f58169288640c400e80cb08b216fc9b751b7a36e1fbaa98c1bb0bed135626e84d5019554be1ae8bfaaa5b168463347eb86421faaa95c5a117c954a61b1898aaa4f1e5427b940eaa4b1f043cd933f8c264cfaa91c16906f954861f78518a15742ac295551f86ca2bfaa8bc1ff2a2d54060978346a45b0abc06d9068a43316845b047eba45a1e843f584f30f8a05a490c47eba45a05a41be87a109ea4d84a8087eb243154761ab8beaaa37105433b55198dea1262916d4db063a05a4190922ca7374e6c5fd54ff86ae2f827edd4ff1fb55046a089504aa2f1a5ca8ac7c91fda3af29cbc205272d492692488f0aa270d5460051fd8c0213bc3fc88c510ba47f42838332aa230d545ef4d39811a063a69acd351a72350a67cc5a119f1543e2d08d06aa1b16845f5550b8d320164a7b9256aa13223c4665397a72e2dc2a83c35517c14eb69d695058c021b2a64ac3551929540e102829729ff53fc75e5219a432510aa80c1692382167481d8cdea9ff214446754fda4c21d6aa7dc0e5031d48b69169442a0df) (q (ReplayFast.packedGroup 6 0xb4c3ad4b87a4c22e1c5c55265a4c22e2c8a3835d16bd498633c92e0970f2b543458b870f862b5433c87cd0d422e2a55cc613082619ca55ac7950b3216741ef94d8951b1bbc8624a718e0a4f7c75e4a538e1221ac7a488c7070623cc932464d89960fa428fc75524c21882238ca4514f6193453884711572294c28f8ab694a70c1435b91bb28ee098c0d5895b81ca077228fcab30e12147c16982f714a6256c54686f90dde2ac455a867b2c524d524adcab30a3e0b4c384895b156a1bb455885ff0cf61d5c47988c715530fa4310495b88da2acc28f82f70e961b1479386fe8a3f0efc1e28383274e24849738ab10d6a1f34131878f21f218d2238ca71156629143268a7b287a2adc4ad86ed0df22ad4546851f05a60efc1c193a720e224843ff84712851147e30386830e121eb43ab91f711e623d447888df11923f9493586451a06113c28f85af22d62aa24adca711566291453d864d156250f43e3937f12b61bc49e78a52a87b1bdc37986eb14a62ac455a867d0e2258a448e943c94e3291453d8a712c4f0c1435691d98442096a538ca4514f61f643268a710dda1824354962694e3291453d864d26b2256c3778a8d0de2294c55c8ab715621a3c3d383e9099647643ad82d3077e0e0cb1687c9289e24243c088c710d238743138a6305160c741b58a70ac5b4d642be8ab8a3b31a3c47a890b23b1256e55c8ab715621a3c3d38ab50e0a256c37e8a532c5223cc48e93e52c57477c08e5629918e237c75e9505040a09a4531831d14e1256e55b8ab50e0a2ae4558868f0f4e2a3437f82f7077e0e0c08e891d1242231c46f87ff12b5589e11087c32b9219bc2608745058a58961cc83bea6ff19f443588c51fca50f455b8f4923be4dfaa1ec3050dd650f455a537f8e124dfc93093e4ac4708841a3561d8c2219ba9cccfe30a25193653d8a45273219341ae8ab8ac374f1439186e0a45b12840d2922cac330e6c1de53e18706083c1a4530191ae2482979d1f723bf0e0cb0c507ba6021f22326c64d15621ad48ef87cc8c9b4d6455987ad0bfe4bcc55b83050d6e1de432687cd0fa6098c26288d90f6e155c029888f155241ec206844aa5e74d64559867b0e124bcc16982f70eae294c47988c726fe4f3e1029399a28e298a979d35915664b9c490943b274d4b9e384867b0bfe232c46b87ff0c424c6c21087548c9b4d6455983050d6e4f3c3b987cd041e1c043db864d081a2aa28f8c3050d661dca86bc6a90c6543062348596a1231c048cb507b8cfe1a54559935915713d4618294450d661de43b98633096e47c27a4d3a721224dfa793c6b525c13c8606d84a120d13c7e46e96229e2f4f843644e198b9e45aa6d0c1a702dd28de0d5907a942b01dc039829f1295281e32e8ffe940b03a402581b921ad27e603b82c7019507d6141827f03ea1b824eac1a3218126be07485eb2ae525d6027804b060a09624a2c9450a46030c05f80b125b6275496881e1144e26cc4998975135d275605f80b125a2078429180c301620d741aa89d7126627544bac4e91c31256e3aa961b250925164ad89450f8e16324adca0b12ea281c3e689f90f3a148c4c98945018602fc2ed801b001e048c09483590a1a256c97385990d6e05fc70c8a04941f0fac77549f992ea264c027804d0096380c6d0834707760d6412c895a92eb25d44a28a0b0b1a030c05f85db0a4614dc2d8804f009a0d343cc8597218a168450a89f892eb251406180bf0bb6148c00d800f024604a4986850d146e16c45078599137205fc1ac897525c21adc9738a351c33133c7844a37928a14dc2c649459416148c026804b128a28dc70c85631b3d38668218a06946f0134025857b1b3d25164a289b906ba411c51b49458036003c09480c3017e176c78f8f491c3214dc27a85990a4601349798f21128a3c5c0bf8f511e4d4bce70c856109ea16640268f270036003c091817f1ea305047a84f498a6e264c1ae8a069e43006c0078f209e3f148c50585b11e3e264a790c17102453c7e1ae9043141d3c5e2b18522944f0d74a944a15890a1462505ca1506ba282a50ac7bf0a461f144c980c3017e176c4dc85b11e42148c3e28993137216c406180bf0bb6282c2b0804f009a012c50a8de7086224641c18346942b28543e1899e942b190c9cc4a11884a3eda505c7c50a461efc50587b9141f28dc2d88a069417030c05f85db0a4614dc51b8a07141610343e18a26941716c47904a0990d20daa4fec7c525b9265e2d7891892bf013c02687858f2e1e3c1a645238a4628441ae9147132d148e29b85af2c3a257c028804f009a3c5c3dc893325c20d3450786790d5e1ad43cc8317141628248f785ff13fa1ec420685230f0a235c322931b0e024e8450a4f17ac3a257c06180b100a2013402592e10d6e13a49798f1d1b5e10dc0a784411e2e3a847a48f1ea5e758744af86b7018602c427486af14161ad400f800f2622103420192f313f958761b28a1125ea5872b11d50504ca0a82b10c6f705fe1dcab0fc095054d58761ac8996ac3711bca9c561985a60efa8d0c6f1234121363d6884c941b0ac4506560b8f6e582a7ccc6eb1f31459e0489166ac2f1bcc9a053ab8dfa4eaa9f1c6fb27c5475637c91d4a4e71bbc93956158df64392b09c0f92701584615788130ff64ada41ec643242a20f410b560f85fa0bb4065560d8f66) (ReplayFast.packedGroup 6 0x19e401180bb044e37e2494cdcf1b2e03d633c92e1061619e412d892913b228541858dab130e373c51590ef145e02f405d807300ee03d43a18a330e060b747ce8e87051e3de207aca15061636ac4c3892913b243bc5178dcf145619e43799129138209a43bc80f521c218e207ac0bd017601dc03a8dbb1bde37ac31e83b11bee03d43a44929942a0c2c6d589871b9e28ac8778a2f125202f405d807900e601a403b8075195627041348e5b1b3636ec6be8df11bde37ac068863d094a37dc3a4874301ea1d2c0ce96109cb728541858dab130e43bc5178075195627041348dcf145602f405d807300ee19e472d874314661c0c7ce8e8105223daa72dc6f30c7243843bc430b9b9e285487780bd017601dc03a86790616396c9708cab060a0bdc5178a2b13821d0c519898704d21c0c6fb8f9f04a219047c64e5b8cf24b848a395e29bbb19e49708a2b0d0a28ca185c67925c228546e78d971bba02bc05d925d061537b60bb8e629bbb373c5158a1521de28bc01180bb044e02bc008807700ea32ac75689c1130e09a402e8d9a9b2f19e49708d969b9f285433c86092b9208846e792e112e61a7c5194dcfa3ce28526cdcdef0c8237726cbd25f146535fe3cc8fb28d3b396c34e4d7b9b9e365c6bd828b1afd365e146828f1ba12e1e03c807300ee364c6cd8d951aea2e1c6cb47fd8cf21ff43e64dab80e601dc14f49d58f264d4a30fce290c3e38ca2ddc07900e6124c03b85ba8ffb01e403a87910b3916ee76a8edf1c72419c77540f58fb201e403b8df11bda37dc252833f0fda36ac6fa80f50336149c2dd87fd13a9285650a96a924c228aa923c0bd017601e403b9246942b01e403a86790b3a1e443ca867304421f3450a8a1ead57088433987970691285634c897292a325a450a826912a1373e6be8dcf052237aa894c07500ee44a2b54d2610cfe287a6e1c1431b85260637c89808c631be431856a78dee4312b52c0290a0258d62ce9485ac6a165a13bc0890dfa0a94153827701de52140164a7798ca169453b5467a70e4a129e0c69527812a96a338aa4ad4716942d08a9cad4311642df8596a1df01dc03c90eead3f1e7c44d464d8d22193284cc5cf21315a7633b90150dc15a6e2df85f6ad3316845f44a5d94ba169c52f56978b4a33bab4ac20f04b15a4e2d791c4ad231e7c3ce86c32d1f088435c568d899e2fd26b2c14f00ca3592b45c03d0929523e5798bfb03fe2d925cbd48f172e07f459e568983fe2d82b43c1d70be941e683c8620ad0b4d748b4447188e22aeab41c48b22ed57163c487d52b895a063968ec2acff175c8a5567d954a0454536567b87421dc2136c0db04d90d463e18350acf30c641348370acef0be41535675810a0a9ab39c2d31e3d59c633b83390f353f6e1348fdaacdf07fc75e566d8a6a405207ec0fd005959ae3d08349069a06d4ac2928b027959a61ce918caccf0e9c49b566589ea14549a1c59d2686165ab31d21b050159863809356a1930054864565f8076026ab2ec73126ad596e37d8632ac030fd4289557daafa00b2352c7270d4a1bccb008770acb30e74941935707820efc1d0c4c3074153f6a7e8626a6df11849b756578f7a17643f94e7d836639f29dfc685277d3e165be8c9704d230aa7c0cb69175a09a46084f7d9f0a3e042518f7c9f0b127c2568f84839717940e5565587d2495a855c7af21561f82b29c29b06194f069e08571270d5946920857f2c9f00fc289564d898636327ccc6111f31592e37c8638ac9303ec07f8598ac8719ec38487ad204958de26d8490ac631c7c8b8526580ee0b2cafe4e5582f205cc72a4ca98f2232a2884c28906ce09fa5c3c477051a2e1a833c28f08ee49927c7c73f0e86130c3f94f3385960a1a77fc4b308393aee75d824b048a08ec7ab4ebb9d7608b411f8f8e9d773ddc1198f5e9d6b17cc07685f49ccf16143e84e599cb205dc0b98e669cb339640bc8f328d3b1a7471a46978d2e38aa758c74522121d1a755ce3b1d6a05d47624b479d5e05d475f469d9d8205d475846979d5605d475d467d8cfa3bd2345c1fd03fe303233ec68b0cfa2d2c3418b468cfb19f43478b508d171a2c34b869d1a8d3bd677a8b4d0d222d5a77ac69f0d3235426d9ca1f130e08144da4d8d85a21d12417c1cb105e216248dc14302a6055c6d940cf8376033c28885fb0bea12d43d09642829b486c13f40cf829a033a084c1b106ee0422416c585208d05ee77f842b1de9033eb18817b248258dc0dd85f70bf60ebc2ee815320ce033cad590b51b1a03cc0c981cb123620b2b1bd631248259240ae9636ac934d142f5919aac8f19641135645a43640aab21c3c52c831f5c244912f01de139ab1fc0b3018e139aa4bc4b1292d58f622785969d4310ac750563b82de58ce0099632ac7300a400986ef0dda1002b1bc15320ce56ac6c65635836605ba977c14d20cf06ec74c92ee84db0ac48338a0c83d307a4145826c908338bc71488411c59461e37a86ef230d58ce0148400ac6306ec10580e7078941a603782ab051641a2b17c0e900c9528e37890c48313528c0d48188ab570404ad5562d806e04a2005c4b907ae107a003c00700162432b14c1c9038229e2a1ecab50b3a166431a941d87a253628f8c6f323e1435e30490d68e3b12bc38e53cfa14209629bfc6f705414d562e08598a5cf16fca0e8596a4d7))))) (q (q (q (ReplayFast.packedGroup 6 0x4a5c0098e25058a0b4416582cf1fee01747178e311c5a38ac71c822901b607ac83b4f078a3a031c2618e3d0a4e388c09e801320153be6072804b21c6032c71181ad2751396e1578e30934743e47704855885610846ba90f91c65211e72d8387885635d2173c6c7055601bc514828b108e423c43b8855101a268c1c382e69dc3108c7194edf879627647194eb980da216a75bc06f26293ace1158e289d571204a4b490d81ae06644864e9d890238ca042c0851c5a422c41f88770e2e1b1c2c98e36810b12fc0dc804b1ace0b248d1837701ca164471381951c4645a41a18085029924363a7863f046e0ab40f2806f00da00147168e25203e084c1bb82c9051220fc14188770d8a1c5a0f2c2ad008e2434409909303ca07ac45a82891c5a1c5c4e9902b0d8a0dcca214e99897201448d18e2d03d6407c743c28b1c51398e0d2819d1cc638f2738c1ad097e014432b8e3f003239c48ba80cb1c7203942218d749d03051c7114e718cae38fc3348e2b046e18ec16882cb0e5638c4716908b212e215c8038e390ea64ada735c1931cc7164c7124e619ace1f5a72ece31067e388a72dc2b10ea208a406d82551c5638a432192c50842425c719885721f2395e17483b71c4d39261168e289c8b38a411590d29c0b0af42518417083214742a3853d0c7638f471d87db034a1c6c2f188b111d1196e72080e91fea12cc7fc851d0a8e14f431d8e3d1c7612bc32d8e31057a1f6c0d2871b11d222c42dc85dd09d21f2c8ee8dea8cb73fd42a184b31ace381419d865a9c0b39040da80e9096601348d18e2d056e3fd42a38e3d095e14f471d8ff90c7638fc00c80cb059a0b0c71594cb1c5e07ac3088237042620fc43b87170d8e38dca1984811bf310e4719451780321d343a78e391c5e0b0c46a443381ca01944598011002e06a429e8e3b0a2e151c71e85430a3a01446b3904b0866032c20c92af1bd617747618df90fb638c419d8e04886738cc25984331c713816028920d0cb6096a6fcc5b913e606941cc8e308793190c1e484ad081d37de28e854726f638f427484af0fb60694861482f876a065c41746558caa3cc2042c085031d37c618387791bdf03a41314deb8afa55b26f4cde906ba0d5462f4de9976e0d8c5ec45458a7614c43cd45418a82151482d4da79b4e371c0a38f0a9b4f05646d34ddd9bba0a3c1458e489bbb39141468f109b9f55d48f64dbb9b76294408a8a4a9b7704440898b609b37054c0a38f069b2747ec77544779b263be423b8e389b2711ec2378e36970f1afc3b84a33802e10624fbc5c9229527ae0d381ad0b31276e3c3878d0699276601c805c9363489415249a3856e46aa4cac71f2c3926264c48f5f049e37324c4c243048a37a24bec115022629ba4b4c5a10b4a2902083c10702dd24d65758b93162124be74c92ef25d124b621584211c0915be37590c4870316a42d58cae830f0d5c4a7411989e624b207ac9910ab6265200cc0f500e601d433c8119070224d44b490ef0ade26244d889ab00321a0c0c389a3125e182472b965b04d225f24c4c119131115be08c856f13130064825456f92d243bc49a8381023203d405e80bb00e601d44c489ab246a006496f9233125e15bc72b83630d8e263475b8329072e1d12202c6f9080925a607a869501ea24d434d8a1c926b046449a49399cba3aaa49ac07300ea48d400c8187126324c42d485ab0b4a276c91c89ea926324d42d385a1126248e449c45bb92d243bc4b1456f80f201cc03a8e6b1d6510161fa959287030d7407a437f8df64f72185c07300ee449a123c7c7163105261b1835d1319046603c8021002201d491a8119024a16743cc8337017202bc08c81db00ea01e40ee859d0042570c09e81491b561e643c88246829348d408c9233017202bc0ed807500f207742ce879907021e443c5859b0bde43a401095c3027a39940088125004a1f5c18592390dd61bcc2028149048f0eec1a54149817a02ec057807900e6004403b86790eee1d248ec805d02922e1c4a885bb048e39c47b341498172008409e80771dc23a740a48d92861702bc08c80b903ba01d403c859b0042570c09e859d0f161e443cc87d7246a1e542f790e91cca0d3488080af00f2004403b86790616491c37482210cd20174216430b8dfe009400894e6823302ec05c811903ae00940088e6506fe0eb403a80790b3a1e643c88021245604f41a5411980ea01e42ce87990f2202e4010922b027a02bc0f081191af903d605c8079004201d407a830b1466366c2b78d7d2456167409e87910f3204661ce834a803348d400c8073004a00840088023023115be509923513ee15bc05c8019015e01cc01280210022008c4ec81e1039236ec08cc125023204a26ddc07300ea061c7628113128d366e91a807900ea162429885350b3d365e05e8025082d35f605e912a946703d401280210022008c92992be8b7702bc008805d00f201cc24985bb08862e1a3fec28f051a3b32185c0f5017a009420b80752b8503d68a3830b01ea014c05e80bb0cf21ff451989d91afa1f0c1108a2f2d5619c4182839d1d6135f607a830b0ffa28cc4ec80530cf23774182826294671ff4af04a2f84420972515c67908623ec2185c7fd0615285691e8ea89253398479681771d710c2e07a824f12e503d6057801101ea017450a8dcf061603d4494848712e6) (ReplayFast.packedGroup 6 0x10e471d90f903da38f43a68e350866402c7168017005e38a430f81eb22924f2431d853d2116388c41b8831041a0a2c06d8e2e8e9b43e471986a380be108e2118e3e8873017c71f90f91bf10f2641a90d285c743e402f8e3f1c660b8c21c8e3a85c739041718e3300be38fc715863f266e08a4714861f258a10d441f8e39117217c435187c7264d0b8e719805f1c7e1d2c3a68e39087238ec2f88ffd1035017e1e48e3500be0b8c71843c981ca0f2471582551f62150600b805c879303941e48e412676148600b88b28793148410783c92a02388a1e4c0e51c524cdc11485211c62037484b885704ae38bc1d88a0d1c7212cc41d88b10352444c45980171bed0b8e4438e2b05c64cda02fc3c91c822064715805f096e150471c481981ca20cc02e82551c7e20644d18e34906700e44238255106638fa423c015059a089c4238e3f0cba196471a83c91c81211e01c88339c66206440dc4231c69206602580e50356006416680cb096638e487c8817886a38ca290c52100bd036e02585af025e359c9958e3f0032036c71881ab058648341dd933104a2268c71a84c128c64cd206dc0e7025e0e0c40d8064801310f420c83cf1c6500060008003828e35d2000c3b1055e0b4c0d080e503da43e445980651c7a38cc7148011002e00044388819071a031c3ed84191c82195c334825a800308a440b90970002037428e8e2b1fea095471c84351c7d000602881a1008a4ad49568e250286051c00180010012389c6ba81ed21f2069c0728e3d00ca38a4114884710e221d4419909701ba38ac12a82511c7e38bc30f82af041a0a2c71689f9093612cc40980db1c71211e0a38d750286389c07280651166005c0d38075034204bc1c188191c5e206e12883469033014416982af07620e343ed8e410982452499d80cb0b6b087c12d443389820394025807724f60b2c71880cb21c60ae40d38e231c4a10cc40d856ba0ea211a219d2b50a3a402c00b93c885c738a411480dd212e215c41d88b12032095c71783b105720f2472082e31c5a01dc1658433018e069c0d48ef921763892219c2cb00ee039402592651c72150406542e3879239040728e2905160b8c170874b013a028406d8f071c7212dc27490070bba16d471e405f81ca012c0d584331c6a0f2472082d100bd10ce02580e524f638b4714933704ae38bc15981e7045206ac1088837211e28a441d88b1116a39043638e3700f2278c80a80cb0d5e15ac87c901509f614744f1863b07ae39041078433264a388c40c8e250b2638f42a681a30b1e17742da45218a4238ac12a865d1449148625c84b3009603940d588b51c8238142908e2e9c0b0aec71481e71c6e38e411990f91c66084441b8893267922d6168933b0982009406542198032190431f8e35211239020cdc36902c104d672087510946036c31d82a9019214747028e23008a06840028e2b058e38b490b88b50e2e1c6c36387db1c6e38f429a819a800b06840228005101e420484b8009043100160018005026938162098e0499c701bc269d2ed1c51066e20982650ad6390428e863b00de0aa405a85470b7a164c7118e25008a066c6718e2f09a655cca6c8e390d8a1d4406d923e89a718ec2c98e2519c638bc71d806f0552359c23684d32a9638e2671c2a9058238ac0f5881889a7066c022875101b615e426948198432206495a456b9c82032405a84a3095a12bc71c8e351c7a14d471d856b1f3216f4274456b8a6a47742de85cf200a1f2ca62871519c634f42b58d04a25722cc6ba5101a39e35d20cac195220144a60a08e22a24f040cac151019c46065c19f8e30a1a3050471350c3867e3a0285dd2b51c4541de36e859ca0cf1b141434fb18cba289420c4f9d8096039c0654f8d8286388a7bcc42b085e38e42f58e3a9ecf01bc15a880e9ebf1b144204f31855a0acc71790d11c5926be1eb8ff48bcf09241278e2f265e38fa0f6d0f90bda07b471a80e50bce202e42a8e388bcf26bc8029369264d07b6501853526464d642c640678092127403880d90842109c2dc8e331c7638f40338e2f03da3cb4407880b101a425c44985e69e5b06440ca81931c46389429c810102793c4619f8e2a944706dc09e4847a69a38a22f3c49d00e2214c71488471c6a215471385e725824cf47194847940618ec32e91d68bcf07b41148255108e38ac72083b701ba4bb41748e310c761d2c88145b980e210a471f84211c66019c71781ed10aa389c06c849f00920664409880b20ea16e405b820a83db0aa415582ad056238b47158e4103da0954b2345b990aa389c2f2819900e2108471984291c7e019c717803901b2127c024885300c608a412a88471c5238ac72081e7076e037415692cb05d238c4056863b081a1d2c85d88b10fb216e22a0c0b70842082c71942419ace005401581f103de288c0f680b701ca03a40738e2f053e07b4716828b1c7638e471385e70056359c20b84190a8219742fc8e3f04822b6a511c545082e02dc02e48878792390407282cf0cb2095451143c98a420f24717452184ae4cda1e4c0e5041638cc2908e29045638ac12a8064845708ac1e48643110e41d49624f0ba65638ba290c51d0a42388c07281a9027a004c7fb805d1c72211c12b8e2e9e0f147478385211c4606a478545218a3a14842938e3b1c7a43e42f691f50b0d3c2e072813d2b56)) (q (ReplayFast.packedGroup 6 0x215471342b7833a000c01390fd071638b41b386db1e650ad60808e25067e38c406d8e35004e089c1228e410036008402f95fd096e389c06580e90503054c6ba4245845201240ce806d0006006c010802700be12b440980ad10ea1fec41288b1048a38e414080cb238603bc7138e2f20fe0ecc8b9828921fa0d9c13f8e2c850338e4256819d01e612d471e87db217e057a122c433070d036e0808103020a359c1a2879b027200a4331800b083e12fc2cf40a58cc619ac3cd403188ae0d9c8334003800639040188d67064a029428180a2814b00c41548027044e029471782af01b5029602f825104a635d471f8521048a38e2001c0a500620aa40138701057a0adc1588e311c5a38bc140833f1c460ad4113825100050ad68b882210dd61bc4b29839104fd0a0605282b71c5a1b7c15e8e310062359c19283410a061e6a06dce31067e02ae71183370005029601880a51c820adc71682b11c5e40a414d8e60814b029425b84c1098612f471c8e351c7a38dc21580aa814f0c94080833f06f9029601882a90042009c02f80a5050e38b415582b51c5e38c47ce8834814b0084154801b00be032c01880290026009c6b383270a06028c3a182270e920c1c1d38e5b1c5d028e330866680630aa4014801300360084013805f1c560aec15682b31c8238bc71687e91c7200c47ce8d7501460c9c052828105de1d0c2818d670cca1d32052ce2b056638b415c8e3101460ddc15d8e410a0641da051ce2b055a38bc02f8021055200c47ce8d75057238c400d920d1c4e032c1598e2d057639040138d67050e40ac17e91b9064a15140829128806338ac1598e2d055a38bc15c8e310576390415480271ace029c0188a37050e0c9471386db2b0a0d0c7c640318576390425e8e37098238d41e684c31c7a006c3f48e39056638b415c8e31014a028c079836706ee38949c188231c52079c0068031015716e46ba40a78576390425e8e37098238d41e684c31c7a006c3f48e39056638b415c8e310156029c05280a3055203cc01387d90e6e0a1c1b383771c5238940f393831046209c00688b7006216dc6ba85e501b51fa615d8e4100be12dc79845458fd21b6c3cd41ef91da359c0f781f10a8a38ec0158015083202dc2208d7504aa0172476c02b083520c61918d792915187e02280471e22388a290c2530887110c71f4423a18e09be07586a280c3130402f82c51f3a004400c80611c7d095e2138e34846303bc9674215858a42720c8c2b704dd051602f82a905623e7471740dd846238a202fc0dd1c7a06dc71189a31aea0004713805f1c6a031c0598145116638ec00b90d481bb268c6ba82151c72035402f8e35084638ac0c880c7016612844598e29002e00e420c8e330c7610d406e92ed1bed037610a8e3901aa017c71a84231c56031c038806d014638dc71283d7035e06c47118e31000a147420b40d581aa036477c40db8002389a02fc2151c720e1c2118e2b008e085471c805f1c4606a471380d9093e06bc712806d032206d471882b9101e425c2118e2b01660194714822901b9017e06d805e81cb03946ba40db842a38e424f84231c56036c0d381ad035635d47128e3d1c62035429388ec842b108c71582571c7e08ec30f82571c7e268c6ba84231c5602cc71481e70a42085230fc9a31aea0004713861f1f1914862908ff88c3f108c71581b51c620ae40d78e25134635d471481e7107621cc41b883104ae38fc0008e27032202cc06290e111660ecc835861f002a00bc1c58e2d221208327fcc63b0c823fe471a4257934635d40008e27084638ac6b382571c5e0ab406b8ffa84af02cc06282570ede0c3c7f4963e9ff7268c6ba8e290002389c2118e2b0286388c0da81af036e3fec7188e251c7a425c03692111f6312ac7d88e349ff7108c9a68e2a9f6312bc2538e411c6e0f5c99d4a17a4360a1a211c4231c4e00040d4865b9d0235d2211ca17032206ec0a98d7504aa09440a18e3f1c5e388c1db80d7036a06bc0db8e31077a389471e806d084638e425085e50ea658442fb89c88847285c0a98d750286388c1288e2f04aa38fc05990e11166005c2118e410e9e3b8432d8e348847285c0a98d7504aa438471981571c76050c7118fb1084638d27d8c6690a7a3bfa783c0c7016613a2069c0d701a63be671380011ae9381671990011c69285e50b8e049d3319741134e05934635d26fcc0311c5137de7858e3e942f02cc032424b849638ba506c1571c4d268e0a98e2703523a0245cc4ad095e12a471a8e3d2cda38da45ad10f1c65086602880190196468c15482cd058638b47158e2f03d6086410980d3107e21dc88586c71d3238da443c4b310e3110c71c484780ba35d2419c4c1083d091600c88331c6219e41228835a18635d2122c245066d20ce15782bd1c5e390407784b7218d0cde0728e22848b09447fd80ef058238fc19e8a17044e38a430f833729aa091457a92e106ba2d3240dc2431c51206607590e28e9b10ac71a46a382a6389a2a0cfff087310dc719443384aa0b8e2148e3e81cb000402fc1431c4d000687c8e3300021a8c71a400180be000487c82e301ca4cda171ce3f1c6612cc21a8e3881cb036c0d4805f1c7e0064072804b043a032a000ce2300024cda0f6c5411ff1000606d88191c6209447178001029638ea06dc05f1c7e38ac99b822905c6) (q (ReplayFast.packedGroup 6 0xebc83e415f8006017c88c41039aea03cc6ba80d31c5e0b04715823d058a390431f82bf1c5a422c41d88b1058638c4740800300be04f428e854711de38f2079c4311c69039616183bb2079036e09e8e22815b03bc10a40a183ce38a2001c0031c46028407240a78c863acc003d17f000e103a052c5030215028e2598e388143000c740406da1a235d2018c0a50831000e01880031c820b1471782cf1c5608cc1658e2d21a600c40018e41020238941688e31059638b41b480a101e601b441b40038062000c71782bf058238b471580a3106e029c31d92b0814f028c41b8031000638bc1608e2b057e38b405388eb1c69029e01880c921d9028e0808e250062000c71782c31c620afc7168369014203cc036c82102c1000e01880c9020a040c0148d67014638ac0018e35014a04e420f400381e604047128031014638ac1668e31058e38b41b480a101a601b400180a71aea010c25680da814f04047128031014638ac1668e31058e38b41b480b5002644c471880011c4e0ed406981e91c51028e01880b50026028c1148235108d028e050803101920404712806d000600a40518e3d095e029c71a911501a63adc71682c9267238c2053c0d30c86134a051c0290146128c2568e39056e38d2051c04701a6028401881011c4a01b4001881320ea028c71880a1020238940368031019200a487f8e350c864ce2051c2c91c8a38b2050c031019202d40808e25020a040c014801b004202a40cf8193033a38f47138e31201e000490682cd1c8235d47178e2b046a028471a842b084a3de471c8e332ae612042ce40a180be359c10c85471c7e194420f403182023894014803102be38d4050819f21fe38f2050c0210036017c01880cb0386389c8e180ad1c82206471787510946029c06680a11c62028c71581011c4a01b415a81e4838702b4720824503850ade2a38ff4856b057c71a8031005244520e1c1011c4a064c018815f1c6a00a488a80a31c560404712806d0006008400d805f0062032c06680a710b5057e0568e41014e008400d805f0062032c06680a31c56040471280030c8612b415a40ad814e008400d805f0062032c0508e31014638ac0808105020600a46b380ad064e38dc15b834303861e6c36d8e2d0272434c41b889302bd0d0e05083431c610ade6b38103020a028471880ad064e38dc31d8665056e38d2193c6d906861e6a056c0ad006202847188105020600a46b3959b0e8a18ec3328e35056e38dc4e587d6856f029c010801b00be00c406580cd014638ac0808e250006129415aceb90326066e7138855238502b60508e3102020414056415f8d8a184422b8833079a38d2053c02100be00c40518e2b1d6638bc7ce80a6815b1fb42cc4031814638ac7248030814f08e46ba4031820204140188e35097e12e42cf4031806238e400980a6806302b40188e2d093602dc0508e31014638ac0808e250006008425990f7096a38d47208e3d0c86067c75b40ad8202041406a82b4806304047128031033e064c71e8e27097e12d44058e348063004c01884b9096238d471c80a7816e057a018c1011c4a01b4001849b014638ac02380ad104a205444c8031016e03cc0098027014e0a1c1b393831c7a12fc25a8e351c72057e215912a814f38dc24d806d0006011c40a88990d8a473424d80290026115c22a83cb08da10047194031893603cc01384c1098612f471a8e3d1c6e4e0c1e680308143057c41280a1020238941c181050206009c0cd80a71c59066e0ce80f30335029e83b80a68387070c71e84ab1c6a101c41941c380be359c0e18e35093e38e415b84a51c6d0ade19384df09c2536492587210f3615242ed41c38a8e20ca0afc0a102be0404712819d014638ac023806d020a040c00180291ace02b415b8e3d0386127c24e8e351c6e151c332800a838700a4081810501420404712819d00da000c0518e2b008e057c05680210036017c24d80cb056e38f442c883b0706009c6b38e39238643640748e271c5e35d41da823505d21d2c0e18e35094a38dc193863b211638b436e80a6864f1d0c3a386d90fce1e6a0e1cd6703850ade6b384ab1c6a070e332914882bf006c010805f019a035406584b71c7102860808e25033a0e0c0518e2b0206000c079801b0042009c02f8e41056e033406a80cb1c7212cc25a84b11c6a38f471b86430fb6028447488970e3a23e436280a71c59028606a8e39096a38f405088251162057c2db81710bba070c80d8e26856f390415b80a31c56011c0808e2500da000c0ce83270ad6204a193c103020212bc25684a91c7a38d471b902100150ade3e18e41020238940ce8383014638ac023806d020a040c00180f3004e359c3cd8611014e38b41b4824501b7036c05642458206040401484af094612b471e8e391c6a40847fa40db904a0582053c37d050d028e0808e2500da041408180031ace0d1419f879b1c62067406d8e350092091411080a30c22390405381c5095a38b41b482b7102621d487e83af07620ecc71793311c4d0ade0e28e2d0026006c010805f019a0354065805d1c7212c46ba8e370bce1b1c58142458202041400d802100be091406680d501960ad671c84b1096a167a122c027044e036c71a80490202389419f8e31033a040c0828d67068a1e6c0368003048a390415a8e39093e204c43a82b70766) (ReplayFast.packedGroup 6 0x38cc71d90db1172484471e4067810a019c71a4085800235d4160801900be2354438406ba0b6089a033c001086235d2004c0011aea01840798001001235d2030c0011aea10c44438e34808f00640008d7500be02b41628e39019613043a64001883e011c0338e3f00d6390400080e91c7213040428418808f019c71f806b1c820184717863b0cd238ac1568237008e215c84b80a1042502161e78816808f01ac72080611c5e019c71f86691c5608dc156800101d238e43a98342800301ac72080611c5e13040338e3f00320004713804b00be032c15482cf05960b447158e2d1c6208dc0f580470c76084c84b8857210e38a2023c0011c4e01ac72082d11c620b2c71680611c5e019c71f82cf1c5608dc02380851c721d4c1e4890280d738a40338e3f00d618f471a863f1c5618ec023809d016a0904113409d80ce38fc023806b0c7618f471a863f1c5601745128a32810b03a40f6406b810a38e40338e3f00d60d1471a408580d638d403382e280d7011c0338e3f00d602dc2598e3913b2205a035c0671c7e01ac125806b00ce38fc00c805f01ce431c06e8e2a80d7019c71f801900be01ac71580851c5e039c863408580d638ac0008e27010a38f404e8e31032e0ed406a8e390946027a06ac0472c5d027e0338e3f0e9e0b4c38080471c721ddc4b6896b04d902760338e3f0e9e0b4c38080470032000471382cd140a38e43bb81950c3e128c04e408580ce38fc3a782d30032051438080470002389c025805f095e06640428e31059a032c074861f1c721ddc04ec96d076e09b2042c4af0fb6240c38d889110a501ae0338e3f0002389c0358e3d010a38c404f8e2f0e9e0274481409f80d638f40428e310fb600047138199095e019c71f8019028a012c02f80e7219e38b48458eb7107620fc06a88b110ee38e438d871d0e961b1c2748e370bba455c4d74085895e019c71f80190002389c02f890d1c5e0b0c7ce406b80ce38fc00c81450002389c02f806b0152065c0c98e311c4a145c042406b80ce38fc00c814500d638bc3a78343013b215c84b92c51c5101ae0338e3f00320514025805f01ce433c7ce8e2d058638c484588371126039c023809d013e0e3c035409fa11620dc84781eb0002389c1c282710e2a071c75b409d808e41ac035ce250b2638dc2548edf11fd011e0338e3f00320004713804b00be08a410f8e2f01ce09447148e2b008e027c04e80d51c7202b4720863f258a20ec439806b0966235416182f309d238c41d9838d0fb638f42f5815680d708a410f8e2f1c520944715805f00ce38fc00c804b008e035471c80ad1c8218fc962883b10e6027404f80e70002389c001806b219e3e7471682c31c620ecc835838b1c4a0d9c0c7816e80d738d4114821f1c5e38a41288e2b00be019c71f80190096011c06a8e39015a390431f92c5107e222400184b1096a38dc71e921511ce147406d4047843e38bc1288e2b00ce38fc02580470fd20aec71c8e4100c20cda023c0671c7e006402f821f1c5e012c0238e41015a018419b8e38808f019c71f801900be087c71782b51f3a126c1288e2b008e38a411480011c4e18fc962909700d6203c0cc8e3d096a3cb425f8e3904ae38ea035ce3f1c5618fc380807100d638dc25c8670856b087c71782511c5608a40338e3f0002389c15482c505860afc7208e311c5a18fc0cb8eb71172055a10fc0671c7e108c720874f0032012c15b8e3901d2017c20f84b301960aa406982d3045200047138e29086638ac4fc82cd043e0ef4716829f076e0ad4037828b05ca25fc849871316f910ce0338e3f0e9e0aa406980011c4e18fc0f38213203e425c14588571c5a240c1648e308847019c71f801900960adc71c80e900be107c25980cb05a60b3c12d441f9c6a0adc71c80671c7e0d168708ee0856f00047138f8d0002019c71f82b7066d0d0e06980011cad0cde2148e348457039c0324067866e19e4193851d00ce38e40ce8e291c820d0c71d853d265658bc8708e351c5e0954719822b1c550d0e0008a0c856b000471381991c7a3cb40ab4067864e000471382b5033238f42a38e3500ce39ac71b42b5856a3c2a193c00300be04f215ac001056a38d415bce270006017c09e853d02af055c71d42b58002389c0338e3700061084719804b00723a0c24f804901aa017c6b383b7084e38ec960813d1c5208a429f853320d2486c71642818346069472e41ef8886094c0f78e98848b110471d423d80be108a118c42f087638120f2d0011c65067e3058636833b079471f84c5033a470c07482811c4d06767178763096e017c0cf823d048a032c03b8e2d046238ac32c87470e8640240ce4245809601348804231846638ec8698231076e389c0008214846308cc15680d3046108f606982a905a20b2c1678e311c5a38ac1d8823321a608c684b88571d0e0b8210ac1591ae907a61e7933a833f1d8c25b84e909ce38bc069805f0bd617c471e8e271f6206641db82151c56011c11981e90c7608c40cf82d1059638c471689171ecd067e3a1819f019508c6025804d0cb5085671780d300be013c1678659252a27e43a182291ebd07a6069805f19c6054c7168d7500ee0b2c02580ca83cb38fc3b184b701de08c46ba84e902b238ec2f886a283871bf4187419fa1de49142c286b8833b43bc35c41618ede094c19f93d91c62)))) (q (q (ReplayFast.packedGroup 6 0x34c0008d75008601b40238e35097238dc038881510ee22dc11a80051c721304720875121260a2425f8e3d0192019c7168d670bc61c6471d86c50a6214ecb31406f8012018471582ad01a600046ba8043008e38d425c8e37097e38f49098853000a38e42608e410ea24b32033c06d0012018471580011aea08d40699134800b01b40238e3500a200240308e2b055a00046ba823501a6017c2598005033a006406582cb1c5a019c75b863b087a0792033c005008e38d402884b300be067400c80cb05a201ba002c0471c6a12cc02880011aea00240308e2b046a017c033806f234638b40028917112900160238e350966029c31d8419078e001471b8e4100be0144033806f234638b4363809f1c7e01b46b3845308da437427340a7800a38dc72080471c6a12cc02f805100ce01bc8d18e2d0d8e0184715806d00120ab40008d75046a422c41b883f112621dc38b874b09ce11b422a4067800a38dc03880a30012018471582ad01a6001471b8071000235d4021806d102a2264720917d10a6011c71a84b3046a017c31d84191dfe08c41e38e3b0a7a388c0a080671c4d028e036800900c238ac15680011aea08d4069885a813f001471b80711c82011c71a84b300da00240308e2b055a00046ba823501a6017c31f821910b601be71884b300be06840d281971c4638f471391070a8e401c2f7905d0bb500160238e3513c618ec0378e31008e38d480a806d0012034c0308e2b055a14740028e230a7a027671d8001042901be0238e3507ae12cc0368051000235d400480611c56034c02f91a31c5a3fd44f1863b013a338c719843b1c7614f4b368e23034638f2036c0011aea01bc8e7806f1c46126c0238e3500a200046ba805f117239040368e3d0942129c71c8e37210a278c0a0872b21d6389a036c8b91c8201bc71180471c6a002406980010a6a01b4738920480df011c71a80011aea000c02f813d0a7a151c71d8e3d094212bc71c8e41088a0672023c00300be011c054806e808f027c0238e39000235d400480611c560ab411a80850862067472084251c66085c41f8877014620f471b84b11d560354362913a8147000c02f851d0266036a04fc00300be01be055911900dd0216321808480df027c25284ab1c6e01bc71e409f808e38e400480611c560ab40008d75046a034c00380a7010b19040ce8e4080df011c71c84b5000235d42128f791d3a1392030c0011aea01bc71c874d00de38e403080c9000235d40428a07087102160378e390002110c6ba406f80c20b1c71682cf1c82002406980011aea01bc71f824d0e9e38a417286c50d8e38dc755843d1c6501be0008d751ace01bc71a865d113e453c1ed8f71067a3a02037c061058e38b403782cd1c620b3c72082a90012034c0008d75008612b404f80851c6e3aac3628e63102638a44228a28810b01841638e2d059e390436384ad059a38c4064800901a60b4c0008d7500860214714884105ce0ed43a580ac813f000406e8d74813b03547cc8eaa810b00041248d7480c3013c00480011aea017c0308e39210a38dc04e8e350492021204ec0611c72013c02f84b30196009400c8e3f0cba453a042c0611c72013c004805f010a38f425a89f9019638b400c819d1c821b1c04e84b5000235d47bc84e8813b38b4069874b05ca38a2042c0611c7200240008d75086210bc0ce8e3b1c820a0415883cd094a01c406980011aea010c4078813110621d404288e71c460cfc71883b120f9021615880d300e200046ba8043102a22648be885300be1a8c033c2b10be242541d782e90e961c0c271846d08a5018603080668013002471c8e2f013a01860008d750006017c2208147010a38ea004ce2f00be002471f809d0966027c0308e2a813f094c160865d252901860048e3f013a12cc0ce8e4100be01448678e2d240211b40308e610906122471b8e3309521b1c1e58453112a425c958409d801238fc0008d751c6a027c04e876f01461a8a06ec4251c65035624084e6815b389c051c0011aea10bc27485f11c75027604e8e34813f00046ba881b1c6a00046ba80a10012018404f849b0192030c05e8e3f000235d402f819d0ede43642588e41061e38f471b8df90ede028c7158e29258a4cb405640a3879a00046ba80a3081e22144398e810502058419f82bd1c61028e29380a2815b0a2496281e7106e0834847861d0d860644862829b1c59027e06480c3017a38fc0008d7500be08a41298e291c56027c72092c5107e22242158e3921b212c471e8e3711ce4854051c15f1c45027e00080a31ae9018600480011aea0184715809f1c6a190c72080a3833a02862158e38813f002471f863b013e38e43b784b32402400477f84e913c6125c926931c813f00046ba863b013e12e421b8e33079e45b420d409f800235d431d8540813b011c71c4085a58e388a030c63b001238fc12982c1244a018471c876f061e0a9437d86bc80c318ec0048e3f04a6017c160929500c2019e71a804780020e1a004c0011aea017c00c80090c76011c715804f047a018471a863d1c8202b44384061858200046ba81ef0145011e004801900be18fc3208e411c6a0b148374009801200046ba805101e500260008d75049e011c72080190cf2000402f800900ce38ac3388061219e032c7168103058601bc8458e31212e00046ba843d088a) (q (ReplayFast.packedGroup 6 0x39c077960f0dda17ec19b865705e60d14086827d067a0a0457d8ae31696095c1b3428185020d645b6428186ee2f5c60583e903fe0a04737437783fa0ccc42e8fe510ce1f941b687af18790d1633c82d307220e0c1a1827d068a095c5738aff169e0d9e1028140868b0e0c1a288f324c50d16463886906da30dc624965516e90d0e47b87e2866f155c9708337068608dc5ab869516950d0e11a8b571fce2d6219bd34b046a1d5c47988f110d23f943f1836d160d0c9e0dc87ed03160ba40c782c705c601d426185bd0f8a0c9ca2e910322ca4a2419d833913aa2ae407995b9006e036a193d0350f8a06e43f6818b05d2063c07d85bd0b26164416382e300ea130c38085af220659348b286570caa565418b833b064615441798679021a58b4acf927309c603c4181960f0fae0e0c1938337067b30841ac8b58866f1bb43f1891d118e217c19b85a317ae2e24667820506650cde6628b411a5a59545cc4327870633243f184eb24c50bce08f8511293d0b1e0dc87ed03160ba40c780fb0706130c380800f058e19e417983370b26176c29185910f8a4b8c2ab833d0c9e4c34aca90350252144492884931e120c9c83184cf14610cf6881876507890cde0c7930d05d21fb40c782c705e619e4058838309861c043eb90350eba1bbc27385fb0aae3c2419390631462132c4f24327946a132c4f342f381621fb43ce90c505ce1d749ac86f122660f12163c051009e1fb416884c3261a0b9c1e282c70f863ac2174c2d103721fb40c5816907590b9e3f684c32206397cacd42e5a67e459401b875f0ec203c2171d227201d0b1e3b087d6857b13d423093430a310aee37c819e856f1eec2e4873b0fdd0ad63d888a711a24872158c3c1077e0e843f8428185020a6e6ff84731bf90a0612182391eb109be7258f1884af095c1378b2284fb00fca04840284ef01ec6ee8f0f05223c52138d151082d05066e98f3f02823c4a137c3e7243d09b6148828d1ec1095e1f5921e84a3037c04c424f807a4442126c7052a09092e13494ba848b03fca0042418aca10341bc9052847b1bdc82b403b81be00ec04a423bad1a2fb211bc23b1311086698b82190d2a1a246a34219a62e08646a84235931208e41168dda8463170cac5421f8dde4be210cc61d262e54da050c0a10d2a4e1a10ac02b04fe0a1416593328427433431a4211899a1d52106c391195604041a541ef89e613dcaef41ed8dee0bfc3bc41eb8e4a446a0f3c3f70a31079630984130cd9071e37e82a683470e7489f41a185ba46bc43e8756833b00a400b8122806300c47428e77051639fa0cdc19b1d46053c6d8419b827e051c6ce4197832e3c340a38dc8832f054c0a18db4832b406c2ed41918f221e641a54177899647a20afc40d0c95055e27a815f00ea05dc0b2816702a2055c1a7804f03224a2c2c694ab233600fc1f991e7005a086c3604191a19a18ac8ac417789ea1e8403a817703221f148f6813b251614e41a4804d22d24cbc2cb89a1077a1b7c959901b03ba40a4235813904ed0646ad5858d0f720d2a0bbd19b109203ec01f8161a28e048a0afc7c306960d2432995ab09f64a248c89691271e47b4945815100ea1f140ab82210446089432c865d0d860f041df80eb10321dac3eb878b02be26841bd84672405057e09c8da103ae1734a25415782a21ae4a3b86be82ab184430586b882a31e743dc92e1208e27d41a583bf265e55e4ad5414584a60efa09ac67b0bfe147a081cc110d063062079c535097e027a06ec0ef2009036e48d8da681ab13d43d3919b0a32155c1f1946681a70c64102967904d24d8c0bb8332815b13ccb0040ab8e061a143aa40a38642028a054c6fb0c6d029e9a8943c81474704aa38e7d19bd028634a8626813f06e42ed409d8de209ec3734093805a186413e808588c244f2038caa50b525a5a037c02d1fc65482036c0e30125019e37e940480c31e5c3c7834880bf1bec86b40479b3e052c0ac815080870b44905403180623e6c1478f7680630a441468f6880131cfc3a384bd0dcd00163779170800300040554003841e0d1a000c003000235d41378327000a38d429e8e3b000235d42208e39064e001471a853d1c7600046ba800301da055471340059c5e001471583270a3a002471e85390139002615680011aea08d400184ab001206640cd4009800603340008d75000e02140504005800600046ba80051c6a054c0cd4005867a0c9c3e28003016e359c2a191510061000e001805f008e38d40048005097e38f40d18e23008604f2002c043000a38e40238e35000235d421b88b4808700240028e39008e38d40008d750086388c0d18e3d0a6a0912021c0051c72011c71a80011aea14f41224009800a38e40008d750872019c7168077000a38e403680471c6a014400480611c560ab40008d7501a6010c02f83cf00de203c0388e370972468c0658e310596027c09a9014813f011c71a80711c6e12e47ff406f80ce38b403b80051c72011c71a80510012017c03784192346032c20b8e31059604d2037d097008e38d425c8e3700e201bc20d863b014501be0008d7500860024069806d00c238ac15680471c6a12e471b8071101a208411a84bf1c7a484c42980051c721304720875105d20ebc0338e2d00be01bc718809f0fb246e41b38377042244b4712409f8a3a00240308e2b055a) (ReplayFast.packedGroup 6 0x24444008907114e242441488c709a2131c0dd89a5135205f4252807b0a32126440296490dfa1be40918b6b181200bc09986210c4610dc1f281f90262056a099c4c50efe180c30281310a5a10846934131826604c43fb44a58f424822087c4c50be613142558bd50bee043c5f98583183616a4252410fa6ca13bc24e8c1d0f5e13142fb81bb0aae035c60c89a51352075c5e1836318361e7426384d11fd22dac86286f918120fac348801d175e0e148d781a110f621e438788c711423f9431386210a121f8410381f90c06043c2d987f68957035c2658c18894b129c534449d893a269c4d584a5183616149c6960d17ca12ac2d38bd507561352255c49d094a306c2c18bf327421c042c28be5095a12ac14044ad893a129460d858517ca58344d389ab10de4d92255c79d01ae306415b8c110f62103434290f5181217fc1f584550f4a1882252d2831511127e98f93ee893b46c44d589a71d6a17d42f99153063f12dc02140d781ae0c7c24f849d18364e8498787630be5127e2528be50b0a127a252c4a50501126e9b28be4863f0c7c5e1849b183612945ea80d70b4e16ac5f28a690b0a5a1a18fc4ab182212b460d80d7095e155c2b385730be62fcc5f284d9063e3ffca4944af982212b460d84af0d1a24cc57c44af982212945ea84af0de61ac4b058bf3081a5394b0585852bba106c7e144af894a2f5406b85a717ca39e42c2947c895b30742528bd50d1215f493b890923ce231c60485ff24fd12ae2528bd506c6306c35587b51cce5392252d369093f306c24eca890937127453485ab09362f5224ec49d01ae075ca2f8bd50b4e415c5f2449d81ae1bcc37a86f718122f545b583e90d2a129460e849f12121274463886914d249fc92b878115f2169c00e8be5175e4d140ae836d2b7a0e0c5e18305214d129e0eb8a88894b1bcc60486950dea2f541f480d7252230442ff927f119a223c25285f32a8213143de8bf30aca3f5a252c6f318121bd45ea80d7252230442ff927f1196243c9d144a1926e304224fd1db1839127637a9482893729a421f84898b522f92229ceab1cf111160d39344876f13dc0ce95208503169c5ea40d781ae136c5ea845329c9035e06b8281183615c424d40d781ae0edc3b886790502306c2228909118e122435986ad181230442ff862107d6126e2298be489132be4140843986ca306a1dbc2811836035c2d789a713561c0426183b70aae170460e8fe70cf2170c21c44738f865aaa21cc779087240421dbc7010502306c06b85af134e26ac2fd83b70cf211cc5f985c708a630745f285711fcd11ce2fd89ab134e035c1db86790e020a0460d85af08e63f9c240c5c1183911ce1408565183510e681b83070871114e06b90568503493481f8bf3050216145f284ef0bd6155c06b85af18221ec4206904f115222b446388d708a63b1c3b88c090cf2115e2ff91bc88a730442f580d70e02115460485c108a511562ff867f0c890a0614091d31811114e3588ec7098642e2140c7cb18222fcc06b89a7135610344f8828117aa136c2fd83b70d6e2be42b38059266e3822140c7cb1822103433f85ff07d22aa4466888f0fa61adc57c85672b7d035e2d786f30dea1bdc6048bd516d6170422985bd17e6035c60d83e9050217ec3e5876d09c21da460889f10cfe10347da8fa924423a341488f7e85031614a7240d797e6307437b8b6b0dea2f543798c0901ae155c60e8bf30f5e0fa434a80a127763f9ca2781ff120e1c043bf85ff15f2229c60885290d5a10249ff40d78f5e1bcc60486f716d61bd45ea85dd0e9617ec3b6876907d2159434a85ab014224647d68f5303fe035c14044538bda16fc37a8bd50b4e16ac5f28a69109213d48cd817f0b3a0f444e54445a4ee30742e3935b17e5110e37d82f7054111063cc8321064605bcaec443d87fa5a2c201443b8c46490c1c74439a7964e4c57c8361178510ce2198d590e22357a219c7050e12355a218cd5d1ac61c0c6b0442f8df211741f884968847181c3888646883f572c23380cb081f1744ac543e78f3a1edc27d879a87b71bdca22935121be514a1ebc6b32cb50f362ff8d0326024c6a1e5c70527be4a121e4c6e70dc20b2c3a343c78e1204d21dbd67b0ef10ed6288827c84ef09dc6ee8e46876713d491a87a1248215fc2de95c322be594407d855307a215348b49271064251b44f141e983d221221d0c03f0a223e9c094438f86320cca0a8c32107220544655438d82d2510a1c3d009216a4e32166c34b069a0b3403543798de618ca1bbc1df125d0d9eb06918085634a0c1ce82b0868b0ac43f9433d872e0ac4a4e43378dda067a193c5cf09f64712174c205118e217ca46862285c70184337423797e62f0c5d78385214908d611b8234858f14e4ad54281905e240a0dcc4c30372062c03a82e9058e517414087d5058e0b8c0c582e9064e164cb018494864f440c140879f0f121e1c3c6879d0f421f5416382e305d20b443f6818b00ea130c1fe83270b2644840b483c503720c0cb0792ff1fde4d24ae44327a20601d43f681b905a2130c2c9816922420f14181960f25fe3fbc4e9802b281d0b961f583e919650a0616382e303721fb40c582e9031e03ec0ae80750706130c38085af072216442c98327013e0b9c3eb87c3230e0b943cd831706760ce4191831b28ba0f14b2682d30606))) (q (ReplayFast.packedGroup 6 0x5742ce42d985a607141518b6b05b22be44998221078511fe0178bff013e07245e143c38786306a226c4ed276a0642225cbc3183a0e141638bae8787414c60842c7805e2ffc2d285a114d22f9427a80a28387080c60c802f17fe307426781c283cb169453441c3978614740178bff03920d7c2f48af911763f9485294ed046e0e0c250409f81ae00bc5ff855f02fa035c0178bff058e306ca5b8c190a3a30740178bff099e027c608873f13e2411480284b50166176a04fcc1d183212940178bff099e14749ac809f117e22ec3ff8fe50eb6477c852409f805e2ffc2f481bb03ca027c1cc90c5078a02dc0e142c782fa306401780d717fe30749f7890f120e24443ff8fe5118242941c194ad099e462c2f44211805e168c5ff4203805e157c5ff41e5805e2ffc0e483c1178506560d6819481af035c0bec02f17fe168c2d08bd5087e2f92081c539068d035e5f98c1d005e2ffc60c80d71812079460d81030cf205f460885a30b422f540ad8be482fb00bc5ff8d030e1224847f387ff0aae15b45f280ad04222f52081c1e51836306460e802f17fe05f460881030e1215dc7f3417d83ca306c3e0817d295a080a0bec60925ae05f43364203983200bc5ff84090a6a133c2bb907b0b420f8c4248be483cb30640178bff183a07946088d030e1224843ff82030d6a500c57c4203950e00bc5ff85812a5507963db86a703ca14d480641e58c121a9c96b93d702fb0b3c14040d798321a445f98c19183a00bc5ff89a501ae08a406e8be509e6133c812870d0e1e168c2d28bd514d2504c031857900b210e4a49817d07c653da0bec581292638441f19007200a122c92b86271b8e03346c38203037a200a082c22303ed037601785a117fd035e60c80d718222fcc0178bff183a133c8128701183200bc5ff84cf15f2269c4d585a30b4216945ea8be514d215e406e86af1836246493b8383121e24443ff88c10eb617a416981bb03920f0a06ec4f328261e843e081e527fe14d47e691dd2ad2037498c905b04b9035e0178bff183a133cb21402f81ae00bc53481051836410c2c2848881af04143dc8c1a805f00bc2e080d6826701eca0340d788fe30440828c1b0f6a00bcb0380d71832113457c810518361a7c16385fb0aae16142c18be517e601640be844b02660d7c5e1417d983a041460d858317e61ebc01785af090222bc49187e1070605f48e38bc282fb0e0c0828c1b0b0a2f9460e8385175e0c840be448181ae30640828c1b09962f5460e858317e61ebc2c28be509de155c3ce802f0b5e14a4295842109021f841c191c717860e145d787d70dfa0072240c1051836160c5f9858517ca13bc2ab891d114204fc284447f983a0b1c0828c1b005e16bc06b8c191a06247c455847f098a17ec2ab85850b062f947e38bf288ff035c60c802f0b5e30743d68709089a2be4343902487870f0c5e1444d858e041460d802f0b5e035c60c844d17e6582c2c185c70d6a1abc2fd8c1d181230442629642889b00bc240810518364d643ec851d020a306c01785af01ae306439f8c1113e21c24342840d079a3f2435a8c08858f041460d87b9005e17b408290431835041601781050bda129c2be847f058e584c8cd849a858f16f40174105820a15f423f410586c62f0c0178105025e06dc2de8bf3027a127407c919b17c904161b18bc3089a30743d3802f01ae30642ab847f025e14e416390b517e6127407c810509662f9428c877f07c652b42df859d27de52644849293181112ce2ab847f025e113460e87a7005e16bc06b8c190a5622bc48893ee88ff0d9457c844d005e035c60c847f02061a3cb118c092c9a525223fc36515f2113460e802f0b5e035c23f8c18895f24f48e3449d8ab613bc2268c1d005e16bc85690aa88ff24647f383830e120d1c1108c1088a708741108742889b1704017428189861d120bec5a92a4629a20adc60923a9015e37e905680ab108422a402f893a30741408c1b0f4e05f42ab802f01ae30644d289a908a6056c93b8909121e241c463889d111a1ffc453875b0eaa1c3438784af181212cc2668bd50b4e2f942bf8bf307d22aa4050844d0efe180c302805500ae04c429585b3122639e4227847e899b05f4266857f08a62f0c94f84b315f200bc06b8c19093a30742ab8281183647a4608934509ea5a84ad59623134e26ac0d88399019513365f2936508a62f0c01780d71832127460e815b02fa155c1408c1b24ee243c3ff875b05a64232259c281087112be1408c1b093a307406b8c19005e05f42ab91e91822056c93b890f0ffe1d543808365292a2be20adc0d70502056a229c28106c6306a140c17d0aae00bc24e8c1d0b0a2f9414080d71832431437e86f916d630241f583c72a16114a256c7df09d61d62225c5a717aa23d4445844d08960f8c1f5840d1812207460844ab8dfa4312252c69f0d0a114e57c935918210aa60ce840082fb05f45e1968714d216a42f9810f17c905f61b190471835056ea568c1a826749ac1e2410f88a62122017c4c5021e2f942f985f70b0a306c25384c5021e2f942f9858518362a240878be50f42035c60c84cb17aa13d473c802f021a482428c402f81ae30640878be5098a17cc2658bd5253e17dc0e889a7135629a42c28c1b093a30742ab869b0afe2fcc3d784f52d42032c1548e79202a4d14ad5815d24ee) (q (ReplayFast.packedGroup 6 0x161496d86b50d5e08441aa899e84230d544c9899b131e13bc3d885ff07d641e2060c0c125c2451c10840c1a28e0304108ca2713ad03063fb86b5139e451c4c580c1017e013c026801f0036003c3dc83470406257c9d783ad20121fec2c185850252271420181151c064bac1088a0e8ff70144026894529d214da3fbd14712a51fd602592d3045a1fb61198dd08fd3013402587e59b3636b43f1c1431b811f6e38187548dcf184439893f6872f087c3ca91c4867b17fc33d8620831b00fc0c640d3918a233c433885110ca034a194c39706520cf2346c6e70d1a1a646a446e7969a19fc5a94429885238545088fbe829b1b8437382cb02991546164855088534c242148e0c8f971be41fa93288f6f10347e447078e0e131c3aa47b58756595a3c3cb97291d05ce0b98a1482f301d49d24173925205e40b98e528f071e844038d7285272144149476f9dea1a549a386a116951db620183ff0df24c123b4c94112861c144a447639fc614623b0cf712af91d7e3cd85038a061404016426f9c9609bc727847b1e4517ce07583bb062106b62fd81ad0be51d763f985f5063e17ca04ec09d097a46820cfc6f1033d11c62d185ab08e11d661b1835d17891d4e27087748ea332941aa8c1e8e9f1634a3e474d98160d54648471d9a6a34ea38dcfef20da0d22325c64b152a1694662471980ee4d9a1bac1b106ea041a38bcf651ce60a347b9427384e639e207ec04b006e03f224dc49b15fe07fc1008b708e2b13ec2a74713a8b616a43fa470f8c2e11a437446d78f2a1b5c2ce470d8ffa0002385c35d16e11b7e2df859a886703bc2744431886610c236ec4db0ef2125407086b68d8b1e4c3cb866e8d6f125475284908d6306749bc46a3864a58d2347c67f0bfe2aa213cc2790c325742343c7bf2c111a0e23080048cd70ea4b02427184e219da334d6010f2a47520fbc61903ed15363de83cf0a9a1062333c73122e11996aba802d0c324a2a331c2fb29a615141ea82a68cc325f4553811117d5042e3cb87950272042a32ac3630ca9196e39a9170822759f4089811117d119561aa8bb28ca30d54601464f988616945394395811e0fdc1ca464b8b4616ac55b46438d2a54ea320d46f154d18fe083903902dd0d0e38283428c7b29dc2d485a114f518cea1b8bd08adb15b4536836314b515b61ae8e428ad715b42b5461f8c3e2c5c1ac8bc48c3f0d7c1aa8afa8c0b136c3bc45e786c632322f1c653069916e612981c5053d16deb1996348b3f492c2cb4591ab8616f46d085f68adb0d7c1aa8af48ad72efc1ac8b108ac314e48b484068abf154c2adc35d290d154e6498355181915463c9878d0f32285a2a6c5d72395152634d907a863f03b418f44238f5a108a0cbd0f1032d0f3633d83cc841b0c9410645458de651aa2a0c7af231d10a6214892c82331e8408c453f88ba5a9229dc1ad228114c63798f508a5b1bacb0d449d804e1272295c7ed2c9914a60398c328a4b1bd4b1b452185fe4dfa28fc2c3146d145e3e08ab889d71f64690448b8f8e122a272c6f72b4d00ee0c2803a89a71bb489c44cd8f7a59fa259c6eb2c61129e279965087ab038cb4140d19f4e0f52040c0d10101129627d95ca89430c94ac2449d8026563224dc32b272d05260a495e289171e9c69144818afa3c6a225c323291510e634a942288131bd49e343c3879e0f6428c42d981be45da16bc2c1240d08de0918127007e2122108c5f10a32161a101c791269d079608f811b267d070e16b870b0ead05f63809494813f50cc73c402f805e306c04f8a8882af13143ad412faa123f7a06ec409041e42ba017c02f17fe52dc06e817d183103760ab80dd17ca00bc5ff805716d6027c5e181c90f3a065ca6f8c09025e133c3488fe111e223f447d8fe510fe23043e791af0bd208dc1c185af271a30720cbcfe90fd5055e01781e517fd04be1018e9117e5035ea5e8742813f00bc5ff80d717e6157c0be8c19038630740978c1b005e2ffc06b8bf30b6208445ea94ad1fce1c2460887af013e269c4d585a10b4a2f9453487a109ea39e4aaa941308ba4cfcac4412f805e2ffca5b80d717e6070c60e87af005e2ffc2d8809f134e26ac970904705b204bc85583830b4a161c53484f51cf24d140ab941308ba55d2097d047025e035c5f981c3183a1ebc0178bff0b62027c0be8c190b0e133c73c8459032e050c0a3813f1e9a384c4028efc85b3035c5f981c3183a1ebc0178bff0b62027c0be8c1909da165c2cc845908ba56ac20b84cf032e3c942928fbc832f13a407480ed032d070e0e18c1b0f66269c4d582b08387035c5f987ab005e2ffc2b0817d183252b49f7890f0ffe133c0be8c192cc21d5206bc2d908fe10e40e18c1b078629a4225802f17fe269c4d580d722d613ecaaa845d0b422f943d094132aea549221cc43909022be2244c3032b8d120660881c31836112c1e18a6902fa30644d389ab08fe30749f5838307820efc95581cd03a60bc40654439838610e223fc5cf2505070e3e781c2889708445ea43c3805e16945ff43b995520fa4a7b42d9805e15e45ff42c78e12408a0e1c0dd17c9035e2d78c1d0f4e00bc5ff80d70abe00bc06b851d17fe307404f8bc30386112c3f085a514d2249443f891f1156242c48e8869058e2ebc824844d08fe0ee42d18bd505b20d1c09781b70a56176c3c184bb2b7a) (ReplayFast.packedGroup 6 0x4f3c9ee48138e0a204a257c1d7246e12bcb4348e78e661cd406548d58e664aec25c91708d631ac4a6c45d5a4360a120d8c5d5271a06c49a248bb8612410245cc58d23351cbe39792b8916f044421d48b586060bc406548b19f1e1fc23aec75d0fdd175eb24823685f3012c1a342cf85d60be4065425d816a0b3c459825c88f7051c09f8da288df175c065426f84221ba200dc26f028e006c6c2846f08f6360a2e5c5cb0fe522b670d81471e5122ae189829e904f135441348a988c248c206bd3a12c1a035c73c489fa8fa39e244ec25f223a096a44cc25f04b600e488e4189ab5606220f7c79503dd09c63ca879904e1225eb47826286531efc194476381c20262007c00f0ec51c66007871882f3003c0bc439f801e0e7a3afc00f0ebd140e00785028653003c194475d801e1d723b0c00f0ec11996007866485af003c16b41e5801e0792220c00f0881107e007841e863f003c18f44af801e12ba1a2c00f0689224e007943085e7003c1794213801e084a122c00f048921be007886e9123003c99f4889801e54920f5c00f03d5221e00790848087003c021406f801e01ba442c00f1b9d220e007958890f7003c86646a5801e1a9243cc00f273121de007968090eb003cb07472d801e1cb2439c00f29e1129600784a490e3003c741485f801e56e21c9c00f0725216e007956890b3003c8db44d5801e135242ac00f2ae9214e0078980908f003ca0d4845801e49ea420c00f23450bbe00782ee907f003c8bd483d801e46ca41dc00f22f120de0079124906b003c81b40cb801e032a016c00f005920ce0078fe28a4f3b9c77685271d3d20bead5834a90571704a1c48298b824712413c00f2a7d20967f490f10039208e2e093552aa6166a410c00f0f7e1fcc1d591b6903b1efc09545078a0e0ba20b0c7bf02c10b261438f3305921fc240dc6112bd90a4e1498ebc8563003c15848178dfa024415248138ffe59cc3ab42938526233a406c00f13ee46249fe47f5801e59623f4c6110e621ba23d9c3ef07ee024a36cc7a11cbd160e21e90268a6f130c87345238dde118404286e50c22440a084c461010a04242cd448d801e140c860802c890b17043ca878f0b2e1b64095416d8f6613d43d093a1271a4d1473c86d906ea1e6a049c00f080247840b68092890708443cd429b86aa00ba130c7b30b0a0582108c00f21e5058600785c11cca1d74095412187de144a060c3bb266101469f7869b2969013e5a6835d15e9013607c813c8097449c09e401f8c221bc43748fef2849006e14d8d80801f012c97a81210096006c007801f00a216142f681291c05007e02587b900961f34821801f0242012c3ce804f009a080c2cb85830bed007e00781210096006c2c281290f3a030400f81d70be24a643fa84030c5e1f5a090c04b25ea14dc1088944818719ec52940bf884a3e4a058c607277d0146823804b816203040b0805103ae012c13040b182c2014406082610f421f5c05f8121060a030c058800f09ce123424195cf090a17ac2868596890b09843d080bf018659044244051817e030c0608121060a10cc130804f009a0494025c04d0096036c701851100a1098605f80c1009e013402582610b1e049406d426182c203040eb804d0096006c0078e0301b604a44fe858a80a31fa4028804b1e12148c21084371b8505860b089fd04c10586007801b02460582130c261009a003c00d91470246012c2c5804684c313d48a3804d001e006c0918e030096011c3d087d7016243a428c84850b2d08d61ae802e82c302fc060804f009a0494701412b8b821fba092c3bb068d04868a3823502c102fe09080c1024a02fc84682610b1d02fe0908125025602fc05885f103b904ae1e280c0824b049411a812b02c3204c4b8412b8256048406080c3016242344ba84e88257049400d800f0256048c8cd412b824a003c00d812b009a012c023412582420304026804b02c20f142f8880d024a011a406c12102c203041e285f10f461f5c6c7884884c34b9482b416182c20484a6087a325a90586090816125ca47420b0c235024225c40b087a310561f5a0b0c0c10f46014402583c50fae17c46c7857d1c01048611a804f00960484130804b009e205a090c1210182006c007908d02c1148e028804d00964c44693880d1e39048611a804f009604842918817a0960964409c35d1299148e09088130a460134025819b099e1324518843f13c9048611a804f00960484130c25912e104862918813046a0304028804f009a012c40b84f30aee048450585550b5e0d744a68261068e4b4433c8383123226e2090c0c1017e02c409048179026030405f80b1128a048609081dd0789204e11a804f0096204c092852304b2255a092c0c10036003c8468124842316bc108481390260134025858f008d204e026804b1c06011c2f682110b151fd6028804b25d63bc477584251b3908d63fa8229009e012c11a8f351025205612182391eb9204e3eb804f009a276a3fac7f504724b4a407c4251e95203621b8dae90174fe431048059fda19d2401c4ef0a11200637d90568ff716f494047f7839217a20e3c091038d0846028804f009a080c8f740c181824b743df831d2aad030610880c12a5226ca060c3550181160e98587d68423030497a87b9009a013c10192e112be4ebcaab834d062e402433c87fb249a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a49be4969942a16a45084889ad462224673490d921a25a459646638dee198a12ec78f04b92536920819d1299281e44c94d493eb17041ba87f2886b28ac9838dfb086a381a4edca09123926a665985ab154525062d485a7152924362d485a1148924162d485a1157521de2d48a468f970a9c85082628d4b16a453246a1912219ba338c729082a19c234dcbbd0b462eda2cfc3f310b5005e8a380168a9b170409585032302165a1f8c21d04b509763ca85c10b3e04aa00bc01704ba2434af342e787e218c212ec017144a0b9c33c87bf0442097419594d4899b022424a432b8c124b5c1e7940e84bb0cac173854d0d360972195c2e70656005c00c86790f6a13343978893019637bc8fc469b89e61e7c00c86790f951a564a0947314bd153634a854d04bb09748a389048d2b1534173832b002e1f1c33c86f30f6a21dcb0b91e50d351536173832b0cf21a52195c0170a9a0cac1ce89a88a9b005c19586a10e5e0b9c33c89db06f10cae12e801705ce00643529147295d0ac63cb82cc84bb097417389f5146219e400b82b10a9a281c195454d8a9a0b9c15883fb0032005c1f98855251618b433c89f5146f1ed4266872f1be2032a505c5cf2501084e08d811f042527e670c924b2131153617389f51462097400b854d227e3b0c2e583a910ee27e43a14877803219e42668877112613848fc454d856209743e3858f002e153479b4a0792920e748b18453113113fe27f89d88d3715342e7944a85630b9c4fa80170f7e0064158825d2c2e0cae195869b141527d612e832b13e91cbe1d4872e84bb0b9c3cf80190cf2097427987cb889653543b6c3f3140d0976173867904ba1a56110851729aa1db401c825e84bb0b9c00c80170d4a0d5c1ad87f50f95005e1ae8a37144a1a541738679228e241412e95e507e6005a482c69b147d005e33c84d30f3e00643e18609044252540f795df25ae57c4af7844b002e1044065800f058a2412307c79f2512183c4394905920a28ba51bc2e70cf24d4434d8a368d9b09a4b3c92a50d9928de34a8a3714ee1a2434a8a7b0b4e334a53dd1a705cd29de3448cfc94d3140c2cb4a37946e289434a82e70f3e19e43e186090442525496b95ef0982363417c4a378d3628da529c383238d28fe3448c12946f0b9c512869506ba09743449147182528d617b908c935726ac66085a719d128ce5198ced0b4632ca519c5a129c128c633c935094171a24505425d8f8a19e4110949525ae105486b86ed0e8a0b14a6a94cf04b928a62d7963c944b451c5124837878217d441b85fa944f0e641a34a258d2a0d74a5740ff81fe567a50acb1d0b562902508c5a7147d1f2e34d8b16836b18c40da87ca941f0314059830e836b1e3c3cb87950f3e0b3407c813d018a06d44ed4a0d816a45da505d3f118251a86350869b0d122d423b0c3f10ec11b7630487c3003219e4a6a83fb07e61b72503c60907f625f24f2c35d13c928160e885c30bed27f610e80ca93f312f48af49f586ca0d74ab249e78f3e182cab549e586c62ee24edc60f044e01824d2c39b134927663e2959893530d8c1b29566863f469400c867903db58840f6831f271d135e26f84d701951b76a07822312f91a568f382e68bcf21544c445cb8f7e0eac2e5431b92ae1bd44d486dc85cf1a54173831b0d12179a4ebc5a7152126ae2d085a3195d26a6380929c931740ccab5464386ae2fc2173c64305ce0e444d4491bab560d1a173c6430636006433c891b13560e641cd898b060a576c8dd81d9019613644b8877705ce57ea4e5c35d182d246e321831b003219e44e589ab073a0e644c583051236412c8dd915d063e1de43758749098612f42cd49d386ba2bda4e7c19100d5272e321867926ae26ac1cc839b13160c141e2877701da221c48d904b22ba56da48dc31b12352716279855492371a54344891a93734d1425d89a29367169c67349af827a06420b2c1cd02ca49d2207c4fb081d26ae32189a9877e0c144c541f583ea1b924d3d1f52c764d124d2c1cd0781268e27a934286370c6c4c5d1471315174627d85d12ab9267e2d085a71641266e05994f4932700f40c7498f8dd61c7c3b8498b8d2a013e3e38365009d26263d084f50f3526065ed85a3180925fe01b851892fb1e84419888292eb0ea406543a387460e9406549718faa1de24b6c6f50db925ae3ca81e50a2920be190882f06f9093e248824f0929257e1348ad092af1bd4a28494d894e257a18ed64f0a290c6e321867904424ecc3218957129a088433c831b063a1c9c94893490ce1257e200914c92af190c4ab895f129a0c7611087c30cf20c724afc679060a47624abc2210f8619e4393929112a719bc33886132209253634a855a863b0c6c18e8349069a06d4858825a928316a4a34464386ba25043e391470c85252694184c326ad25169518c7a8ebb171c3ae49438b7a29324a0c69b06ba451c605493d86060ef2171c7c305860b14171492d8b7e165cb50907308c6119ca1f40a582ce0292494c35d1815249639e873b0195248e2d08b2e92370d74603491786ba2fba489c5a30b4232b2488d25b14c9243600c87f492071284ad1476190aa1d8247fc8550f352226b5185a9156113f627e888891f3076418183c491ef0f8c1e546058dea1812477c57f22991c562de871491db09a412648eba3ee0a2c12648e985ee) (ReplayFast.packedGroup 6 0x1b42699cc4704d22e7a65fd427092d1b4610886d100ee32fa551d41d15464de236bc0750dae491a682c5bd091914060b4850108d21672680cd0519fe1c446864c3999aa168c69b4a9d8bfe19143d286228e3b33ec2d0871d1a6a34cc54e4be59a0a2f9461c4cfb9a024f5467d4bff8f322ffa30bc617042b08546b346db816a02dc3a346d18e7e084436d86d1017635ca188c2c50621341e66489ab20e2298a680cd0b1a02341a165c6ef227a0b2c37041c1802e418a0dfc1c1037e32226c0cd7b028e09da6bcc4192292278c06481f48e3f1ab47cc861109661c7c7b14d77805235da5eacbd519ed34ce3848d32801309fc0044d7788d258d2374c3bf07820bc40e880ca897312e43744d75941225041c08f4914290b1e3d682c69ae7185c65f90170e8d359e22f913c9aaf56742cc4d3f88ce45b2231c40f08c61292430c8610c9651ec8fb9456942f0a7c15386f1142d14d629a84069a77133c2f447e3994a1f8a1b9c6f106e5349e8fb8a148d3b447c34e48098dde2024108443399fa10ca612cb350b422d0a3e0cfc9184a3882140c2810f81348e83284989a43348412182391eb534866eb822d1bc91f063e088910ced12d62fd85f501de44bc25a84e6813f14d404f4cfd819202dc187415982b235da34ec61109f910962b98b3482eb1a746bb84251cb2000467e81751d5d13f67ba84fd0059344e97b8eeb084a3bc2687cd991b3911de23b8d931dd133f675f84251d810466308811890431f04410855499db15f42bc8b42915b021c27443d987b2165a117c6f3299905660b9822f0d2d052e4568159029636da137d63f04dd1b4e369867683db07b48d24ceba02a48148e6446388c6032a673c5ed2689324e6938c9319cd006e00d8cd699d3006c59447e39b8a1f8c0a18ce7a64236ba671c6bd25c1337e05780bb061d0dce1e283bf00760dcc14f4cd399720ef261ec57d1879306e2be8c1a998f1bc49ee488789ce2812137c4e7096e221c05e826e998b11a41f046e3845a379a004c0090dc5330e07595ae85970b2c13f4cbf8dc61b9403c8210807f00fc20141ed9d5a07b221aca390b4a2b6a05fc0bf086932ee56485a51a7932e605a80c503b932de3eb84d50dfd32ce59a85a9149132c6124824304723d5a657cdd51bae10846e94435886a3792656c493153510d66f084211bc502fe05f843708563e4205fc0bf1f2910a621a8428994b051c6498d268fc71f8c6934c93886e109478e4c91829e051c7504c498b0e411a363ce171c1e1b1c6f94c3d8ace2cea619c0ef22b530962158fd0819f372c0678d88983b1c148114c1b8af2159c68a4c198df2415a608c0c9016e406c9274c09899e32e25ffc79707c12fce4f8920527410ee626583b897cb09a45c84bd58b522b02264c4c919b1208629596708b8f171c4104bc390f6215494549b387f6047c8fa4405880a0fd44d94a7b89b657da528d36d14a10ece92088ef22be570c2de83b31d5629ea411c5cb0f7e20ac2e0812b2bf212f42358823005205ba5d7ca6f0b522faa5ccc8c711be4a14a779538955733842d48aaa910313d457183d10b3916b62d6888108a12e5e190853f10a92e4e8ca889111050afe0e38817057e285a5c4c7a90f5631da5bac47d145227a25b5ce191cda11745acc16700592d463df822125221c9c356895287630ec43ab4a6394c6169c2d08cc2960704345814b2d899e243c3ff87da963b01dc03982a485df0c2c177967501952c5e2d38cda9623169c5c24b0796c216845b24b0387c647d257cc50f0f352bd637c92ff2c952b9e2d08bb895c713d4ac793448c734bfc31c4abb80ca428484d94fa9573047c08d887a926b2e4c49a81ff16b92ade38291f727624bec9168754855f0abc7904a639962168c67549f596ee31b4634824b184922ee26787da90a70d745ae475d9e6e278c70c45d9899e32fa237c5d908dd069e0df8a628103069c449405380a65a5202ac70300aa02aa019c03301011cf6732873c8cc71acc331468d8dea5322171c6f511750b0616082e288731ef43ae41cb88721a3206cc0d903951e4e17388528a1f1e4c4fa40ff8a1e03fa344c4db2a3117ce16185f28aa31bec9a0453b81da14ea24ec02909390b9e30682e686e70dcc2a8413189ee5482022c04502610bce28682f288830c9422042418d120902040c23f0101107e27d841e839706640e540b18f6202c2301c3e50c061882531c1c914c52ace35494d495631e441384aa98dfa0224b3b49b9934611ac063812d13712a9e175825a93eb1e644fa9354954b42841534aa3818e269a1cfc73b073d2a862c585fa953f4bcc9d84a9daa1e34fa54ac70511e62474b1587569513318c2d48a78830b061414f4a879a1e16945554a7b82fe17e20b2c0b302c9267e4cf8b2d0b462c7253bcbfd0b422f8a52fcbd30b4e2f8a515cd130b4632ea39ec5c1056e4a3c39e886e93af275c2d085a91565275e67485a5153d0e06515838113ad297652e85a9271126a64d4936b154126a62d485ab196125064a089a8948f44fc8da8ec282d705ac523859b0f3239f2523c16b0b39291600a961e947f181c43646978d2e39546f68f2e946354b46404a09941228c24d9c795297e21ea489c913136632fa518d38b153928ae1c08a9e944b53746634a15942a2a9c2d38a98942b16a42d58cb6942351642d493749413)) (q (ReplayFast.packedGroup 6 0x49f40d7919b121218bc8b485ed11be39e4227828f0a9256cc088880e851f0d7423d802f27a63caa075cde5228e00f47008c4b09fa00c41e0839b01520c0c01e879f07f6082c3eb84410c5e18b412f8341131102a66f29147007a380462591e700621f1c66f8cfd186602a41dd80eb03a2431c03083470c6e45a444040a9a28e005c2fb85af07820e0c48c951e814f176c2358e78807b00c46f287c7014e1bec17b82ff05da00f436082a51362596c9fa878f26b9029e54d80a90f8e479c16c834f03a200c407583bb1bca479c8a380a7015256c43b1801704e20bc41e9828f04a60ffa147c1271f463e1c74a8f01051e36ea1ffcca90b224b9c94b43d3aba60d1c1298634814f029c54d41a983520d1a1bcc39d0f7e4d5c1628f8f060a1d94ab8806106f1029e8f3834f1f4e02a46d081d100620eec3cf87d70c5e16444d780a6869f00c48f380a90f3e1f1c25a82d98b22162a0d7c59d283a1662054c0311bca0c841c889a1195652848148027068e06bc1a740319bca1e7c01886090f860b642a186fb05420a9c0548dab01160f4c1f985e687a71f0ca6883ff07a60f3ca1a81c51e6619da2a1cde505b200c42a1908d0fd65114304879f0f8e1fec1df81f3078a0e641cd810503a648d406588310b1a13cc20a910d10411fee0188543246a1fea418d19b023e21e23fdc3fb07e61f0c30485e68a8700c416c9147211a0a141a8cacd133d0b663cf889b05b2451c6f2803104260d4427ecdf323e90d4601882d91bca084c304879f03e6041491a876c85b300c413882858d524762138c36512d104161918104845f13f40168799082615520f9c7c320da40a414282831fe217540f980c910620d442a1827084271f0c1908391134232ac814968506a1026610d94a68063084c6f280310f8e1fec846879f077e12241cc87d7246a026424e84f5136652ac231887b10bd02661fd809884271f1c01887fb23ce1b0484684e3233a48d410986c125820fcc1fd862d10aa4a2c2c6841b0859084e31b879504261462018cde50f8e00c437d82a7006a0a84a2081c504b2283437d82a1271e0b6411795a49c0b0c8c1134031a28e00c4166c35d28a900c63fd8031228e37947008c4b1be647d41fd879f11f21f5c04cc8b30c5e098a018ce050ff61f1ca2086c11bca451c00b879f1be648d427a80a727a247d48b4809907f621541df82cd20da0d040188ebb06ba2b42702c8e50ff5380e2ed95b509861dd26ffc4f323ba0c746ff4e01a482129c279857f1bff06744ec81228ff737948f387fb002e0efc1c1839d1466298c9d88cc8807b1b0431c803d2bad37f61c895a498970c841c889a120520df2506c6c10c72585450647fba11a37948a387c7233a1bcc37d812728820efc1e2839d20da094439f85910b16312a2c8c7c50b2204e43fd4d838f1e1e5c1ce8dad1161312e73a8dbb1e06360c50a4c4586424a2261fc1b7268930de6fe901d187e312c61b8fdf188937f660b8bf917b63f7c60249cba4ee4a344e54acd86b62892563cbeb17ce2f74a768bde955f0734b0c4a998aea57ca2a4cac7159a2abc54c84cb081a15226fdc3bd068e07446d095c302790b6615382d90789330e1c8854b19860efa2c8d5c30b2258fc0b74c4195e630be2d08aee8b3f2bb42d18af282ef30bc0bb8c40852f26cc2cf4295852a0a5a6fcc5a517f906b63ba85fb035a37de0ec81ea9be706744dc4df195da16ac51d4def86ba2f5a083c1071aad37b690d96452b5a0ef236dc461043e0f2436d84b70d6d3796376919c941b57d450682869bc71e7c944860d0c1d18de31a86370de61b0214ac23f052937863df83a7105d377626a873c9baf16844ac469d8de21a72455d57b06991fce03b8073015e02ec45543ab8f7e03141d588b0816713546e7883f0bf5026e2f584d507521fca04cc09b0132004c05945638af62cec2b18b429bab1844b4e47378e721cdc0654b838b4616845c14b37965216ac524457b8af615a459b49538cf2254a6e7c4d509290e36878838c95972b2c2d28d409b97295c2d28b9a8a07140c22e859d0b2e557c0c18dc9ab6a12526e3c2d11b69371666885a31a5d176626585d89b872b2c2d58cd8953b103454e43dd91660f726e0c67f13d934ce10d821d001133166998d4e968f331401647bd8f7e0d2c51187f28dab39645a380008a9f1b543de40b3816605ba122c02d048a03e42a7472d8b961cb23a9c3070ea536de2fe919e86fb246c1be4cc58a06331210ac211042a00b26dad40b2b9a16626d8c775263209626d7cf4927c221326d6c7bf075242a26d3c3e30ce9367e35c889c9b3b1efc108879b2cd6086c4194d9b86c62e225b5d22f16d51536732854c9b331f142de95c322d24a026c9c5fd05951f6e3ed90612831363e2ff86469417162c0b0490589860f22320c9050c8127d64fa8c6a92771d5440dc4c517311fc634385cb0b8220741d491812bf11ef6b2287f08f771ef450540058dde1eec3988005202a206a242c5c1090a20a4084893a9b131bbc82b4a8589f65a4a3a9d5770ea5203e0bd8da2837f06fc54244379b8a3d1c21b880e9b0f144c18e905e9b0b4aac23083c89b070e043848940872f16bc38083969ae708c40654d67997a169c6724aa38a2a47743c895268b6f2a8c2db4771a40a3bfc3b84d358aae453460d41db835a076c2fd46d18c32) (q (ReplayFast.packedGroup 6 0x230c46493fb10d50c5666085a515210c461ae8c0480a70d740294241918e0c442d28241149d0c464638b8504830ba45818e1c80a7451ca2a914700a60d741b28df080a74a84029409583b224f2029c35d228e014c5ed85ab14dd014e1239147002e0254a248739062a15a48d48909121e231c44688d70ffe014a07ec6110621014e8a383150f4e014c00b82470f8e09045eb84470c5a1f0c110893f08ca13fc3088361082e503c33b80fd0e02498c12c44478bfe2a2a120c0170b561a3c535862d07d20144265927f0f8608843809059088d02568a382470c2a1ac2029d2a1012a451c123805304e21b64075846480a7005c8a38247060a589ca3c86430e72014c1ae944880a70d742be848b048e014c93b83150c5a242448784650bfe231c46b86eb0c420f8c8fa840d04821924380820f1b61014e5ed8bf90af6305c1f4840d118a23342ff88d1111e192402984488e73451c358c35d14b90256756852109ca46949c781d103b20e441cc80cb012a136400a919703d65692321d6270c6f51e46cc42f9873a1efc941815526ae1ce410e8d8305f1055611096232ab2288a07ec7c30f4213d491a846509fe112c0aa897d01fa18d601c91f4806b0bdc8c688f9072200d444b8258806b0bdc01a88b3198e0a7c00a95a48c5b2f4c2d58a668c2b15fc4a6460f86060bc444380ca8bf729442d3926c8bcf22cc105803723e9175e11682568553145418e82a90a25118e012846289ff13d46bb43b38afe0eca27bc02909fd041630a8104824313dc09041b587ea06d22e2c6f7101912ee25d86b085e7046c17940c185860302246ce510919007e00f91708b6f1e743c143db8d660f6a120c7ab0481028e8d680a28b23175c8cd457b97b61a3c60b454f8cce1fa43ea854e8a9348dc4968d7281bf46949c7901b01be2112232c4f51be616dc27e400f8c2225f4014917110e2119400780cb007658622a1c7a1230512d691286bb1d750ffe934965f23e90d3e3849254858b292c2d58b5e848f451c05382c50652017c1234329858a029c8a387c701ce2c62188d23509ea220a158d28909f60ac2073d4450d520a14110949504be039c18842c5814e451c3e38de929121ea48f382c5066e1d642be80510e0608d2162c34f07fe029c8a391e7002e0ca42be83e329121ea43e4890f111a12d41b182c489e302c401744b587f61f1c0a483f310aa378a194d147014e0ffc1f187c7163205248f3801706520b644f983630afa49dc487888d058b0d7416244b18b462ff4600956317d90ffe05391470f8e0ffa23dd3e917c510564388a6887ff27941e9c5a71bd10e7e91a84f5103a1a1c2e0837b0b2e0ea425e883c86f7207434395f7075245ba1bcce650b8221621b0c5bf08ce39e2022c40d209e14bc2788044858b0b145dd434f814e451c1a2c7c7068315b419dc5ab1bd10ca63df879f066e182c1fd83f310aa367427c879a862b2f342d58a6086033f741ab94b2830f0c041b08186860326341ad895485b343bc19b89e702050b5e66d8d5b1fbe350a162cbc5176e558c5e042b186761552152c7ab0f52190c5c44297a9660d6c2bd428f89ea47d48ae8d5684271e5455c8518835f1e54158410789e60fcc4ec810387f60fcc5e140a9acca466c42483d11371029e2be803081330744b0c403d89ea041c4c440319bca00c401e839d0f7e4d5c054809923ce200405340999bca00c401e839d0f7e4d5c05482c50f8e026437d82ff05fa18e47c794d1065257d4039839e81530b1418281af1f1d02666f2803d00621efc1ce8099014f337c1a24099a88a0c041bc403dad3e1f1c01e8213015200c46f287eb2b62029c18182f1093a48d427a89b302061634a5583f3052e215404c4103936648d42318bc2814f479c67e8cdf1366059405383f30c720c548f38cdf19fa059405384f507e652ac24e89b310f6144c04f92a90c6e1f0c9e887eb0f3e040c8ae8593078244342aa41038316101c1dd82d70205029e4d988550c1e029a109c03d015200c491b821306060bc48e3839b09ea24b406542138f3e226c01e803123ce30cc8a380172a3e41cc2d78a53123102a6b4f91e70062379410987c301521aa41108ab3051e0caa109c03d23ce379401882d3228e005c054830305e2084c91b91c70736032c1a0815d054a171483984b109490a968e3838303ae152c8f3848b0f92242448788690ffe0a9416c434183ae49d216cc5bf20e613143ad8b171a150a9648c90630b5e33ec83985a7098a30c43ad901d17ad02a68f38de500620b4c00b80a9042728cc53191f7199102a601887c7007a479c61981d70bf641cc2de858a807b5a7c018803d015206bca228cdf0fe902a6054803d0c1200c46f282132b620414a229147035e084c66f876d09f902a66f2803d288a00c4169801701510a3e3e186a90442525417892d7082a1d120d7c6a90442281a054c9a91a4e250201ec0311bca1f1c01e80a90df60bdc17f82fd05da18e4360917707f6596cb0a82a50f1e0a1c03b820d10f502a60188de523ce02a41ce87bf26ae0b1445840a99bca479c01882d3002e1f1c054886081d70c841c8837b18961e3c94540a9807a00c48a38e01015203ac1dd81d1035e0f4cb09813d09f214620d7c03101d602a41818de5228e00f47008c4b0916479c39f80170f3e0f8c1fd953d1166272c6f984f50fae) (ReplayFast.packedGroup 6 0xd2430e830b05de061c8d2938f03a207641cc80cb09b21ca48cb4349a28e0bbc03380170f8e061c58c938f073a0e641cd83832a3e08f4af98a990b4e418c380919709ae16842b4430b8f8e1afa0c3cead030d0bbe03387c70c3a1b0a0e2c36506ba2bea06fc391105d019e06f80670dee1ab418581db11f251e48d2938f03a20e6406584d90fde071447441db85f61bdc8a380170f8e1874a4485ff0f520bbc26d878d0e022aa415381c703b642842ab82590f92083ca6b42efa28e1f1c37b8de90b4e415c4f2406781be1f1c30e86b90442019c4de82f7211a1f1c30e803480cf18743e386b90442037c033914702921d640e086fd15520bbc4f987a7069227949e084e5937e08d21a4c7a70f8e05243e280170afe129c090885502320d2411a838310350bbe76185cb124907068a387c70c3a37a42d389e50afe13cc6c3894281bf070417b893b05de148427281c701bd0bbe0e0893b271e0e6c1cc86f728f20bdc3b688e905de1f5c29681c4927707048a387c70c3a1ae4110893b145a26f637e88e89277019c0e0861d0f8e1ae43d084f30d3904c60918130904f0d744de469d927e088417b88e904b21bc41df90a10896569414f41c1a28e0704333c7890e6d070649d87a1222e451c3e3893b0dfa1cdc2bb80170eb207044f992771b12243c40982348383451c033893b0e6e1f1c30e86b90292599c0ab87a109e6112c37e87c528260afc34e866708be21520abc5a50ad904ae2d18de880cf07045068a350256070433087c714a2162c8a3857d0292283409581c1002e1d640e382d305d6209c4f9892723ee243c11a87ff02ae019a413c5cb104d294602b812a941b070409580910dfa4f7409591470e6e015c3c4c5a113c904ae0e08789146a1e248a387c71bd204ac2d389e4825708f48a387c707d215f400b861d0d721d643e18221099604ac4f987a70796014411a87010de23752095c7c3228e415c378823502561804380864c8f13451c5068a2c8a5b1e242964a4faaaa04f41018596945b0d745124a0d847a070449d82f70f8e163430e86b90f8608848cd811b2b460dcc4744a0786ba4eea49dc7c7228e37a42d187368cc30bec0e3434587d60fa462841c18c3a07043b686fd0cc20d12421c2210f860ef4b1195592701198611088e88b8b1f0c308897d2cd61e6418e43458dfa59a48a380170f8e1ae4756938f07060e641cd84d728c21c0411e81270902162c8318661059f35ac3eb41c5838a14820e0d147002e1f1c2b681490afa07043e186ad044225d43ac83450dfa281c16789f3124e242448787ff0d1208d42e285a913c91a26382893a8b8b1f0c2be80170c223754b3587010f325a4c7f342cf8dfa1f0cb3382b70b9619ac39082c9059e210c06541c1a28e1f1c2be80170c3a1ae415294890dee0bec2ff876d140e1e3438085c513e649dc0e08fe7121e0e0c2d788d728be191c1078347202609622e2c6f70f8e052400b87bf0e5e27dc53d85cb0b8a20fc11a8dcf0d12113c1f1926e940f451c4f3c7c70ada169439b4927924e4eea168c0c905a24eda241c8330f4200b424183ef2666117c9028bfe93b316845f349b986ba1a524d8cbe717c6226c5f549af9f665a8406549858caa2e8a31ec63d06ae1a5239bc3630e6d25d601383230436568a0e7c211043d00fe201803f1a71019e92291471b72019c22d80fb039e25d207dc091130a03ec0c5498d8dde12446db86e092eb20f4167827505451b8637784950dc244f404387188b07118437785828a03140430b4905920a1b824a6cf07212905a68f1879502d11f9e3d086ef09ea22a4230941323c247140b38211043e1f9c0a6448daaaa123249ec0910dde4f72461c12110b5206e382811d183a206c48e489ba4ee243c3ff88d71212231c3d385ff0cea50a438484210c8907d637780c908b612dc0fa489787060e5a25bc6ef08b612dc248488d881e4aac45a4887a00e471243cc4171fea12fc839473b8dde3612247c48f28e9174e2e9873b251d03ee07d959e8a6f1bd48164497840200ba105ccfd200505ae12c820b2142125a0b4c461043e4dbc0b4816b0a6d218627a85488ff71184b3246e9840a29c20d6c6ef060a136c3ba81ad0e021fec2ab938520c50e4e47c96a107261ba242cc233109920d653585a917cd0276230816b0dde49143eb809d11f21e2436d88e7043d20c652c85a9174d20869ca8df914cd20362d793708f67169451d4397a0c60e5c48c4093826213d48fa81e701251e3626d941f12ad07ae91c81ea8e4b13d43d990268b5b12a42d644cd8e022e6204ec6fd248a1f5c3c68789013907ae37e846121e21e2c3c485970b3a087c0d9872503d6135c266480589ea118415e963507c6009c6c98620900351845c347238cea305a059c4db140a09ec37a8461137e1c8c392858b016509ee26d8a0524721bd417187750d6e116441a409d84f6466404e8a2d07251fee0e88df68fdf3ab48cb938f234a1c8c0ec804281a7034c75e47e98d5a07b23c1c57f0b7a16423b6d14700a60d123b2c80525191cde1ae8bbc8b93172c3df87370fde4ae42e489748ec746bc5b447398b5615b2390c7bf0e6208846ea45c58f7e172c39091370b891ac6308898884bb1e8427a825d15f1190e30888828b8b1cbc2e287ee8c5b01f49b1457ba852108498d4569979e0d6c590448b8bfe)))) (q (q (ReplayFast.packedGroup 6 0x1cdc3c481cf09e61e84007836310a61cdc3e38b19002e18742d18de92556504c2078577084e05a45b583230436112c6d68d9f2912032c26b86f50f52021c24c83e304e905a600787c70e6e168c6f48427046a18042bb84f32826214c58c801713e605a493b8909120e237c7f28301174603545ba82690236522412686cb0eb21c0422b442789e6504c8f0850102ce1992180c8c705d2387408683e3264e47720e7c7370f8e055c39b87890f8e1cdc0e785a31bd22c643df897509ea504c2c688c2839f1cdc3c480170602249c4838fe506c61cdc3e385a31bd21e8439b800f0f8e13d445c81692826046c1ae87c713e62c645dd85410e02109c3ac8457039e50ba22bc7c304421ab435044278b6253b497d9489046a224430b8882872b543460241318f92242446388a102610a86463867514ed0a5e14b82a117810a5e14b83eb026304c431343518dea136c356898f12ae133401742a188ae2ee20b4c16900390a5e23d94f916ed09d63e48909118e519c70e802e84e31e9ca2641318262188212fc61d07c6519c310802f0bfa1404230816928560b2a122c5a514a9079e2068f7e83b7187449a41858d5a2652098c77f06ae0814198850916ed019e9e9802e80ab168c2a08cda801f451c033801700aa07b40078131038a061484684af246e471c2ab87f507060e6ca8f8875153e4fac11a81db0de21f0c46a41858262097c0c286fd04e10616098825f2be6019c02a81ed038a005c58e87f52a3e061411a8575153d06160988055030a0bf412f812700ce005c8c18d651ad90616098825f00aa003c1e283bf03a207641cc82711fd626ba098c055001e0bdc846842700aa0bdc03387ca801f015400782f703ce04c437e835082632c7402a800f05ee079c54c813100ce07b40e282d3030a1f0c00b87f52a3e0d448fb9277012208d448788d50ffe21d43ad81cd098a03ec24c41e78262019c02a81ed001e0bdc0e2818520ae1bc411a92350f42005c3fa951f0f4e2a7c54a8557052e231c4b591dd09e64a14ab5811f07c64b0a098c42713722c743d0806700aa07b400782f7038a0bf40c287c3002e1fd4a8f87a703ce13cc3b6844b026208d454f88130e0a155c49087dd23ba048418e85af048904c63e1861111aa0e5409841e780ce01540f6800f05ee071416981850f86005c14b927723ee243c11a87ff0c224f943809171202a19b2007c1e7096a003c0e38350801f12d402a8dab0fea547c03381ed038a06143e180170f42003c37883bf078a08d41c88399153e155c14b91dd09e6245450b400f83ce1e8425a80551b561fd4a8f806703da07145578185002e148427982a1054e071c9e182650116112c00782351bfa1c14a0883bd07c600ec28c400f84ea239c0074521896a01546d587f52a3e019c0f681c503ce2abc0c287c3002e1f1c30e829724ee243c409823511aa176c27a8e79238a1d3a25ac18500ce47620f3c9b903ce109e37e876c83cf01540c28dab0f42109c279876d05420a9c047844b0262184430988911bfa079a098c4f30f4255ac0988882884f019c02a8185084e36ac3fa951f0f4e07b40e287c3002e0a5c06f87c9121e204c11a861108ab13d401e89eb2c31109e51783bf078a0e6c4ad418580ce01540f68017030a0b4c17b81c503b61ea42138a990f92243c3ff93e50e021c249ab951e884f01540c282f703b617fc03381ed038a0bb416980170f8e109ca8f870927ca23cc47a88c7121618844e583e31a69109e3df905726ae0e743788f8e830b109c02a806703da005c6d581c70fea11540e281db2a3e1ea41a88709096a1bc41df83c5046a0e0c9d893ad0aae0a5c132818523b912d600b806700aa07b422a8dab0fea547c0ed81c50f8e187415084b511360d74ae0445580aa019c2908263154a1bc41df8dfd21420a7a213c9b904bf015c3b641e7827222120edc36513a507063eb878b0a91015603380170f8e2c6402a81e703b608842bd84a713ca22641f58d711fd207020edc1e700aa1f1c58c80172912076c3ac825f13ca15c41f5876484bf1ea43e3865f11de27cc1f18709113619d41e388c5084e234422a41e78f8e2c6403387370ad208842bd825f006e16844f281ef03ce14b22bdc221113914b62b487c71632019c39b8017044214b43ac84cf1bd2138c1f488991f6d15a63e394890e6e15dc8298909118e1a3c6f486fd121e1ffc58c801713ce02442b486610eb115a6267939f0eb5148610d825a80ab1f1c58c8067002e0154110857d0a4227942c583eb11323ee2290c0670f8e2c6402a822103de0c2e44c825f12fe227202ac521291217fc2be80550f8e052458c8067002e1bdc17d86050ef21dcc6f484e10e5a0fa4a2789f280ab15f4a4485ff1b3614843e381491632019c00b875927e6242448788c711ae1ffc185833d0d1e0f8c2bd80551bd227cc11a86fd0b96172426a940c8a431f1c58c8067002e1cdc1808521044214b43ac858d0b6e133c7e68fe909c514b63e38b1905f6096a290c067002e199c3e3873729120c049468909118e17fc93f8de90b1a243c3ff8b190242106c7e1840d0a421d6417d81c703be58a47a945218bfe133c3108fcd0eb60f8c16982632632146a04dc5cb0f7e026a1a4c41f08c621ca185c21d154d0bbea238bd280cf019c3d1931305dd061e06588752c49019e03387c71632) (ReplayFast.packedGroup 6 0xa863d080eb21e21db206ac005001a1e84103800f06ba07e414b8275002e1e8410382972776242446f88c7052e005c3b68093005e03544d1844f272a4614a9c82691f021c14b138bb084eb005c1ae93bb1212237c463800d000a003c5fc870b14de1eac2d58bdb0066024c5da802f04ea180413483e30d9e47d422789a284bf00bc30080d504d2550c4d1420783464d5c1ce89490b96025439682f9019507e6846816989120bc4430400da28e00143fa857d001a26e400294db06ba00340078017072a2c1c51287a724ee24244638365188205a45ef81f9111a081c12f83eb0c4d097e5ef87c7002e088412c858f04be42841f58e8883f3005c0fc820797be49dc48483eb054107e600b962718022a7c0178461014105a6007801706ba00341ca87a7000a0d946209277120e229c7f28a250b4205a427d840f255622340fc839524ee241c7f2890911be289453b89b116ea14dca3b802f0912210404241f9802e49dc48488c70f4e0884b13825917ce097c8508a9f24e600ba0b4c5a1072a2f742d890a5070651dc2268ac714ee1f0c110962302aa5564ac5813c801b00143fa800c81ef0d741b28ad0801b15f4006409784424fb2006c4f5000a003c00b800d2a3e1e9c93b8909118e025c3b68033100a08d41ad951705d21ecc5794097802e0034a8f9277121213d400780f708ae0ba404b40f7800a0034a8f84f5001e005c3e3843f038a2a7c11a842708c21bbc8e2858d2abe55bc6e4409786ca167a006c005001e005c04b800d006603dc93b8909118e20140b4835d06d505a600b92771212237c27a82e9005e03549a1844f10424614a9c962704d21c145d840f7801a0d740b440339b1203aa006c09709ea1e84002800f002e536c1f287c5084e22342ea8033087e00341ae802f153e2db2006c43f24ee242423684f505d200bc54f88df232613d41748bb1135a0032019c00f0e160014a6d800f0f4213d404b83e5084e1f142ea888d282611b400b835d137626dc5da8c05005e09a400688f31212272c110962704b230848508ff7099e1c5c7c5875b006639ea006c2690c02231c43488df0c464a1430186cb230a081c0fc83e3089e12a442491f51cf242f4228811b216a05740c1889504ee0dc407b800c87cb001404b800f002e0f9493b89071fca10e41ae8b6316ca15048528701070651dc5b694ed153e2da4341802e88731e9c27a94130f42005c3e3861d0b1a52ac46183e30436112c13a8e5f1b3d0f960078017140e242438588c709ea005c17484f528261e8400b87c70b1a52ac46183e308961c8a04bc76d002e0f9493b89071fca242446f8869118e1e9c007800502ca536c27a845705d210e42298097093209d40178b7511da09a48c2847517a6589c5eb44998236047c69f8665116a11a485e817f0789025e0b2801701aa47d401783e3012e34fc310815d116a1e041b68383077a074c0bc90f9043a096222bc35d16ca168c5af443987ca003c00294db002e05943d387c71172047c21c44539752168c5d2443989ea1f1c30e858d2956100444f83e32192176c13a80c9098610d613f870e87cb0d744c0406d88c2409c93982cb002a01b21adc43506b60dae52585a516c90c0623082ca82d35244602413181de032c26c830e800b451c0b4800504e204c214bc7c5094e4904091832502720d341108e0084e31f1c2b68b190b5616a46f489e50afe129c9208e010242048c42a95e882630d8c3e380050ada05a458c800f002e18742d585a91bd227943d084f5003a15f413887c713e613d44298b190f92242448788c711be235c1748bbb012608d4a8a89ed29120d444758758812713d430e8805238a478404987252b5617ac2f7931901b50076b5087bf0b96143c4158485103a4d5431f91690e4e114c9f64005803a279400281690f8e169c6f489bf046a0a5c09889f2852f4aac4df85c70872291c126c09b0e7904c63d393c0803b00141808168800b0d8c0b487c7000a282c4f287c70b4e37a42ae800f10a6005c4f98271124e242400e845711be1f1c2ae800f10a6005c5d18131046a09d4300826907c61b3c126844f0a4a1d62098c8a1118e1f1c2ae800f1632005c230829701431f0c3088975059500762838130800b15f4282800f06c6214c0b881690bba005c3e3801d1bc202846f4835d17762e8c3d591a91212231c46f800507c902862e587bf103a0de438087590c9a1dec028401d801e1f1c0508de906d622a400e436b86c6003c4298017124e24241b58ba30f8e02846f488df118e09c44f987a10a0a05c40b485dd163213d4a09849907cb08d413a860104d20f9436785ad0d95126611880170dde0e5c2808461238a47841c18643131a56acae9834709b634ca1b5c8c70f8e2c6400b820505d221ac3c8879909f2522411095a281431f1c4f9801701424b249b0828b8706265a050c017001e0d8c4298927121213d417488df04e22e8c050823504ea180413484750d9d02861b18017001e214c493890909ea0ba45d181690462243c3ff8869118e09c43d087c71632003c00b83e9014249fc34785fd0f0252243e182210e3e012c3ac834709960e0c3ad828b06d50ba646382e92902387222bc01d112e4b22180d241023600ae1d984a70cca00ac68240059bc2003c00b80050dde1724a4484dd1b4e41520e7c09b10dd05a63e3873702ae)) (q (ReplayFast.packedGroup 6 0x1415b82c302c6180440e84790e4e1d4223cc66b0442172c8a384f5103a1a1c9aa87012b5619349f68de91bba0dd2161c2210f7e1c8437387310de24054558854e818b00148a3846f021e27cc06283cb058611d48a381630e2217fc3d783e90f4213d423c931309f111e613486cb275a23841c28bc7063250b223ac005228e058c4f9873f000a451c0ab875107961c44237810f0c3a13d423a8de92d421ae420e87b688eb1c442ff864c8587451c00287a10232397c3a84119a28e27cc38485ff02320a8e3268de8823313d44f991c50b5e10341e640c5818a1ab411087c309ea0b446da82c30b69031600291470232058c30089f30ea21c143268de9228e27cc00281630ea21c1430087c312ea088423787af07d213d4b5082d107063634ad28db5023a4eb406282c3123a09a446f84f90d921bf4151844f1036254cafc42d1aab20d1cad58a230b31046611087c30c2259ac3cc87a1023203142e18db51236166208cc61104421f0c02583472b020eb48dc88e70e1e0b42087c005228e133408c810e87d31954616412f87d204bc347446f97ee0d5463e445788ba217a08cc005228e143c2d1843f1bd1043e3d08005228e046408743cb8796326a08cc50f0b4616946f481970ad9043e087811909e61e8400291470a1e18742d185a51bd215b4a0985070eba173c70c87bb0a7a4f343a08d9e87970d5460a41578ea211d433d9030821f00148a387510232143c30e8c1b0d7208642c684cf1f9a3c1c271810f0f7e25d40ab81ef8242216c1fb811f0a35043eada84f5238a043a08cc005228e13340f78119000a451c28786ad079503a611086ad0ce21ed494887270e5e224c237877701d2115a1e5c22109e6451c2d185a51bd215b4a09889c82331e840f78005228e143c3a88691099e11e41909667023227cc0b183cb07d237a42d288250ad911e623c81ee8a1f1944644447989e61e848a380050a0e112c23c8c0328fe168c6f4941316d511e6279847906aa32249bb85a316d637a2283c005228e1d4434889f30a0e300c4c28bc7099e168c0e483851bd2015c5b78fe110fa46ba283c691228e00141aa8c8926ee133c2d18de900ae109c5bf86e902c511e61aa8c8926ee168ca098de883df07bc0029147099907be23c858d0d5a07bc3e1897504422a8c2648513012e568c01683cf13a913e65b7835516fd1376a638c6e88f3451c0028479099b561c1aa9699180511e68a380050b1a306c3e18975044213244198515012e11e40914097864a03e404b44799186211c6f484e305423f2cab784791d1d1326009831d0f32568a25aca13246a4962069c20501a512a646288c71fca23cc1d84475983e19ec60a446d978e308c2298c14889b11344664331918e228431383310a110a0692494e2845f0854016822f08260a021cbc4ab1535030e4d58a3319920e5c06144578d5a28ba0c2c7c304420612229c44711ae232449088f5076110e621c88ba88a349cc0fa88ad204d0cbe19e88c711e623147f2832f18e60ec468b432f867a233445288c511a217fc27785590f62111c3fc8509065e3012226c8a50a110ec638483b0887333c405843b187624e9a204c6790fa608621f2c4cf0b62590a1cbca25040a2e0c5888b8c86e3133c538436b8dea135c1ad957710010d6e37a84d70196102435b435189ea47d44d380b32c665074a4242f98e7e138c10c86b908623f44150cfd90992350214bc601040a13d49a1864f089e0c641348625277906ce8e2821f010a47844cd81b30e3109d6ad48d5c83231f0c3d084f520ae1bfc308879b064258d480a86d2816713d46ab409d8dde47142308904801f35142d18cdc800b18743e3800f000a01dc008802100e602bc05d819104ea02748a38b19247604a405992370eda48cc91c80011d960c3c3fe40b3813a00140088021016509d61b2894a8323001405d87c7228e052413a92370eda48e404e924503221efc0d1839d250605544584191813a09d4002914700f2457c07ac8270f8e052491b8075195602e403c8021002e04f42ce95f9032216bc1c1891906ba03d213ac005228e0084008809d016704a4a5489b8813b48d4002409385a60a4a002d1470afa0012006c4af0f8a16f4ae184fb0e2a17d475a92e722d2438c10e935c800b005c04e8005001a4a84a8f92771212231c3d38093001e081c30e876d2be61f1c2d48a552a2a189c311823507c617f405986ef198601b204ec27501260034002800f002e4a8404e84fb06ba2ebc52e82c524ee26fc1c98909005e20c446f82a0813b001400692a104ea024c007835d14ba0a5ca3c809d18950a5e162801725424eec48488df14ba2ebc4188297054200ba162ca4b0b522d82150ca5d04d223b4a8288350e0209ea14bd2a1002e1f1c05983970dde118405083830db6574c3ca95ab23c109d60498005001a1f1c12fd08d095e471c24482f10736032c07bc92d09f6162a049c00d000a024c2ab800f01ab12bc15087a110925994904876c8127003c06a8005001a081c3b6835d06ca03dc00b92a10f0600cca8f93bb15d2242446388df0126097a103c017211a471c3fa838307320e6ca8f81312a66246206ac005001a1e84103835d06ca0ebc007801703f20a5c9dd8909121e241c46388d70ffe3f9413a87a7054203544bd8979058a2d8c049802f156e27b45b6835116d1) (q (ReplayFast.packedGroup 6 0x451c40e87010b8217fc2e480b7016a19341a28355069a21bc262809b026a0fac5e5434d890a29721a2c81d0e0217042e480b7016a0d3443784c501360d1409a434d890a28420e7c15701c617048a3801d02ae4b6435780e304c207ac2e480b7016a19e480485570b4e16a42368081039e299a071c34d003a055c96c90090b0e0ae43578bf30f7225d430e86790aae24cc8a380e306ee0f8c1088a7506aa51521bbc675119a223c1bb83cd0962558c1aa8c72879b31541aa8bce86ef168c0b68c5306aa2f321a6c61d02ae007496c86af228e043c071d2d92012161c27a86af17e61ee44ba8933228e038c8f083b507ee0fbcad5848310aa0d340b3825506ed0ae60ab801d25b21abc33c90090aae1ee4499879d228e0e8c2ff83c70f620ae4130824f099a141a071c21101c50ae68a3801d1266055c804855725b219e43dc89750d5e2fcc1d182b90b0d0f1e5fa835518f50cf662e835517ad0ae61d285a5062e08441f1816d057228aa18bca6b06aa2a0a0b6c40d0f6219d446288cd114e223c7eb84490bbe051c29740e382da409c93980e3200908468fa811f023608445a342b980ae1f9a0abc01d1266055c926851d228e0c5c3e78409079a0abe1f58691055e17fc19e88c51fca23442d082730f5a1c241e384a9274e340c32384c709a227344e481a505724552204c1eb0662093c2ff87090c9a10f41aa8bdf08122f2a21ec7090bfe19346328c510813133c5429642862f4d6400e424f98da0d545f34157803a1ee4499879d228e25d40ab840920861f349ac85570cf211e428b824f062e10f42358bba887b10f446288d1088d0c5e2d38355062e43c46294317822a155c290424f8bfe141430e852517f20fac27787b1067a169c466907917b6118444783170dde093a292c355022a31fc290c3eb0a3713bc226833c8a2f17fc18584cd17ea1eb4283c5a717ae1bbc27783eb0bfe141430e867520f2233418b8461111e093eaa6824e899b0d5408a8c7b07d613bc405850888f3155c282879d0c3a11b42d48a5f14ce528c41284610c2e0b2c2c1879508eb17ac8e2446d86aa045463b84ef07d61424a5188a316fa232c70e446b895210f61f5833c8813055c00e893326b20cbe28291470c3a161c20482af079a168419743cd8b420e966008355190d0e8e64c835518250cbe1f5832e855f168406e4157803a1ee449991470452055c82187cd26b2161433c81eb06621eb41d189c71772270c6368c630e12103422382b7079a235c46482050b66248447a93a70eaa0abc3ab43a386aa2f9c2298bdc86f35444632433198e20d545f54157803a4d64499815702c10c2e6108355194d0a8e33f835517da114c6004273980a0d546454161a28e18742c3840902c107ae634835517c505860b081eb18da318c63883e518c907ae1aa8be717ba114c1ca416194ee0d546344157803a4d6449987b9228e18740748119821e19fc08c85a30d1e231c479815719160d3c643415782ae12a4a89415786aa260208cc11918aa317463083e518a5046633f835513022f5c2298bcc821f03742d1808081d313d40d991c523c21e5c4cd95ab200a0d2c392904881bb320c1aa8bfc81032f4c1aa8c588057305c1aa8c9c803b451c002810f003a1374015808101ba058c7618701228e00148af844f07d649bc33f8691079603a43a840dd81ba1372040c02b000a451c00e84dd021e27cc08c816301020f2c388915f089e19fc1f5926e810300148a38119021e007426e802b02ae088435685170ce2570c8af85bd08d6517c0408604823300148a3810f003a1374015811902af451c4f980050ea2055c0b18705000a451c0b187510c02457c22786c9239223820abd14701bb26fc1e9402b803a043c5058005228e03741e5846f003a13744f9802b02c604763d8867f250e1e944f6402b800a043c8a3801d09ba00ac08cc61d0dd6451c2d385a91bd215b40f584db08c2409c280843c81bb00ac5a8802b021e1ab40c282210f86028406e87290e5604641d1832128c6138418395a32b5618144b88ab509410466ac09143040636d206ec7c312ae19bc3c295ab156900ae00e810f0056282c00291470ea2055c4f983cb09ba11bc277848107d6111c236833111a500ae00291470ea2007408787c3044200ac0b18005228e1374237858b272223147f2816113e61ebc06e811c8057007401586110f860884002914709ba0c8448195a3002600a430e84810b16100c6b740dd8706028665482d0805718440029147003a137408785a71bd216a43778461043e15b432d80a10e6620f407d9166803b043c00e83b30f42397c087801d11de0f8c8a3865f13e615fc002875100560f2c0ab85ff0f5a1c2419e88c51fca23449d38d032636363c1c185af01b900ae00e810f2482025c015401d803a378400e8005228e27cc15181190db209ca15bc67f153909ce8a38163079611bc38887af228e09cc2d787dd123e23246e04119803a451c4f982a3000a11bc23a8005228e1d4408c83ca854700148a3846f0f5e0c843e18221126e518cb358383074a01343ca86110a32058c1f180c50ea21ab418540c58e0a1f7c348954e803b00148a3810f0c3a031415b83cb054611e42e587bf0f4213d41bc801d104511e61cf87f08547451c00282a30db21d42151c5ff228e13d440e88290e020a8a15bc7a1228e) (ReplayFast.packedGroup 6 0x118400a808d059649cc24a87950a6e221c01f4037803a00e441680051b1200da021c5430f4213d48e291e1013a1fec2f695ab0f1e574c6f68522806f1e8401b8e5f0c3a0d8402186b90c1e098c80583c4806f451c30e81f909ea0aa41b080430f42397c47c86b90c1e139c13183bf078a281401b83910bda269a01cc005003a010c1d791470452035c49992e129461f3c33c803908e22a34085c64b062a515ca2a82410e12234c479844718121d5201cc7cf0f7225d4a51861d151a00e406ed4db091a05944f885db098608440648435080100e64998a8d25c21f3c3dc811f23ea047c2448679228e0f8c0c6803902ba56ac49781cd01ba087412980cb077e0e0c19c94db08ce39e44c485af0bfa188446288cd1fca219c447810b186e1f84681877d0f5e0db461d410b9456428c16b40dd824a096206bc0430f42187406b80dd21e251ea06ec7a11cbe1f14279811d01ba504c6cf821d00ae13cca0986ef0f42397c3e2816100520c9409c820d2ad6046c0858d7923da155413f859322061b920b0c809237e085206ec00f016e30e42078d3f0e1222d406e411d8646086c90d81f681bb138c15086b904323f441f8874681af035c6c4947a81af010c30e80dd01ad043e9c0834a81bb16340f789750c321e440d940d78f42397c05240c5897e176a05bcd410b463362052c6b90432163460d84e305423f32021d1470c3a1f0c11086112cd60c8c02180a50afe4904257819d0b8902963d0861d21e2150c11087c30c221e84250818503f20642021c2210f861844b358799127e4d6405280b70f42010c32183f728260af2021c6110826117c02140b7a6b251ec2078d3f116a02c624483bf0732107a052c2210f861844b3583230f321e8425091470b1a132428985150b8a048c4388121079e227c33b955f0e66176a040c57f095e3802037c6ef0e7601168f081670da1010e1f783e0803b007402180b712664d6402285cf21320d9c70c4045803a02dc0219359249a147449991470f9e1c7427d80450d220abc19881eb00de02042678378810317fcb218a291e2d01be14d8c6a808b0e942d0824e808700743ce8933016e01bc804855725b219e4357804504c202042ff8bf30f7225d46f082c9103a1704343837b0fe21c04b069555070617c40ea80430a9a4e04a5e86df0b2e05740bf81810406083c2dc825504a601040cd83e3192218846bd88c510ce23446c7877d0f620db45b94081a28e02940f5811d0b4e4e440c48081119e0d54343837b10fe0e0c0dd8fe90ec502961e3824f07461ec420683eb0bfe1884462881d11a21c043224045803a02dc03780c512661ee4804855725b219e43578bf30b0e25d46f082c9228e13d406b85af01ba043c0528045177a10e45dd40458bfe1c0c326804518e6314c45d88f300ae0ba45bc40458e061ec421c80b1081a0adc15a89cd11a6236410481fb11e2237c45780ab0eae1c1ca5d84d105560112052c5ff25b219e4804855718f232140b685a30b4a0f8c62d80a51501043e1aa802f021e08ec5f687f729d602aa087c7030f6210e4058840d056a2ea44cc88d311b2231447888df115e4a1405581c30e0e52ec1f684d104d6011206ec4f50cf2155c08780dd0b4a133c08e860102c229fc5e08c2b00ae504c5be8f85040a540c7b2843b05263fdc0a7930282c30d543fb88bf00ae1ffc7f08b68823b00bc1aa8c96818b24cc3dc90090aae4b6433c86af17e6161c4ba9147078e0e941d185a30b4a05b42ff833d062e0f8c052c40d0f620eac96c86792012155c27a80d723ea504c2d7804d023600b422e83e10b3a1e140c1820f0926192426288d9111e22bc826406f816e00743dc89330f3a451c03790430f9a4d642ab85850cf200ae052802b018a05840c4811d18c62a242d3939118a623147f4882511b62de41258c26823b04743d687050c022ee43268447056e314446988c9040a23d40e78b76831307ac63b8bc107d6045494384ef089905866358c9718f200bc1f581150a3503161e3824f0746047464f402b98e20c2c0158525179102961aa802f014a05840628bdd17e212a494340c58f5e114c0f58a5f07d616a40628a67070a20945d64161878e093c08e83a2814b2fac185802b17f24a1c3d280b080df007403780a482331ee43ce87950f32240a052c9330b0e4abc197816080df007405b82b9036e24cc3dc8975228e1874037818902321a44052827301ba0a8c38487ad18e62ef46428447056e234c464820511ea2dec0e7c6fd0d1106de35781ce831313d43dc89751266451c30e92af10920c7408c83ef11862e5c30d8988814b169430e914712661ee44ba806f0f9a4d6433c8119014a0d540db8327026a29e42678188864f325c1f28c78836f328c63f8439005502968a3802f036e029215cd5ab187e02ca0dbc5a50f7225d449991470f9a4d6433c8119026a298411d818991ee055a052c5a50f7225d48a3861d130229bc5fc86910872055c01583b50d5e06240e7406f89ea0e942d185a5067a0c5c0f7941302ae0ed41f7806f10aa059caaa80a5036e02ca0e7c22128c64fb41a382031b8e1b120abd1f509ea504c08d802d08ba140c73c859d2abe123cada8492826b16c426787af2aa102de00e8157016e4b6435787b90f3a173c1938e19271a27e4071c9e3056102de0e7801d02ae038c13082b92012))))) (q (q (q (ReplayFast.packedGroup 6 0x5166c881471d3500ae11395a119a50036002861d228e003403a8011004200ac4da8149195627040a29237128e048c088816505ee36aa0b2c07300ee01d46d9898702e63b2c754870d06d20eec7674145800a003425a802b801a07d4732800d002207d44998165228e008c9ac802500424afc3dc90430b0a05142ab924d0f3a006401541458c3a00440128403004204a405780bb017202f49269297116601dc922826f028a04fc64941f582ca24cc0068011017202bc0f092290c3a02f403c8073004a13a40fa8403195907de1298daa83eb48d400641659266003405e80bb017202bc01280210022451c30e9359208e10644598165246e49342c28123252e100c91981450e864d5c05d80bd0e8607d43b485a919f507d675381471b4905160578011116602ec0108077248a09bc0a24165801a02ec49980bd26b205943a193571af90596006802103ea4b841ce838702c907d6006893326b201dc03c80bd01761d1c36b86e483cb1a441b841cfa28e073c232413390c621744278867053204cc80e418da8ca1f1462541678b5229b20aad62308e6151c0aa41459a26343a092c2a109c63bea061cdeb0b1e030a084c461238a166c3c887950f3256ac084834a8243012c819813c81e34e04819804a81bb063401e40db8fea25d41dd80dd0422047c4c94097934a4b840a28082812b1f0c4ba82210b1a04842648833005a025c28a405b84321ae42c68c1b1fa500de0ca8444803b0c8c13c400d803a001401b809502ce016c0064083aab6530a02dd24d01b61ee44ba893326b21e743fa861d03ca07d41c183990736049429f84d5039a186c0dd80cb03b2016c5cb875e80b7016c04180f0824b493406d904726b2049450a838113520bdc83888f9078a113c87495f883eb49343dc92e10fea4634050812504a602640e741e5a11a471c4d282f705e232dc0dd400d800a059c037825f03ca0034ae184fb072636642b081eb84424fb41ba962283cb00140b3825f00de036c0f281cd039e0e6426a80cb03b22a820f2c1d10b8654d20e7c1cd116a0efa0e6c5bf08b257e20ddc3bb2d3622d20b3c61d02ce411c2c387b9208e4d643ce84fb08fe262c0dd8a930c820e5c4eb93730ac258d4940844f101906ee23f893326b212244d281bb07060e6406584a52556113c68341bb8f3a1f5c8c683bf111a1bfa0b3ccb500e2059c17b81c682cf01c43fa8cb5228e18740dd92ab111a103c0e683bf0732566c065902f03a6021c1718167031e1ae4b168262839b103c44692ab0442073c06583990399073e8a3902f03a6021c0b3818f2c5a09620e6c88d077d070e6a285a11a1906ee03894db228e06dc0dd8d011a1a2e445f48cff19ca13ac10282b6837716846018d3d188635145cd8d15063213ac8fe41b78442027c1cd81b32c4e06220d9c221031a1f0c0628676831b1e543c295ab1aad031680a80c5149d06266c684c3097a293a04fc2210f86588c0aa8ca92b56166204ac037003a027c416809482ff451c0409241094e025c09140958c3a07e43d091470766036c2328fe909ea18740fc91470766036c23296a10fea062404a830504f61bd43a9809906b6566c10e8dfb00260f7204ac61d000a07e41d980db09ea451c23296a10fea10c40bf86b904321fd439f84f52d4202540c68099032327f412d418d89ea5a8445a81d11eaa179c0a98e20831318740fc83b301b613d48a384652d421f0c11082d102ff0e641cd88f90195036e1c8918d1895027e00e87f5006e007404f87cf0f7225d497093590c3a0ae406d84ab26e6042c29f861b007a0e6c0b2c145068d042e27a89a52826055c6ab83ef16b1036e3e787b912ea4b8433c893326b20ebc8a382290c3a036c238810b231a037c1cd8df306a1036e27a87cf12661e8430e89a50fae355c37f82f7231a0f146fe8181053d027e00e8037013e451c002861d00fe02d402b87c5000a51fc65d84f50f4251942ea8dcb0c9e081414b826923363b2c2b0813f1e1d02d627a82b90b1a164418e899b032a22cc06d407f89ea1e84a6d843f02ca1f1415f888d0f8a10fca6d817109ea1e841d782290baa02d439f843104321ae47d782631f123e9415590a100fe3a5a05ac88d0f8a13d4a09843f29b61e84110844b04b2428480588b30316063c1de80b502ce0794886822e82cb13d43d0858d183607bc225873f0862086435c8fd4813f0014a3d94db09ea1e8430e8165013e05fc11e869d05f10616a4d8d3c813f13d404f8849063a43241e7887282ff1f1420794db0f425054b1391bb28ee12241cc80cb08c6173457182b122ba186c86491f482db047c31a416589ea0ae42c694ab113e466c18e8881133622cc8ae80da806f00743fa8036808b066c2678c91099635ec5c24037803a001401b8045011a528c546812482c311d42c14125a49a1ee44999359228e187408d8381142a250452e85fb040a35d44268daf0706083c3cc82d082374934970908d09120bc412981190a9102368a3806f011a044c4df9147011a049c37780d78b16120416740c384321ae4780408d8dde42344d2902d05e222d426a845b0dc241ca037c25f0e2501168a3861d008a1e749ac8933294643c40614045996a01c449e8038807f1bbc0378045036500e6a6d86170072100c813927308a207d426f8e5f237651dc42289a52b8a20fa01cc6170dde) (ReplayFast.packedGroup 6 0x187c30e8133028a168c1aa8aff15da0794074802e828b187458d81e5162a168c0748b08826704cc1af8359177904ce5798355161d03c61af835914b500ae8a38007001a18740ed878706aa0d7c01587cf185d00ae0158007001a076c1aa87b90f9a1aac1af8af70c3a1e1c33c90430b0e2bc4072c12f087e2bb2015c0070056451c006861d03b61e1c30f835503920d7c56886910af2133c7f088fd11f621fc46091af1a760e0c2d792c9271a2ba41c2849a8057003430e802b228e1e1a015c00d228e00aa06cccbf09c500ae30e8244802b04cc1c74007a28e4b843ce8007002a00a68a283c4802b4b84003903f00561fd4014800d0c3a1e7499b80d90f9e03c40a2898b02e2005407282f504ed005600683bf02de0e641138015052e04a41244171a28a0efc19f816e828b07fc1008b0681e303643e7800d26d2267a06cd04725c2003499b903f134a4dcc30e87b90f3a161c06c905701e21dac0d780ef877e09040b740d98b0e4cdc81f861d0cf21e74077905701e21dac1df906d052e0364832814481b3360406c8ada81df161c99b81d30c3a19e43ce878705721f5c21f84f5051e1dac2ea922101b340fc6c0936915b22b7c0978ad4800f00ac3fa8029001a4b8482383af04e608941e283c1265633f41cc8745061e03bc0038c49037a051c28e81710a7214f419f8f7d04aa348411d80d9033217940f141bd8c3a1e1c0ff82012431001e1e2800d07820e6418780e101de033467e874525c2411c995861d18921af400381470a7a063c1da81bd02a632ba0decf431b7a10ac7a04007a08e4b841e2932b001a1874003892f076a1f941f58aef040a2b5a003c00d208e18743c3863b0a3a4b841e2932b26e656c41e085390a7a063c19f83b5000e178421b4007886e054c0de8df51c26387c7058de70566128c0034147845e36f40a38f04844b00ac014800d0c3a089414c406183a633f407290c700c1089697090470d7a074c4d287b90f3a1f5c37f92ab01960e6411283bf00c301841314299a08e09cc2c34297829e04fc6d44283805e0814570427f82de088c13642738c3a4b8400686bd00561f3c01493730f3a09cc082d5b1020909e64d281d301ca0502139d3730c3a4b8435e87cf0f3a0efc8368105820a09b2009d04725c21ee43ce83250bc6004a136c7f50fae042c37f402b84da09cc01542778f721e744e7834684e74b843b590c484db09cc13683590d2909b6006802b141e1874014826c84e700ac0148279001a283c30e826da5c24dcc3dc87cf0d7a00dc0fad2e126ae0e7432c808283e31ee465c901b2196039440c8a0f06960d1c81f8e04805700ac1e2403781ba194c01e402b80520034823879d266e09cc81f80370b0e07d40b7802b064607c494441f5801a32e480d8273207e411c01480370b0e07d4340883f002a089c13741f58c3a00340148273006e427c9b98cb905064cdc3ce81f5222e0ff412b8f6d04da39ba0fac12703ea000438682911db900de81f93731972003430e87b90f3a1f3c087839d073604840d7803684933b341248d9084e709cc13b800d266e09ee0b7890c84ef411c1398587001a187497086bd0f721e7432c865d0ca609da13cc00d121909de27d9671077d09ce01493730f721f3c13981a9073a0e6c06e4273801a1874014937319720a0c97086bd020a406c82393370f721e7432c865d0ca6415c37f83bf076e0e6cb38897d107e14342858040806f00dc01e426f873604ec1a3426b9eda09246e94259847e090c6ca4255902a3762014c56f0051093e82d802a821f1ee40878227035306a4041410f804e0c8c0874209861e03840c7811f0a1a112c246416f82de08220a0c3bf010633f48634029801a187482392e10f721e740148a8d09c605cc308824f0f9e095412c932b04c60f0410a826b028208bc11d414187fa095c0a0426b8c3a0ff43c387e504ae0b942678d2084c703940e98347226642da12cc611134a0f141df81d30732239ca8d80ca84ab093c0b9861100522694006825519fa431c1f381d306720f0212ac173044a093c01483c503a6107a127c79d208e05cc01487f5134a05443dc8587049e0464041844b2c8a0e6412a81d313360f14070818f023e123212ac61111ce032c25c8676849f00a40b9879d0c2226940a892e10f72003432c865d003e093c67e8529218e074c1e0818b0b2a59c2127c7b9208e161c1df82418672262211dcf3b047236f2117c14302a636a2108c04d031d082665887ed1b9905be11f822d0486377a014c1732cba1e7482381730c221ee4014823b048205cc3ce90470c22004c014823b0f9e049c0a8800d141e05bc86592e1265633f43dc861d0412084439a86570782085410191e107fa08bc5a3420984120f0211dc7b90c2200345078151208e00f42c3402982e6184482387b90f3a00a411d82418646088c455423b80521f3c093879d208e05cc308801302a2003430e92e10f720efc1cc839b205605bc10482110e66195c10a820323c2138c1fe8b47045e43ec99b823b048236ec09f827684833b4c76a84211da108ee1fe8a550daa175c34b422f8c3a0ff4020883f125d0856299910c8423184429a8676841318443ce81fb86724a220facdbb029e35ea014d04702e6161c30881510f721152009c027002600a4ab5897d0b0d05ce970800d24cd0596aad8387068d)) (q (ReplayFast.packedGroup 6 0x6406384ab025d0426084922b000d042682381090b0d04361ac8990821348d4003402b800e02bc006801100ba02f405c8073004a008403a861d129e0d544aa90470056493409e92370b0a257449581272466105c201895902ea0fac2f685268057001c0068961246a375a003d14702125a9c0a380070f72410c2c2810d026a0fac3e681090d5619e42ab924d027e495c466888f06be0d6402c802b032e1034224410d8f72001c3e68109028e410c2c2879d0312445c0974109828e001c3dc87cd208616143ce800d0c3a1af4084813507d604347f4816186be0d64aa4410d801a187c33c813f061a07fc16d92571eda231c96088f302de374432e8f6f08561d6a084c0070f72410c3e681470cf216142ab924d0f3a04243eb94a3095604bc4d281d7238e423424e839905fa4cac14e813d0a92063c276810d02c20fac28488a31196189c942849682c318741fe835920761f92097c35914b9042600387b9208618743e6800d0d7a05440a386790b0a49343ce80c70fae26940eb91c7211a0e64187813101c241cc0c5818f0372164ca04827d10f2124c00f86fe818f003430e80c70b5229541ac8a59058a042453540c7825e0d64063861d16c22e9c084ca5d05b60424149802e828f051cb53800d0f72001c92690430b0a1f340a386ab228e19e42ab8161039203941f58675119a223c452819909de1034284814f089105863dc924d208616143e686ab228e19e43ce81510312155c0b081bd0b520582084c53f021105865778b3116022b5c52085ff040a22da0a3d147000e1ee482185850f3a00340a381610392169c7f4816c82c3001c3dc90430b0a1f34926800d0c3a528c255896904ae0ff424e89a503ae423409e932b0fc9051e00387b9208618743e6800d0d7a19e42c28557249a1e740a3861f039216a42d383eb01e205b4412816102e2076c126814482e3189c46688a502e22bac574802f1fb62b420b8c171022a200a0edc1db05060d54382941112be2ba20b0c7b920861614926861108c214040b082cb044604620a3c0070f721f3433c90430b0a155c926800d0c3a05440a385a9037a26940eb91c7211a0e64995830f02620384108818f281209f443c87e2837b28e451d8a4307d60454277844d1c39051e006867915de2b5c10281bd134a075c8e3908d07324cac18780e1028d06f6580861d12d2290429f80d31666042608485eb0b05051e108814683134514846412f86b22f9a063c2012d11004e92685cb03e9001e8a38013000e003409987f52d4e0034a51879d0312031c255812f1991062600694a3037a12ac0c4812f825e0d640178bcf0c021c1432641bd96822d1459f86010e0a193402b8b208027004cb53800680271ee40099042814713d422581ee8027168c003879d001a004c0518fe9033705b41ac835f0d35028e2d187f50192028c255818986b22602051c0571655004e2d0800d0026028c0b9c1c9026b0d640de40a3801a004c30f87d90b461ee42c080a30d320d640cb813506be2eda09ac7d90c3a03a409a802e814700342d280f10b46001c3dc879d0c3a13d4051816d01d20afa0b6cb0906aa2bb2009c5a3000e0034064801302da12ac1ac8bd682db015c59340c98f3a031c2558224818f3fa44cf4013800e05cc3ec80c70b020ae4255801309c6047c0b684cf0335004e0b980070956138c3ce84f508961f6415c8013134a02cc82b800d02a24b8433c822729461ee40318891005a2e4c064837322ba21d41e084112ce20ce40c440c9805a224427a87d923ea0f0c1f183d1082a176c06484c3050e59c41df82d3045e133ca7e422f8402090c01784cf0d8d089ea5185a309562c7c09a8b24818f528c0a892e10f720e5c2c084f5057200dc00984ab018e58d46f9937881e303c451d8355147907260e48aee844b0d64a6e41e5ad4e1af20f1c6930f5a1c2424588f50eae08fc42c40e581ca2c4a0e4c355161506f61af8bb883630d7c015419982e22bc20cbc35f177505c61aa8b0c828b05141ac835f17910516aa28b1a825f0d6460040e586aa2bda015c3591781001e8a3802b000e0034099814501ca05c41af835915cd03963dc87cd0d5619e400681330f3a1f3c072835f06b22eec5e0812f222e2eda09fc35f06b22d72072c7cf0f721f343558679001a04cc0728bf3027e1cbc3dc87cd0d5619e400681c906aa2bc457b87b1025e0adc2068aed0e023d0437a93a1207a14ec3ba413f8f9e1e745868b13025e445c58440e5801a1f3c3dc87cd0d5619e48218557026604fc3e787b90f9a1aac33c800d06aa2bc40728af6827f2c6c5758b0d16261ebc2d8886b081a231446788a710ca14bc97e813f066505160068007005605140b8835f033105c609995bb06aa30ba0a2c00d000e187c099830d00561e740a292d90cf2133c0d8817105be0d4ca7e875b1ee616941f188f309c603c446381971d7a1144017417182e2187a0d8c145000e003430f8133099e4024186802b036207241aa8ad105ba3dcc4a68f3c8363003430f861d099e4b6435e86792012155c186879d15a62bac0d885d309ea112c17488bd11e61d54380881f27420e9c1d4902b0b5e032c2d285a30bd228f458481532826021c0318d7a828b001c01587b90f9e05141af8145001a066630f813302e3133c30f830d06b201645ae82db1ee658bc6e84145801a) (q (ReplayFast.packedGroup 6 0x13ec127827a808304e410a862b008221ea058c06d02a2306400a833709f901b601e8ce2808b0f040f883be807b3c9c3ce803d00da0c0c1788045111a1f5c20f86fe808b00f482385811e4e0112036d047007a1604793879d077e0e641cd80450912032c05887d725561bfa022c005111100f679387f525c21ee43ce8975189200f41298045073601b4136810b018a036a036c045073631240a887b901b901160d483c0807b31243dc897502a21fd40028f27077e0f141cd902b007a0ae4059828f021645740c0953d21f2138c022806c807b25d40ca84f520ae00f4059828f0b2e0f7c30d96391b4102a612a88150dc5028e12c824881272fec1ac8b3c80db36045ce4015a08e4b8431587b90f3a0fec28583f311fd003680d93e71a45001e39f84311f5d00168a38007001a001400a897300c70d644da40598cfa1aec7bb402b8ede1b0c7bb4015800e0034002801515fa1a6402c8015001a001c58c802b000a187403682ff234a1fd437b938f03da02640ec8c230706061c26c8063232e00bc38087291e3e3054490920e80db01640028007001a005458c802b00da2fa40498391238e059a049c005000e003457e8b6f03fe2c645d98093005e55fc14982d30466423409381131d963fbc7644093800e003458c86eb0126423417a83090381024e003800500f7059c5f4406d800a001c006801515fa2dbc0ff805900562c640518bb300da01ec049802e81471e8472f80ea80f7001c002801514da01645b7800d15fa00ac036802f2afe1804b3788c5119e236c42886cf052a113c03d807d17b21bd426d868d0d6d018e37b82ff278a12cc35f4059800e00540028c032d3200140038015180600ac2d1843f17b10056015800d000e2c64002806300b20d6418f8ae5040a02a459a8115002a02a459a8115063e2b941028679024e35a472f818d16aa028c58240a9863e19e436c818d16aa2c14051908d05ea0c2443040a395ca09a43008205149204441c78863109e2374316831b16510166031802b001a001c58c861d00b20bfc8d2938f03da02640ec8399019613648cb87290d7d0166031802b06b20162049c093211901b636c802a80b30014006800716322b941028059166a04546598015a11a075c8e382d30a96005202cc007001a001457282050f420164524818901bd016657286d9031a0162031c063001a001c00283591849018e0068007005600141ac8b430b4610fc594405996aa034c582402b801a001c58c80050c3a00ac02c896500c612bc0368be9024e044c36185731e0101b603180590056001c0068b19095e18744b2919b046e03e484d86c30295018e002800700b2003457e81092d320014003802b00b2003457e8109183e2c643fa8c2303c6305403187a10b46028c5ec4063800a001ca3f405986b200ac00680071632001430e805900c612bc524806d0b522cd2036c4af0a8601b402b861480db031c02b80a880c7003400380051686018c2d08b3480c7001c0068b190fea00ac30e80630ede001c006800516862d5c30e86c319da133c7e684e323364aac84d93e71c36054c7a94063800e00340028b4316b62d5c015861d1676158c2d8876f0d863f4c267899b200a3f3202cc007001a00140158b1915ca081402c8b35022a16845a184af024e109476b4059801a0014003802b1632187402c84af00da4904253806302461dbc3618139029501b6572861d0ede081430e86c3187a3e1a02cc007001a001457282050056001c006861d0ede18743618ced1f0d00ae00680071632001430e802b00da04d4349813f021a2fa40a386c307d601640b0908d134a03dc43a4161824e044c77792c11b45051e006800716321fd4002800700da04d40868b6f05b607fc006861d0d26308c0f18c150d863ddc1608059141e33f47ce8dda827f01b40028007026a1a4c00685570c3a1b0c0868059027e150c01786010772015c5ec413f8d262dbc0ff82db1bb608ac7bb410d86b201b6015800d000e2c64002806d166a04342d48a490b4e423459482fd05da3fac2a4410d95fa2b94102861d022a1dbc3618ed907d60ed47bd4015960a0e0c00a406d800e00340028b57163200ac30e87a10ede1b0c03687f523062d6c5aa86010e0a19347f48b2880db001c00680050afe2bf458c861d15ca081406f8a4902223b64036909b076a06742e593572506376c9e4804d0bd63292036c00d000e2c640028afd15ca081406f857f16762d6c27a82e911a6111c5a987c300da0c8435880ea81bf42340eb822b01be3d12036cb050c3a2bf4572820514920444069843b1db22d542d585fd076a01b459440df82a6376a015c0070056163a063c32101be26841c887c3244a0df2015c00d000e2c64002858d0056042408685a306b251fc0638bd8826b0d6460f410d800a003430e80070d861dbc01581090b1a13cc2d1835928fe2dbc5ec941300b207fc0318dda82130d64601402b800e16340068b19000a2d0c01585a30b4a2ca452480c7a556103c43a81c680572d5c5a184cf15fa163430e86c30ede2b941028f8309c658bc6ed81531e8a4aac9f34007a28e001c0068011004a1ee430e802b0212410c2c28403021a031c1f581352472058209ac0af0022017405d87f3062604fc91d826a818f001c08487b92086161491b8931000e04243dc90430b0a48dc0a8924d0056) (ReplayFast.packedGroup 6 0x1c2469b8d150f62300c2c68c1b00b601c465a8cef29b613bc08a8c43063224042fe86071a7a33ac228809d01fe3bca02dc6690542138c7e68fcf03d23eea01cc7ab0f523442018c03900b5003e00a800f1632001400a874b001e168c05585770b4257cc00a80dd00ce00c206ec005009d02ae5a68c251652019e1fa8af4801f133c00a800f0b4a16842d180dd0aee019c07180ab13ca00546f486f923e60fd42b6811f299a2daa055c0170156547493b91e9121e11ec3ff95ff292902ae6f483f513e615b410991e90c621aa4a4440678b4600546f4806701d2037400a807f015602c6354860905ce577a055c63d0aee005c2d084cf0e960a9423d87c91212243c46f87ff0eaa02ac38091ad01622e3ca5289f480cf03a406e8577002e168c267874b002a249c48787ff0eaa1c04a4a80eb05de47a403394a518c103ae380807f01621c72074c0dd01c700142ad40dfa9fe319a06ec015000a154c2d191a71bd1036e3428438818b083c0af409584421c8439886e70faa4a3c25f82c280cf2e041ab8b70801f1fd40074039a5060e743df86a902a9003e01c84cf0e96005402d85a50b46003ca5c80950aee019c5b88c1714de0e544c0905329b626cc27a8909176a00fc46f824b005d019e3a5927723d2243c4838a7717a61ffc7f284f50eaa47ac03340958e96016ca5c85a3099e3054611947f17b20254163888d2875003e00a835d0b4a1e7c06281c3001e2b3c27a86f928260fd4a55840510be146420780da818b16842d2874b00b61e7c04a80c5158a30e467f840f13661be48f983f5080a217c06dd59708ba10bc0c195b6818b1f1426786850f5a1c2401482c70eaa16bc1c188f311be13ec94084070b2e040422789e308fa512c08191f5018a034e0c6860b237d031609d916922ba12641de888d030902562d185a1099e13ac04a8029187201fc67f40958b6232f4672807f89ea0fd4a55405b8f861aa4304949504425724260828505e222d43a2826f0656134a01cc7f5099e00540028039181a303c00b857724ee243c8f487ff180e1d543808705005e18442d1821f17a100e601c80150b4616842d2800501660d740028cf71582109c03f4039899e1d2c00a80050b46016c0598095111200e40db40b386ba334202dc5a11836163410c86b91f9a3c1c77f95b51f86016c2f080c51ea62a1c67094db2336457405940c786ba3552062c5b1081a352a058c60b043d00f61348f9e80531c244084015802a00f409980290f9e031a014c03d002a00a496c80050ad604cc80485870b4a168c07880c523aa066a01ec015000a3c9c01e87cf00d900f60148f27000a0054022874d00824d6496c8679017e00f40588c07087200ba01ec0292012161c00280151e4e010401e85a30fce01aa01ec0051e4e00de01b804080530054014803d0f9e034609980c78b4205ca01ecc49000a0054014856b0f724d7c0028015005215ac099803d0f721e742d182b909ea26cc0d7879b10aa0c8c1f9815703350316315821280533c9c9ac8005002a01b43e78005002a00a403640bf97de0d5463a406d808228c42d095068053001400a80450e9a001400a8041008a00f43dc806d0fd600a4058c0b106aa1a1464640b186aa323463a8439191d02a664a8c0e80db001402085a301d201ae5e8835518ad01160028933090e15aa01ec015008a00f47938132808b005402285a501e10186376860b131213fc9538854808b3c9c01ec015000a00f4020cbfb06aa320201ec005002a00de2d28a650b4a0d5453e4029981e2efc6058c071756133c1c28685058d005600a92e100524d5c1ce865902c900a600a9359006e2aec00292e1208e00549ed9359207e024c0148037124626942c3879d00820f141e08cfd08660e6406580e1007a02c469085e5015203cc0dc85390f0a508201ec03d0781010600a93db207e00dc4d280050052411c2c3935901264b843dc879d00c20efc491816f007b194c0fd4037800a00549ed8889005300549ac8029157600143ce92e10cf2411c00a93db26b240fc04981510b0200a401b803d020a411c2c0903f27b61e7413f403d805226948238581002a40fc9ac879d007a33f413c85db07820e64104403da08e16043ce87b9002a184481f92e1000a19e49ed9359012603bc01bcb4f16962ce426785b10f5e168caa88b2321e22d22014d047002a05442c092e10f724d64022839b006d005600a92e10f3a00a400a8487000a00f49b48912807b411c4999337090e001404987b90f3a160401e8399018210fc27a806b02de168c591403d92660efc17a810e802b010401e92e1208e1ee43ce801500da161c06283c1078a0e6467e932b08660c3c07090f5018e13ec0c7806b2812106405f40c78f721e74068818e818b010400a806d25c2411c2c389a5007a1e7499b81d3018a33f421985f3218e0d1c29e90f50fae18bc05fc99f017e08b411c8cae818b01040e99047002a4b840368587134a1ee43ce83bf0732032c3eb84a50b9a18a407140b1847608b41218dbe802b01044d2803d208e4b842c0801519fa4cac2198279083a0f041cc830f01c2063c10885110fc5005697090470d7a16040a889a50fea0f1400a828e80834b84036803d208e1e74608804507320e6c06580c503e24cac07080b10b0e049c020892e818b00f482387b90f3a0f1499b80b10b0e)))) (q (q (ReplayFast.packedGroup 6 0x402681a30a6200f492680311c02469c037404d801a0004004803da49a12bc2bf825e801349340028ac102fe037a000c00d00120c1404c80010d66151426c84e1032100060048933000a0034aed8ac101be002449980051a3a589c6a4840d28f20034aed8ac1173e303418280990222159c01e83ff19a201f4000819d025a013420d8e8b1c9a050c6738e68807b1fd4b138305013251e4aed89331b120dac1cc81ce801300340468f270f3e00c400487f503ae42348e389a50a960b4c45a838303f2469c6b3892d0fae06ec6c587910f321bb42628eff0ece1c6c0698431095a00f2004c08d0062003479380090e264a8401380dd8b16044c240812700fd009e37c860b0db500260188f270fea01848d3800909fa10c4440815d01ba16ac5648ac514e629b40138a5681bb2f6461a8cd51716335c013c319147d002679391a709ea370c3fa83ff00c200c430586ed19d60d84953860f0132002428c851507c6155c0138ac5155a2b3c54b86850e124954ab1888b11e9009e2d58bd919aa2e2c65e840d02220372004c123009a009c00440dd80023b8c1488ed2811b003404684af03f2046c2c5408d801a00143fa80dd2536049c046935917a9037e2d48cf6811b1fd406f808d0b16120403f40df800a2aac50487f502a22a3429f841b01be16a455f8ac30e7e037c2d493b91579037e39f8cf319f63bda06ec005105a30346a88d1d158202dc3d785ab19a213d4019853f2d42311c02184170632353c662870501ba027c1c189db0fbd03766a482190d721cfc3db40d38862358c6118d291aba34346278d6104ea362c34284ef0632181c480407f88621cfc78140618f3e1f5c3768c4a807b2e846928d59189a357c206803c80871e8415e804307ee03f201fc03f15c9016e5ad83591845003e0078b4c802b108ca5d80151072434a02ac7c9121e1ffc3ed4015849652ec133838a801334cc5138008801b00348f38015000a54bc02d400d802a016c006835d1801005602a806100b600542d088e513c9018600a806100b5015602d80050ab600563fa805b00aa00548f380dc80ab016c00681c5002b00548f38054805b1bcc35990e507f20b9c0164061801a1d6202ac05b002a00348d385a31bdd005602d80e300fe589c03f805500b615dc00b8015000a034c4e580b70b1e51dc48383831fca018482840d3800a01fc00a843f018f168c059c0b317a102ae2d2808586ba299203fc05b001a021202ac05523ce01fc06e805a80ff01548f3805500b6001403f80ab0b42037a055c005122600140558888816f031c60740ab8dea0c1455784891fe646eca3b8e030b2e16641cc845902f101fe02d8055000a01fc05585a30c6502ae21f805480ff00541829479087e13d43a7858d0b3a466c8ae83c480ab003402d81c500b6005c2bb800d066a1f244838fe500fe1f0c11080850d521824a4a803106561c044a2863100a90216002892880ff003402d807f002a034c1ae89d880ff005c2bb83350f92243c46b80051aa6351c68d85a113da168c67a8d4d1b12333a02dc05b002a00346a0800523ce34ba038c7af13d2019e98089ec80b7001400a800d0b42016c8f385a30b4200540028cf7087e334202dcd51159602dc684879f13660fd403f840523ea217c22e842f030642f201cc4f50f3e1efc376860b0e4204744c492a719d60c941908855168e0f440a6402b9bd6163c26e81df0ada044c0938117037e3b12006c00d06ca003400a8109001a1a7c1148015000a133c2d0802b007201c465a956117222fa4a6d82db03fa1d6c479884b296209945f2860b010900e600a800d0b461d2c01c402b84521d2c3618b9f0d160b6c7c18433005500e6002800f00720d645ec403f86b22dba01cc22900cd003e1ac8c0c801b0054007800d16860d74579400d801e00fc39b87f50e96003c01f803900b600c400a800d002e0c44077857d0b1e1c247f380618b5e02ac526400d8e96003c01f803900b600c428e8017002a0c4400680ef29b601840748557020e34d2074c7090f4e47a49f58fe700a205dc26884c7034a27744ef838922a90186334888d0aae0efc1c193ea801b016c0188311002e37fc2ab89cb120e3f9416680311bfe155c27980170df20fd48f9800d076e57ac95591eb0ba222d40c6812d077a0a2c9a24039807e003c39b87f5001e00fc3a58061006200540748807007226e418880eb01df0d745fe40eba7de241c7f2890f0ffe005c38491e927d6340c075875709a2131c0d289ff172a27ec16a915481d74fbc4838fe5121e1ffc46b80170e124fac681815f0eae0e0c2d7820f05a655541a38aaf027903a6030803f002a034e2c686690651018601f800f00b70014a97403f801e0054287800f002a0014697805b0fea1d2c0188d370d0a2e6c6a2806100e232d427d94db188600fc2d7944b0157278c8b5403f9a6e351438487ad0e961f74014891d098a237c9ce824b007e34f2030c74b0062034c69b87090f5a2e6c601874b18860184150947b0eaa40944d988f30b5e21a446f86cd22d6555469e8469178501863e286f90cd20fd4a6680610a7a280c9404061a3e60fd43cf80611366084c22b82f280c347cc27987ad0f8a01842b093431976271422786070b5e49e202dc00f002a1d2c0028d2f006234dc3428d15081a1fd400a874b000a34bc0188d371a8a) (q (ReplayFast.packedGroup 6 0x6c00080050ab61be400687c70ada27cc3d38b19002e09c42d489e507ea0edc27a82bb2d4208d420b93b100aa0e0ca4486a908e5006e00080050ab6155c334857113c9004e1b18852800f00040068007002612bc2ab8206802700043b680050002001c8d3804e800f003400080072bb6014c0068007060a0264aed8001002e1f1c00284db0c0a151435680b7035a0dac1cc9476800f003400087c70026001c0298000800f003400087c70026469c0034013a11a05a412f4007801a001c4df95c3031a45a40f58d98800f00140008007000616a40424007800a000448b89290f8e02dc0068017076e13d406a803300865a842ab9277121e235c003809f07060e641cd8919019616bc94f400786ba13c4603400386ba2f82000c00d0006001c0008b1904c205cc00985a70035000e0038001001a000c9268b188007001c0018001163205143dc87cd090e19e4353861f0016007c01484cb234e006e0b6835f003500a638487ad20461d541c188f501422324062401f83320d640cb401b82da0d645db400b83620392003c001001a001c0eb908d238e26941cc81310bee16f4000800d000e42344d291c7073204c43fa801f0006016c0eb85f70b5e471c1cc8383211a0b4c4d284af0f3e479c2c5830f045603843eb818f0316084487a86ed0a22164c00d800b0dba33a41a18134801727c43608428800f1fd40068003000e1e0c00f8028800f001c0019445001a000c000801f0016018400386090f861e7c0ad803f141e33f461980590dda012c03285f7097613d4351898880cb076406090c7068d01665078989254e110431c403f8002007c0058003000e056c1ff83c5001a026400180610002007c01f86090f861e7c0ec8065233a1bb402581f31b01001e00680070102007c0018029a34e1c4a003c001003e001c005ccb306b201ea003c0030f3e488c003800d0002007c00183c107320e6c36081b507fe2cdc09a869f078a33f40988f9d083a20dc21480cf0742053c0bd400780061e7c911800d03b2000c030801f000200fc005813505b600a428f81350f3e1b0434f87d70dda001a014c1d9026a1e7c03286c1036a1a7c1df8cfd20061f5c20e86ed086230cc3e0400b95fa2924088927d16ae2d4c03286c100161a140da880f08520e84216401f801a000c3cf80010f72493497093db003e075c84691c7134a4cac1cc87d7001604c4314862f00961f8a00fc013001a20b4000812f105a25a2009d1a7000700040068005000649340074003800600040148005001e0034002879d02a220b481f801300b2075c84691c718660e643eb85f7061e1bfc07095cf031606e4a04859310f2007a02cc03110ee0d643524013a07e0034416879d0026075c84691c7134a2a3467e8399196e0c3c41d886f010e164cae7827d0925004e0068005105a00c4009903f25c21e7494d812710ee01641e283c126564584070892f06b256ac19f815914c901660a881d103b24cdc0a0851f0145000e00080290fea000a014c0050ad5000e0008003000a0164007800d000a1e743dc92e102a200a486286eb0ed6423404c83c5077e048499b825120da360202cc0010006001437a9369181a2e7c68e8b4d0d7e35240e581fd0ee2079a018cb2f06b22f82014cadd06b22d9a001c0050d7a4b8435e8c0d173e2d343b78d491aaa35440fe82db0e1201641058f888003000401880e7000600340188f27000200a432f84dd00df469c1e940298062479c00680311e4e000400187c50ea20f2c4f987ad00de37a426580290b5e01c42d384dc80e315fc47784f311c649c2037c751079627cc38487ad09f21e7c01c84dd0b5215b48ff89bf2b8613ec1f485d50e7e058c0ae860704d20dbc4368bc7065a3daa01cc57f0159009e3df85cb13ee1cbc065889309c21512001c03123ce00c400080e70005002e4f8800b07b2106a001c003001a00c479380010ea2009c01c8a0b184500e60188f2700022f1c23783cb0f6213e400184dd0e12059c01c94b9050100e61c1838525920fa2013c00d00623c9c0018a0b000200c4793800313e611bc3a884dd07961c242c58481081a0f4c37c8039022a009a01cc00b1dfe54f424840278df23f14779873f0c16118404e83c901fe12da001c03123ce000401880e7001a00c4001802700720e7a013c00d00621efc8d3825c80070034416800108de27cc3a884f90796362c38486850006538c14088f507060e1446483e902be0c84107837c80070004006882d079600c43a8868513e61c242378d8b004e013462f84cb069e00a416388f509ea08c42d78383119255540af813d000501361fa821323a9009e1e587510d0a362c4f9856d0b5637a40138ca113da01c446985af11be53cc73c4031800200340028031249a3034926807c80630014000804d006201bc2a9407d800a505a037c005001a1e743dc893320861f349ac874d017e25d401e867909de01f40548de10b4e170440e86870e020e0c0378bbf16ce02345e8406f903a1c04002835500dd02360d0809b2a6101be6468c570f621034037407d89de00143a687af0b4e01f45df8b67180e1c241408383070a4b245d5407d800a0d543d78c8d18ae1034384806f06420e32037cc29063224042fe86070602323a026c0010062001401e85a928e229f201ed50718cd00c60028001001a20b42a94001801a) (ReplayFast.packedGroup 6 0x24c003800d0f5e16c425580130bb255445a48359005d004e5a583591815003e0018001000a00240f292e0801b2d3c1ac8c0e8013013c007400796720d645f74003800a000c4998009000e576c8f3855e800f000c49980090002198c00380050abe1fa431b40098006479c0018933000a157c004800100061bdc17d800d000d0026009800100061bdc17d8007002a017c1eb85510d66091c153860d07aa28dc01695910011005600280150026007c9cd40158026005c0008003126600143fa938f070646940d580b703ba15f4076909120c5004e00191e7004d00368d2938f155e074c1cc80cb278a1292004c777279a130c1ed400380025a7c0008013000628d4003924d0011000e0098007000609c40068003000e004c9268de9249a1ce2006c00d0006001c009924d007215b42d484dc801b001c009924d00060026002855e8007001c009924d000200140bf800d0012000c00a85a701650056000800705ee23e404c92ab030d003600d800c8013001c0048013802a00040038013048e006c02f8017003a1cdc3ac9489046a15dc5969052803b0074014401b8df623a41bf808f08861e7c3e2821b043a00a400d828710f63112009c015000a24a4002802b0f8e031c009402b800a1f1c2af87f5016e1e9c00b802b046a1c143e380130afa133c24f402b800200143e3855f127a00143e380ab002500a63cf860b033e4eac3b040158002001c013802b002a3c9c095850e802b000400380270056017c5548033183237ac2c7801509ee071c40b80290f260bac12992bd108a438c1a340339e4e009a015c02b1e4e0dfc37d84e3054223a410d821d00664f0c045834880671bec474821d04363c9c0198deb0226163c0938efa80670dfc22182f70f8a0b6400d8dfd02060ef401d91f480570dfc04782f7038e3c9c3fa86fb00be1e7c474821b043a00ac6f581132246163c03f860b0ec2067a015c37f011e0bdc0e387c523e60b6400d8122804f0014013855f000e1f3c002806c8053024437e80fb1b722aa406c4027800a009c6e28007000a411c2c08912804f000437e82f7004e0244153402785ee0f148c6839b0dfa077404482a6800f000400382fb0052009c33181c7048d009e01480050ab6000400380270052005c17d8933000a1fd49c78099016e245c47c83830732032c2b2906309b24242013c001000e1bdc17d80270d661f2a013c029000a156c0038001000a009c11e8912804f001c000938f07320e0c8d281ab00521fd40028933002e135c8cb8701087e201c8318cf9004d00a600391e70052001c4998001000a157c17d8933000a4234a3c809911f22b040c385ab039a3342014c02923ce001a014c007126600040028d2f0b4208f467b4027800a34bc9cd87f51a61007e2d28910800f0004b4f8006801b1bec17b844306fe463447c8a4522ee067c6fe4007800e001400f855f105a00f400685a700d50036002801f001a157a00fc00700020bdc846801f006a00140008007003e0bdc84686fd00ae049c94d80d6803f0bdc8468005105a12ac504401b88860834143400780025a7c003401397f60d746974007800e000400280131836157c3fa82f7016e2abc00d801f10860e0c6e2801720c61c040d9401f89c6306c2c686b9043202947e685d91251006e00280130002157c17b81c7000d004e0008007000a003400980410b4601aa009c0050fea4b849ac80970cf20e0ca51801b1a5a34c40098d2a8037006c2d18ccf1996036c666401b9a3e346c68c80138bb20b1a006c4ab0001001e009800d000e3c9c1a04013800e000400680130b1a306c3348667002b049c0ef850f022600ac76281a7178d004e3dc86b527c61f441fa8586801b001c0028036800f001c0098c490b12049c403800d014e044c0924013800e00043fa801306fe3c9c2c685911092266c8bb4013800e00360028a8e800f001c00086fd05ee0a248ce8c49100e049c2c483af0452001494d80c31dca18ec11088431db60e6c1568217212e215c170907f019a4bc2003c0010dfa1fd486280b4800300043e3800d000a001c009855b002a197c03789e4802b00340008013000a156c2be80070f8e2c6401387590f3e172c3df80151bd237842d389e500360a9411086a9292a182404a8673009640541a3852b1cf1006e0288701103900560008013000a469c2ad40138fea001e0008005000e156c8f38001000e1d6400380010f8e2c64002855b003e039ca4480131bd227cc38487a7002e00342658051204a15c42d7807113c9004e00087c7000e27cc00b801b24ee241c7f2890f0ffe235c48488df001a007c0098b1904520ec49f58d03034a0054272401f8002001c002855b23ce000400387c7003e37a44f980170afa49dc48787ff0eb200142ad87c71632005c1a7925502fa522200fc001000a001c2ad91e70002001c3e380050ab615f458c80290b1602c4000800700261d64002855b0df21f1c4f9801724ee241c7f2890f0ffe235c48488df001a007c58c822929121c241d893eb1a0650a43ab83830b5e069426282d32592555400a939d0bf221ec11a81d508c234cc0b5402980020014003855b009a007e00080070f8e15b419d80010f8e001c4f980050ab62c6400b800d0df2006c00f87590d66136c016860512da255c85983070e0212f40659063026e0e0caea401f800e))) (q (ReplayFast.packedGroup 4 0x5ba007c94f06ba25ca006c001017a02e405780bb00124a5494b82031f65002600080750012570c00080210022003c00680071e4e000405e90ef01761d248f890ef017a02ec3a492351bd6163ca5480b9015e01cc03a81dd246624e43b48f02801b000400390ef017a02ec9ab839d28ee1d0a004c0011afe00040108011001a0024007d235025100360008021073a1ef2004c001017602f400390ef0e9247c47938009246e48d407a80dc8013004405788b3017602f405c92970b1a011a003c001000a00344e8800700120d741ac8a1f26b2258a006c3550013451c4ce4007a28e001400080bd015e01e40398025004200444ce835d06b2287c4b18933000e49343e784e913de04a42018493022a11dc4f0400780020044057800506ba287c1ac8963116624cc50e92e11432006405e80bb0172280494b87b1000e020c3c28383073a491c5108a1b00ce4e9a003c07300ee07dc1298d81130500068a3800080071e3c0d7400180060004002800725c20022003c00f00060004002800700135a7c0044007800e000c0008005105a1a9c01890c50dfa169c006400f801e5a7c000400780025a7c00380030002004c00280088027001404987cf01910036591835917a1001e00180050ad6000c002800900021fd40078003000a40fc97094a30cf2) (q (ReplayFast.packedGroup 3 0x3eac7498f4f0092102c159823903260a348414003801200040a48045001a02bc008805d017a02e405d9295000e43bc3a1879f00424a5c041811900064ebc1d69009274248d409480d10bda24ba006c001000e3c9c0a440098002001c00493db001a451c007400d8002001c87780bd017608843549495001a096c182847f0e89003611087c30d52365c96b4009a28e0004004800d001f003c1b28062801b003400080af0022002402e80bd017601d4655800721de01cc0118005090e49343a1935700261becafa4013815e02f427480bb0e8602e494a807700260c3c2dd896712de25dc4b089510e22133c7d04013861e) (ReplayFast.packedGroup 2 0x8a380090002001c0a487b926be00240008149008a001c87780bd017602e4057807300d20094010801100ee008c03a80050e86003494a805d00160c4c30f8003249a04cc0f084e9257e133c0078703005e0d642dd400f9f823e5c7d08e171e72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36750 : (runProg 6 (evenMask 217) (s36750,get4 s36750 0) p36750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h64 h76 h82 h91 h94 h100 h109 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have good : Claims4 f s36750 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,Z4600,Z879,Z879⟩,⟨(R Z1761 u100 100),Z5400,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2512 57),Z6859,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1072,Z4987,Z1072,Z1072⟩,⟨Z1951,Z5632,Z1951,Z1951⟩,⟨Z2670,Z6981,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z5105,Z1224,Z1224⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5782,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2825,Z7168,Z2825,Z2825⟩⟩,⟨⟨Z680,Z4214,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z5246,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2271,Z6723,Z2271,Z2271⟩,⟨(R u57 Z2946 57),(R Z7551 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z952 91),Z4692,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u36 Z1819 36),Z5416,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6883,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3708,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5017,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1986 7),Z5648,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u36 Z2686 36),Z7046,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z485,Z3884,Z485,Z485⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5141,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨Z2853,Z7275,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z722 7),Z4295,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5310,Z1589,Z1589⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6745,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7681,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3517,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z983,Z4911,Z983,Z983⟩,⟨(R u36 Z1836 36),Z5567,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2623,Z6900,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z3762,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5045,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z5733,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2717 u100 100),Z7075,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u12 Z551 12),Z4108,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1385 91),Z5175,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2226,Z5850,Z2226,Z2226⟩,⟨Z2873,(R Z7404 u82 82),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z771 12),Z4416,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5347,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2430 109),Z6785,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R u121 Z3058 121),Z7826,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3566,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1021 u92 92),Z4943,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u109 Z1905 109),Z5607,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2652,(R Z6932 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z3805,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,Z5069,Z1203,Z1203⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨(R Z2766 u125 125),Z7114,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z625 u45 45),Z4164,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1412 28),Z5198,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2248,Z5871,Z2248,Z2248⟩,⟨Z2908,(R Z7504 u82 82),Z2908,Z2908⟩⟩,⟨⟨(R Z809 u76 76),Z4532,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1706,Z5376,Z1706,Z1706⟩,⟨(R u46 Z2458 46),Z6810,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4650,Z884,Z884⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6865,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨Z1076,Z5002,Z1076,Z1076⟩,⟨Z1962,Z5636,Z1962,Z1962⟩,⟨(R u36 Z2674 36),Z7012,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u65 Z431 65),Z3859,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z5116,Z1228,Z1228⟩,⟨(R Z2160 u58 58),Z5786,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2830,Z7197,Z2830,Z2830⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4260,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1568,Z5265,Z1568,Z1568⟩,⟨(R Z2291 u76 76),Z6729,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 Z2951 121),(R Z7566 u82 82),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z4703,Z970,Z970⟩,⟨(R u36 Z1824 36),Z5515,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2587,(R Z6887 u82 82),Z2587,Z2587⟩⟩,⟨⟨(R u7 Z315 7),Z3718,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5022,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5652,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2696,(R Z7054 u82 82),Z2696,Z2696⟩⟩,⟨⟨(R Z490 u76 76),Z3966,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1280 121),Z5146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z5816,Z2210,Z2210⟩,⟨Z2857,Z7288,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z736 71),Z4299,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1597 91),Z5333,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6750 u82 82),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u57 Z3020 57),Z7716,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3527,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),Z4919,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1842 36),Z5576,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2637,Z6906,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z332 71),Z3778,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5052,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2041 36),Z5737,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7082 u82 82),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z555 12),Z4120,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R u91 Z1389 91) u92 92),Z5179,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2234,Z5855,Z2234,Z2234⟩,⟨Z2877,Z7463,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z777 12),Z4441,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1663 1),Z5351,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6790,Z2435,Z2435⟩,⟨(R (R Z3092 u58 58) u64 64),Z7832,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z194,Z3591,Z194,Z194⟩,⟨Z1032,Z4948,Z1032,Z1032⟩,⟨(R u109 Z1914 109),Z5612,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2658,Z6939,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),Z3822,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1207,Z5074,Z1207,Z1207⟩,⟨(R Z2081 u100 100),Z5769,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2771 u125 125),Z7146,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u109 Z635 109),Z4176,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1461,Z5203,Z1461,Z1461⟩,⟨(R u12 Z2252 12),(R Z6114 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2916,(R Z7510 u82 82),Z2916,Z2916⟩⟩,⟨⟨(R u1 Z817 1),Z4562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1724 36),Z5380,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2479 u64 64),Z6816,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),Z4666,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1803,Z5408,Z1803,Z1803⟩,⟨(R u121 Z2544 121),Z6874,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z293,Z3661,Z293,Z293⟩,⟨Z1088,Z5007,Z1088,Z1088⟩,⟨(R Z1971 u110 110),Z5640,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u36 Z2678 36),Z7029,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u12 Z452 12),Z3863,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1232,Z5121,Z1232,Z1232⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨Z2836,(R Z7204 u82 82),Z2836,Z2836⟩⟩,⟨⟨Z705,Z4276,Z705,Z705⟩,⟨(R u91 Z1580 91),Z5275,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u109 Z2334 109),(R Z6734 u82 82),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u121 Z2956 121),Z7605,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,Z4722,Z974,Z974⟩,⟨(R u36 Z1828 36),Z5537,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2607,Z6892,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z319 71),Z3742,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5713,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2703,Z7061,Z2703,Z2703⟩⟩,⟨⟨(R u12 Z497 12),Z4080,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u28 Z1302 28),Z5152,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2217,Z5842,Z2217,Z2217⟩,⟨Z2862,Z7295,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z745 71),Z4304,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1611 28),Z5337,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2407,Z6759,Z2407,Z2407⟩,⟨(R u57 Z3032 57),Z7798,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3534,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4927,Z1002,Z1002⟩,⟨(R Z1893 u45 45),Z5598,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2642,Z6912,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z337 7),Z3784,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5057,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2049 36),Z5741,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2746,(R Z7087 u82 82),Z2746,Z2746⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4136,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u91 Z1393 91),Z5184,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2239,Z5860,Z2239,Z2239⟩,⟨Z2888,Z7483,Z2888,Z2888⟩⟩,⟨⟨Z794,Z4448,Z794,Z794⟩,⟨(R u65 Z1692 65),Z5367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2440 109),(R Z6795 u82 82),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R Z3121 u92 92),Z7848,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3609,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z4972,Z1049,Z1049⟩,⟨(R u46 Z1926 46),Z5616,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2662,(R Z6953 u82 82),Z2662,Z2662⟩⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,⟨Z1213,Z5079,Z1213,Z1213⟩,⟨(R u57 Z2097 57),Z5773,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z2807 126),Z7153,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z652,Z4182,Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),Z5207,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u36 Z2256 36),Z6622,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z2925 u128 128),(R Z7516 u82 82),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z853 65),Z4571,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z5385,Z1744,Z1744⟩,⟨Z2498,Z6823,Z2498,Z2498⟩,(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),Z4676,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1814 u100 100),Z5412,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2551 121),Z6878,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,Z3670,Z297,Z297⟩,⟨(R (R Z1102 u30 30) u54 54),Z5011,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1976 u110 110),Z5644,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u36 Z2682 36),Z7038,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,⟨(R u57 Z1242 57),Z5125,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u110 110),Z5802,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2849,Z7266,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z714 7),Z4287,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1584 91),Z5295,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6741,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R u121 Z2963 121),Z7639,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),Z4904,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1832 36),Z5549,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2612 u82 82),Z6896,(R Z2612 u82 82),(R Z2612 u82 82)⟩⟩,⟨⟨(R u71 Z324 71),Z3757,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5040,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5718,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2713 u100 100),(R Z7068 u82 82),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u91 Z535 91),Z4096,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),Z5159,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,Z5846,Z2222,Z2222⟩,⟨Z2866,Z7391,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z751 71),Z4310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5342,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2426,Z6764,Z2426,Z2426⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7813,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3548,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z1017 u82 82) u92 92),Z4938,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u109 Z1899 109),Z5603,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2646,Z6924,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z343 7),Z3791,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5064,Z1193,Z1193⟩,⟨Z2064,Z5750,Z2064,Z2064⟩,⟨Z2757,(R Z7093 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4152,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5191,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u36 Z2244 36),Z5866,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7493 u82 82),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z804,Z4464,Z804,Z804⟩,⟨(R u65 Z1700 65),Z5371,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,(R Z6803 u82 82),Z2446,Z2446⟩,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3614,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,Z4982,Z1056,Z1056⟩,⟨(R u46 Z1933 46),Z5621,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2666,Z6976,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1220,Z5084,Z1220,Z1220⟩,⟨(R u121 Z2119 121),Z5778,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2815 126),Z7158,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z663,Z4189,Z663,Z663⟩,⟨Z1490,Z5238,Z1490,Z1490⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6716,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨(R Z2930 u128 128),(R Z7521 u82 82),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z871,Z4586,Z871,Z871⟩,⟨Z1757,Z5389,Z1757,Z1757⟩,⟨(R Z2505 u128 128),Z6837,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z880,Z4603,Z880,Z880⟩,⟨(R Z1762 u100 100),Z5401,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2515 57),Z6860,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z286,Z3645,Z286,Z286⟩,⟨Z1073,Z4988,Z1073,Z1073⟩,⟨Z1953,Z5633,Z1953,Z1953⟩,⟨Z2671,Z6988,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3839,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1225,Z5111,Z1225,Z1225⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5783,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2826,Z7169,Z2826,Z2826⟩⟩,⟨⟨Z683,Z4232,Z683,Z683⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨Z2274,Z6725,Z2274,Z2274⟩,⟨(R u57 Z2947 57),(R Z7559 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),Z4695,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u36 Z1821 36),Z5417,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6884,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3712,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),Z5018,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z5649,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2688,Z7048,Z2688,Z2688⟩⟩,⟨⟨(R Z487 u76 76),Z3885,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5142,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2202,Z5810,Z2202,Z2202⟩,⟨Z2854,Z7278,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z723 7),Z4296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1590 91),Z5327,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6746,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7683,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3519,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),Z4912,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1837 36),Z5570,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2632,Z6901,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z3763,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5046,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z5734,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2718 u100 100),Z7076,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4112,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u91 Z1386 91),Z5176,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2230,Z5851,Z2230,Z2230⟩,⟨Z2874,(R Z7406 u82 82),Z2874,Z2874⟩⟩,⟨⟨Z773,Z4429,Z773,Z773⟩,⟨(R (R Z1656 u94 94) u128 128),Z5348,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u109 Z2431 109),Z6786,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7828,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3568,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u92 92),Z4945,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u109 Z1908 109),Z5608,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2655,Z6933,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),Z3806,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1204,Z5070,Z1204,Z1204⟩,⟨(R Z2077 u100 100),Z5757,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2767 u125 125),Z7121,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z628,Z4168,Z628,Z628⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5199,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u12 Z2249 12),Z5872,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2910,(R Z7506 u82 82),Z2910,Z2910⟩⟩,⟨⟨(R Z810 u76 76),Z4535,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1712,Z5377,Z1712,Z1712⟩,⟨Z2459,Z6811,Z2459,Z2459⟩,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,Z4654,Z885,Z885⟩,⟨(R u36 Z1771 36),Z5405,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2538 121),Z6866,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z290,Z3654,Z290,Z290⟩,⟨Z1077,Z5003,Z1077,Z1077⟩,⟨Z1963,Z5637,Z1963,Z1963⟩,⟨Z2675,Z7018,Z2675,Z2675⟩⟩,⟨⟨Z436,Z3860,Z436,Z436⟩,⟨Z1229,Z5117,Z1229,Z1229⟩,⟨Z2164,Z5787,Z2164,Z2164⟩,⟨Z2832,Z7198,Z2832,Z2832⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4262,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1574 u27 27),Z5266,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6731,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z2952 121),Z7573,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z4704,Z971,Z971⟩,⟨(R u36 Z1825 36),Z5516,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2589,Z6888,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z316 7),Z3719,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5023,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5710,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2697,Z7055,Z2697,Z2697⟩⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,⟨Z1288,Z5147,Z1288,Z1288⟩,⟨Z2212,Z5838,Z2212,Z2212⟩,⟨Z2858,Z7292,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z739 71),Z4300,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1598 91),Z5334,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6752,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u57 Z3021 57),Z7726,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3528,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z988 28),Z4921,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1843 36),Z5580,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2638,Z6909,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z333 71),Z3780,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5054,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2042 36),Z5738,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7083 u82 82),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4124,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R u91 Z1390 91) u92 92),Z5180,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨Z2878,Z7469,Z2878,Z2878⟩⟩,⟨⟨Z782,Z4442,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5363,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z6791,Z2437,Z2437⟩,⟨(R Z3118 u128 128),Z7833,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3593,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,Z4949,Z1041,Z1041⟩,⟨Z1920,Z5613,Z1920,Z1920⟩,⟨Z2659,Z6940,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1209,Z5075,Z1209,Z1209⟩,⟨(R Z2082 u100 100),Z5770,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z2800 126),Z7147,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u109 Z641 109),Z4177,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5204,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u36 Z2253 36),Z6154,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z2917,(R Z7511 u82 82),Z2917,Z2917⟩⟩,⟨⟨(R u1 Z823 1),Z4564,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1726 36),Z5381,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2485,Z6818,Z2485,Z2485⟩,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z4668,Z940,Z940⟩,⟨Z1805,Z5409,Z1805,Z1805⟩,⟨(R u121 Z2547 121),Z6875,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3663,Z294,Z294⟩,⟨(R (R Z1098 u30 30) u54 54),Z5008,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),Z5641,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2679,Z7030,Z2679,Z2679⟩⟩,⟨⟨(R u12 Z453 12),Z3866,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1233,Z5122,Z1233,Z1233⟩,⟨(R Z2183 u110 110),Z5799,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2837,(R Z7207 u82 82),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z707 7),Z4278,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,Z5276,Z1581,Z1581⟩,⟨(R u109 Z2336 109),Z6736,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u121 Z2957 121),Z7607,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z975 28),Z4724,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1829 36),Z5538,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2608 u82 82),Z6893,(R Z2608 u82 82),(R Z2608 u82 82)⟩⟩,⟨⟨(R u71 Z320 71),Z3750,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5714,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2705,Z7062,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z500 12),Z4082,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5153,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2219,Z5843,Z2219,Z2219⟩,⟨Z2863,Z7299,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z746 71),Z4306,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u28 Z1612 28),Z5338,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2420,Z6760,Z2420,Z2420⟩,⟨(R u121 Z3045 121),Z7799,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨Z1003,Z4930,Z1003,Z1003⟩,⟨Z1894,Z5599,Z1894,Z1894⟩,⟨Z2643,(R Z6918 u82 82),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z340 7),Z3786,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z5060,Z1182,Z1182⟩,⟨Z2054,Z5744,Z2054,Z2054⟩,⟨Z2748,(R Z7088 u82 82),Z2748,Z2748⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4138,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1405 28),Z5185,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2240,Z5861,Z2240,Z2240⟩,⟨Z2897,Z7484,Z2897,Z2897⟩⟩,⟨⟨Z798,Z4451,Z798,Z798⟩,⟨(R u65 Z1694 65),Z5368,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2441 109),(R Z6798 u82 82),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7849,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3610,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z4977,Z1051,Z1051⟩,⟨Z1928,Z5618,Z1928,Z1928⟩,⟨Z2663,(R Z6954 u82 82),Z2663,Z2663⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨Z1215,Z5081,Z1215,Z1215⟩,⟨(R u121 Z2112 121),Z5774,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2809 126),Z7154,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z653,Z4184,Z653,Z653⟩,⟨Z1484,Z5226,Z1484,Z1484⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6694,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨(R Z2926 u128 128),(R Z7517 u82 82),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4574,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5386,Z1746,Z1746⟩,⟨(R (R Z2501 u110 110) u128 128),Z6824,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z945 91),Z4680,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1815 u100 100),Z5413,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2556,Z6879,Z2556,Z2556⟩⟩,⟨⟨Z298,Z3671,Z298,Z298⟩,⟨Z1106,Z5014,Z1106,Z1106⟩,⟨Z1977,Z5645,Z1977,Z1977⟩,⟨(R u36 Z2683 36),(R Z7039 u82 82),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5126,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2188 u110 110),Z5804,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2850,Z7267,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z716 7),Z4290,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1585 91),Z5296,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6742,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7641,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z979 28),Z4905,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1833 36),Z5554,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2613,Z6897,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z3758,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5041,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5722,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2714,Z7069,Z2714,Z2714⟩⟩,⟨⟨(R u91 Z538 91),Z4098,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1379 91),Z5163,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2223,Z5847,Z2223,Z2223⟩,⟨Z2868,(R Z7398 u82 82),Z2868,Z2868⟩⟩,⟨⟨Z758,Z4311,Z758,Z758⟩,⟨Z1640,Z5343,Z1640,Z1640⟩,⟨(R Z2427 u45 45),Z6767,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R u121 Z3055 121),Z7823,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨Z179,Z3550,Z179,Z179⟩,⟨(R (R Z1018 u82 82) u92 92),Z4939,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1900,Z5604,Z1900,Z1900⟩,⟨Z2647,Z6925,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z344 7),Z3800,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,Z5066,Z1195,Z1195⟩,⟨Z2070,Z5751,Z2070,Z2070⟩,⟨Z2758,Z7103,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z568 12),Z4154,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u28 Z1409 28),Z5192,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2245,Z5867,Z2245,Z2245⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7496 u82 82),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z805 u76 76),Z4516,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1701 65),Z5372,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2452,(R Z6804 u82 82),Z2452,Z2452⟩,Z3231⟩⟩,⟨⟨⟨Z247,Z3615,Z247,Z247⟩,⟨Z1058,Z4984,Z1058,Z1058⟩,⟨Z1937,Z5622,Z1937,Z1937⟩,⟨Z2667,Z6977,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z418 65),Z3831,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,Z5085,Z1221,Z1221⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5779,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 Z2816 126),Z7163,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u46 Z667 46),Z4191,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5240,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),(R Z6717 u82 82),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u57 Z2939 57),(R Z7544 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z873,Z4593,Z873,Z873⟩,⟨Z1758,Z5397,Z1758,Z1758⟩,⟨(R (R Z2506 u110 110) u128 128),Z6856,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3373,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z4610,Z882,Z882⟩,⟨Z1763,Z5402,Z1763,Z1763⟩,⟨(R u57 Z2516 57),Z6861,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z287,Z3647,Z287,Z287⟩,⟨Z1074,Z4989,Z1074,Z1074⟩,⟨Z1956,Z5634,Z1956,Z1956⟩,⟨(R u36 Z2672 36),Z6990,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1226,Z5113,Z1226,Z1226⟩,⟨Z2136,Z5784,Z2136,Z2136⟩,⟨Z2827,(R Z7188 u82 82),Z2827,Z2827⟩⟩,⟨⟨Z689,Z4235,Z689,Z689⟩,⟨Z1557,Z5261,Z1557,Z1557⟩,⟨Z2280,Z6726,Z2280,Z2280⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7560 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),Z4699,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u36 Z1822 36),Z5511,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6885,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3713,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5019,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1990 7),Z5650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2693,Z7049,Z2693,Z2693⟩⟩,⟨⟨(R Z488 u76 76),Z3886,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5144,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2204,Z5814,Z2204,Z2204⟩,⟨Z2855,Z7284,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z725 7),Z4297,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1591 91),Z5329,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6747,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3018,Z7687,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z985 28),Z4914,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1838 36),Z5571,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2634,(R Z6903 u82 82),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z330 71),Z3775,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5049,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5735,Z2030,Z2030⟩,⟨Z2719,Z7078,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z553 12),Z4114,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2232,Z5852,Z2232,Z2232⟩,⟨Z2875,(R Z7409 u82 82),Z2875,Z2875⟩⟩,⟨⟨Z774,Z4430,Z774,Z774⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5349,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2432,Z6788,Z2432,Z2432⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7829,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3570,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1023,Z4946,Z1023,Z1023⟩,⟨Z1909,Z5610,Z1909,Z1909⟩,⟨Z2656,Z6934,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z3809,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z5071,Z1205,Z1205⟩,⟨(R Z2078 u100 100),Z5759,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2769 u125 125),Z7124,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u109 Z629 109),Z4171,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5201,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u36 Z2250 36),Z6022,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z2911,(R Z7507 u82 82),Z2911,Z2911⟩⟩,⟨⟨Z811,Z4546,Z811,Z811⟩,⟨(R u36 Z1715 36),Z5378,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2463,Z6813,Z2463,Z2463⟩,(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z4655,Z887,Z887⟩,⟨(R u36 Z1773 36),Z5406,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2541 121),Z6867,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z291,Z3656,Z291,Z291⟩,⟨Z1079,Z5005,Z1079,Z1079⟩,⟨Z1966,Z5638,Z1966,Z1966⟩,⟨(R u36 Z2676 36),Z7020,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,⟨Z1230,Z5118,Z1230,Z1230⟩,⟨Z2166,Z5788,Z2166,Z2166⟩,⟨Z2833,Z7199,Z2833,Z2833⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4264,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1578 u27 27),Z5270,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6732,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u121 Z2953 121),Z7577,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z972 28),Z4707,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1826 36),Z5519,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2592,Z6889,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z317 7),Z3721,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5711,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2699,Z7056,Z2699,Z2699⟩⟩,⟨⟨(R Z492 u76 76),Z4058,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1290 28),Z5150,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2213,Z5840,Z2213,Z2213⟩,⟨Z2859,(R Z7293 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z740 71),Z4301,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1603,Z5335,Z1603,Z1603⟩,⟨(R u46 (R Z2370 u45 45) 46),Z6756,(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨(R u57 Z3029 57),Z7728,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z4924,Z989,Z989⟩,⟨(R u36 Z1844 36),Z5584,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2639,Z6910,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5055,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7084 u82 82),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4126,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5181,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2237,Z5857,Z2237,Z2237⟩,⟨Z2884,Z7480,Z2884,Z2884⟩⟩,⟨⟨Z787,Z4443,Z787,Z787⟩,⟨(R u1 Z1672 1),Z5364,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2438 109),(R Z6793 u82 82),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7844,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3594,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z4950,Z1044,Z1044⟩,⟨Z1924,Z5614,Z1924,Z1924⟩,⟨Z2660,Z6942,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z369 71),Z3824,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,Z5077,Z1210,Z1210⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R u126 Z2803 126),Z7149,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u109 Z644 109),Z4179,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5205,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,Z6162,Z2254,Z2254⟩,⟨Z2920,(R Z7514 u82 82),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z849 65),Z4566,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1728 36),Z5383,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2487,Z6820,Z2487,Z2487⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u27 27),Z4670,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,Z5410,Z1808,Z1808⟩,⟨(R u121 Z2548 121),Z6876,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,Z3665,Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),Z5009,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z5642,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u36 Z2680 36),Z7032,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u12 Z456 12),Z3868,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1234,Z5123,Z1234,Z1234⟩,⟨(R Z2185 u110 110),Z5800,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2839,Z7227,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z710 7),Z4280,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,Z5278,Z1582,Z1582⟩,⟨(R u109 Z2339 109),Z6737,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u121 Z2961 121),Z7613,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z4726,Z976,Z976⟩,⟨(R u36 Z1830 36),Z5540,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2610 u82 82),Z6894,(R Z2610 u82 82),(R Z2610 u82 82)⟩⟩,⟨⟨(R u71 Z321 71),Z3754,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5038,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5715,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2707,Z7064,Z2707,Z2707⟩⟩,⟨⟨(R Z519 u27 27),Z4084,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5155,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2220,Z5844,Z2220,Z2220⟩,⟨Z2864,Z7300,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z748 71),Z4308,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5339,Z1614,Z1614⟩,⟨(R Z2423 u45 45),Z6761,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u121 Z3046 121),Z7801,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3546,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z1006,Z4931,Z1006,Z1006⟩,⟨(R Z1895 u45 45),Z5601,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2644,Z6919,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z341 7),Z3787,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1186,Z5062,Z1186,Z1186⟩,⟨Z2058,Z5745,Z2058,Z2058⟩,⟨Z2749,(R Z7090 u82 82),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z564 12),Z4140,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5188,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,⟨(R (R Z2899 u54 54) u64 64),Z7488,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z799,Z4458,Z799,Z799⟩,⟨(R u65 Z1695 65),Z5369,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2443 109),(R Z6799 u82 82),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R u126 Z3204 126),Z7851,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3611,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,Z4980,Z1053,Z1053⟩,⟨(R u46 Z1929 46),Z5619,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2664,(R Z6955 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,Z5082,Z1217,Z1217⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5776,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z2812 126),Z7156,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z654,Z4186,Z654,Z654⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨(R u12 Z2258 12),Z6713,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z2928 u128 128),(R Z7518 u82 82),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z5387,Z1755,Z1755⟩,⟨(R (R Z2503 u110 110) u128 128),Z6826,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z948 91),Z4684,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1816 u100 100),Z5414,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2560,Z6881,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3672,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5015,Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z5646,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2684,Z7041,Z2684,Z2684⟩⟩,⟨⟨Z476,Z3882,Z476,Z476⟩,⟨(R u121 Z1268 121),Z5138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨Z2851,Z7273,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z719 7),Z4292,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1586 91),Z5300,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6743,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7642,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z4908,Z980,Z980⟩,⟨(R u36 Z1834 36),Z5556,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2619,Z6898,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z3759,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z5042,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5723,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2715 u100 100),Z7070,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z541 u76 76),Z4103,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1381 91),Z5172,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2224,Z5848,Z2224,Z2224⟩,⟨Z2869,(R Z7400 u82 82),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z765 12),Z4312,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5345,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u109 Z2428 109),(R Z6779 u82 82),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u121 Z3056 121),Z7824,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3563,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1019 u82 82),Z4941,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u109 Z1902 109),Z5605,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2649,Z6928,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z361 71),Z3801,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z5067,Z1197,Z1197⟩,⟨Z2071,Z5752,Z2071,Z2071⟩,⟨Z2761,Z7107,Z2761,Z2761⟩⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5195,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u12 Z2246 12),Z5868,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2905,(R Z7498 u82 82),Z2905,Z2905⟩⟩,⟨⟨(R Z806 u76 76),Z4525,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1703 65),Z5373,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6806,Z2454,Z2454⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨Z267,Z3617,Z267,Z267⟩,⟨Z1067,Z4985,Z1067,Z1067⟩,⟨(R u46 Z1942 46),Z5623,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2668,Z6978,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z3832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5086,Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z5780,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2818 126),Z7164,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4192,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5242,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6719,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨(R u57 Z2941 57),(R Z7547 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z875,Z4594,Z875,Z875⟩,⟨(R Z1759 u100 100),Z5398,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2507,Z6857,Z2507,Z2507⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3375,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z883,Z4614,Z883,Z883⟩,⟨(R Z1764 u100 100),Z5403,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2518 57),Z6864,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,⟨Z1075,Z4990,Z1075,Z1075⟩,⟨Z1957,Z5635,Z1957,Z1957⟩,⟨Z2673,Z6991,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z430 65),Z3858,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1227,Z5114,Z1227,Z1227⟩,⟨(R u46 Z2154 46),Z5785,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2828,Z7194,Z2828,Z2828⟩⟩,⟨⟨(R Z699 u94 94),Z4248,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1563,Z5263,Z1563,Z1563⟩,⟨(R (R Z2290 u76 76) u100 100),Z6727,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z2949 121),(R Z7562 u82 82),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,Z4702,Z966,Z966⟩,⟨(R u36 Z1823 36),Z5512,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6886,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3716,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5020,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1992 7),Z5651,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2694,Z7052,Z2694,Z2694⟩⟩,⟨⟨(R Z489 u76 76),Z3955,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1279 121),Z5145,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5815,Z2207,Z2207⟩,⟨Z2856,Z7287,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z733 71),Z4298,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1592 91),Z5330,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6749,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u57 Z3019 57),Z7708,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3525,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z4915,Z986,Z986⟩,⟨(R u36 Z1839 36),Z5575,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2635,Z6905,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z331 71),Z3776,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5050,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2036 36),Z5736,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2735,Z7081,Z2735,Z2735⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4116,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R u91 Z1388 91) u92 92),Z5178,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2233,Z5854,Z2233,Z2233⟩,⟨Z2876,Z7461,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z775 12),Z4431,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨Z2433,Z6789,Z2433,Z2433⟩,⟨Z3071,Z7830,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3589,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1027,Z4947,Z1027,Z1027⟩,⟨(R u109 Z1911 109),Z5611,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2657,Z6938,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),Z3818,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,Z5072,Z1206,Z1206⟩,⟨(R Z2079 u100 100),Z5768,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2770 u125 125),Z7145,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u109 Z632 109),Z4172,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1447,Z5202,Z1447,Z1447⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6030,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z2914,(R Z7508 u82 82),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z814 1),Z4550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1723 36),Z5379,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2472,Z6815,Z2472,Z2472⟩,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z4662,Z917,Z917⟩,⟨Z1791,Z5407,Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z6869,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,Z3658,Z292,Z292⟩,⟨Z1082,Z5006,Z1082,Z1082⟩,⟨Z1969,Z5639,Z1969,Z1969⟩,⟨Z2677,Z7027,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z444 12),Z3862,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1231,Z5120,Z1231,Z1231⟩,⟨Z2171,Z5796,Z2171,Z2171⟩,⟨Z2834,(R Z7203 u82 82),Z2834,Z2834⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4274,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1579 u27 27),Z5273,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6733,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2955 121),Z7586,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨Z973,Z4716,Z973,Z973⟩,⟨(R u36 Z1827 36),Z5535,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2598,Z6890,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z318 71),Z3722,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5028,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5712,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2701,Z7060,Z2701,Z2701⟩⟩,⟨⟨Z493,Z4060,Z493,Z493⟩,⟨(R u28 Z1291 28),Z5151,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2214,Z5841,Z2214,Z2214⟩,⟨Z2860,Z7294,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z742 71),Z4302,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z5336,Z1606,Z1606⟩,⟨Z2401,Z6757,Z2401,Z2401⟩,⟨(R u57 Z3030 57),Z7732,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),Z4926,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2640,Z6911,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z336 7),Z3783,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5056,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2047 36),Z5740,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7086 u82 82),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4128,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R u91 Z1392 91) u92 92),Z5182,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2238,Z5858,Z2238,Z2238⟩,⟨Z2885,Z7482,Z2885,Z2885⟩⟩,⟨⟨Z788,Z4446,Z788,Z788⟩,⟨(R u65 Z1689 65),Z5366,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2439 109),(R Z6794 u82 82),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7845,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3596,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z4951,Z1046,Z1046⟩,⟨Z1925,Z5615,Z1925,Z1925⟩,⟨Z2661,(R Z6951 u82 82),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z370 71),Z3825,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z5078,Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2806 126),Z7150,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z646,Z4180,Z646,Z646⟩,⟨(R (R Z1471 u30 30) u61 61),Z5206,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2255 12),Z6614,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2923,(R Z7515 u82 82),Z2923,Z2923⟩⟩,⟨⟨(R u65 Z851 65),Z4568,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5384,Z1743,Z1743⟩,⟨Z2489,Z6822,Z2489,Z2489⟩,(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),Z4675,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1813 u100 100),Z5411,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2550 121),Z6877,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,Z3666,Z296,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),Z5010,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z5643,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2681,Z7036,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1235,Z5124,Z1235,Z1235⟩,⟨Z2186,Z5801,Z2186,Z2186⟩,⟨Z2848,Z7265,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z713 7),Z4286,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1583,Z5292,Z1583,Z1583⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6740,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R u121 Z2962 121),Z7626,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,Z4730,Z977,Z977⟩,⟨(R u36 Z1831 36),Z5541,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2611 u82 82),Z6895,(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨(R u71 Z322 71),Z3756,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5039,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z5716,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2710,Z7067,Z2710,Z2710⟩⟩,⟨⟨(R u91 Z531 91),Z4094,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5158,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2221,Z5845,Z2221,Z2221⟩,⟨Z2865,Z7303,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z749 71),Z4309,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u28 Z1623 28),Z5341,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2425 u45 45),Z6762,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R u121 Z3047 121),Z7810,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3547,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1015,Z4935,Z1015,Z1015⟩,⟨(R Z1897 u45 45),Z5602,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z342 7),Z3789,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5063,Z1191,Z1191⟩,⟨Z2059,Z5748,Z2059,Z2059⟩,⟨Z2751,(R Z7091 u82 82),Z2751,Z2751⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4150,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1407 28),Z5190,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2242,Z5864,Z2242,Z2242⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7490 u82 82),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z800,Z4462,Z800,Z800⟩,⟨(R u65 Z1698 65),Z5370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,(R Z6801 u82 82),Z2444,Z2444⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3613,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z4981,Z1054,Z1054⟩,⟨Z1931,Z5620,Z1931,Z1931⟩,⟨Z2665,(R Z6957 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z401 1),Z3829,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1219,Z5083,Z1219,Z1219⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2813 126),Z7157,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z657,Z4188,Z657,Z657⟩,⟨Z1487,Z5237,Z1487,Z1487⟩,⟨(R u36 Z2259 36),Z6715,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z2929 u128 128),(R Z7520 u82 82),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z859 u82 82),Z4584,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1756,Z5388,Z1756,Z1756⟩,⟨(R (R Z2504 u110 110) u128 128),Z6828,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4688,Z950,Z950⟩,⟨Z1817,Z5415,Z1817,Z1817⟩,⟨Z2576,Z6882,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3696,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5016,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1984 7),Z5647,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u36 Z2685 36),Z7045,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨Z484,Z3883,Z484,Z484⟩,⟨(R u121 Z1270 121),Z5139,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z5806,Z2194,Z2194⟩,⟨Z2852,Z7274,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z720 7),Z4294,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,Z5301,Z1588,Z1588⟩,⟨(R (R u109 Z2347 109) u125 125),Z6744,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7672,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z981 28),Z4910,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1835 36),Z5558,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2620,Z6899,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),Z3761,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5044,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z5732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2716 u100 100),Z7074,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4106,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u91 Z1384 91),Z5174,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2225,Z5849,Z2225,Z2225⟩,⟨Z2872,(R Z7403 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z770 12),Z4403,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5346,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2429 109),Z6780,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7825,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3564,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4942,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1903,Z5606,Z1903,Z1903⟩,⟨Z2651,Z6929,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z3803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨Z2072,Z5754,Z2072,Z2072⟩,⟨Z2764,Z7113,Z2764,Z2764⟩⟩,⟨⟨(R Z621 u45 45),Z4162,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5197,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u36 Z2247 36),Z5869,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z2907,(R Z7499 u82 82),Z2907,Z2907⟩⟩,⟨⟨(R Z807 u76 76),Z4527,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1704 65),Z5375,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u46 Z2456 46),Z6807,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨Z268,Z3619,Z268,Z268⟩,⟨Z1070,Z4986,Z1070,Z1070⟩,⟨(R Z1947 u54 54),Z5624,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u36 Z2669 36),Z6980,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,Z5087,Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z5781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2821,Z7165,Z2821,Z2821⟩⟩,⟨⟨Z679,Z4201,Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),Z5245,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2269,Z6720,Z2269,Z2269⟩,⟨(R u57 Z2945 57),(R Z7550 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z877,Z4595,Z877,Z877⟩,⟨(R Z1760 u100 100),Z5399,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2509 57),Z6858,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36750 ok36750)
