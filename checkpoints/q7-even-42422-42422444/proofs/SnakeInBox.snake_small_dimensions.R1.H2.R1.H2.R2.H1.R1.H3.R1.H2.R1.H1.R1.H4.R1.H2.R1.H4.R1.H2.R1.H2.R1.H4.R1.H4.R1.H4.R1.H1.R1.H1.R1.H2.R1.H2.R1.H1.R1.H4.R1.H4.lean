import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s17322 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109959216431162) (lf 155653) (lf 155653)) (lf 16040452263) (lf 7584194605) (lf 8633977029991542095896)) (node (node (lf 1187975) (lf 7822338331533634011208) (lf 1187975) (lf 1187975)) (lf 125907840311491) (lf 3227925) (lf 981870486714056732)) (node (node (lf 101715094462613) (lf 1035953266137808996) (lf 101715094462613) (lf 101715094462613)) (lf 114362968260748) (lf 3457383) (lf 954873077803057192)) (node (node (lf 88521290481808) (lf 6493992592248802672672) (lf 88521290481808) (lf 88521290481808)) (lf 761947) (lf 119856096297018) (lf 981879284820557868))) (node (node (node (lf 10000375941) (lf 1035945568885194810) (lf 10000375941) (lf 10000375941)) (lf 12349374612) (lf 974947) (lf 1026904285978066968)) (node (node (lf 3288473613) (lf 1026930673720262728) (lf 3288473613) (lf 3288473613)) (lf 1630279) (lf 3227943) (lf 8043735265026314502172)) (node (node (lf 50031738740763) (lf 101166881923120) (lf 50031738740763) (lf 50031738740763)) (lf 62127843418129) (lf 3539315) (lf 1053967664244621352)) (node (node (lf 126455515504774) (lf 7305703377987562766374) (lf 126455515504774) (lf 126455515504774)) (lf 778321) (lf 116557293158484) (lf 116553870213174))) (node (node (node (lf 79790579942186610048679940) (lf 1026930672914726976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1564735) (lf 1007725) (lf 7379472334386467536924)) (node (node (lf 1543675923) (lf 8486529206778466173004) (lf 1543675923) (lf 1543675923)) (lf 4899528713) (lf 3440955) (lf 94561624227880)) (node (node (lf 85837127663781805736230924) (lf 1044925282630533128) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14295793812) (lf 3539325) (lf 918828887084318764)) (node (node (lf 128654538793098) (lf 1071961177267748926) (lf 128654538793098) (lf 128654538793098)) (lf 15369535652) (lf 8486204919017992585240) (lf 963886874261880886))) (node (node (node (lf 1663115) (lf 1053958868151468096) (lf 1663115) (lf 1663115)) (lf 13624713411) (lf 3547567) (lf 1026906483658768412)) (node (node (lf 47832447000599) (lf 1026937271326900308) (lf 47832447000599) (lf 47832447000599)) (lf 120410282221763) (lf 3490125) (lf 112155286781992)) (node (node (lf 10671579287) (lf 1044931880505704468) (lf 10671579287) (lf 10671579287)) (lf 991317) (lf 9329115176) (lf 900814491527741484)) (node (lf 96768634470540) (lf 59930565173291) (lf 1053925882802389016) (lf 126451891093558)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026932871938015290) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 62125695672361) (lf 1957999) (lf 7896125281440327368728)) (node (node (lf 1302667) (lf 8043735289215570313288) (lf 1302667) (lf 1302667)) (lf 112713432342661) (lf 3211543) (lf 85769423683612)) (node (node (lf 101715631349909) (lf 125352379547748) (lf 101715631349909) (lf 101715631349909)) (lf 7449747535) (lf 3441003) (lf 112157702848552)) (node (node (lf 55528088969251) (lf 891813892027105312) (lf 55528088969251) (lf 55528088969251)) (lf 761941) (lf 116557561364544) (lf 1035922479812231212))) (node (node (node (lf 13221666949) (lf 1053962166686400570) (lf 13221666949) (lf 13221666949)) (lf 1396180759362191382) (lf 958565) (lf 774704900767809564)) (node (node (lf 5435957257) (lf 1053952272021405768) (lf 5435957257) (lf 5435957257)) (lf 127007486189767) (lf 3309867) (lf 8412679153700431380508)) (node (node (lf 120407194837147) (lf 127555160940592) (lf 120407194837147) (lf 120407194837147)) (lf 114912791199888) (lf 3424633) (lf 126451891093544)) (node (node (lf 26940786647049) (lf 127555698212902) (lf 26940786647049) (lf 26940786647049)) (lf 6241787937) (lf 126452897874022) (lf 8053588022))) (node (node (node (lf 684626317392527492) (lf 954875276826345536) (lf 684626317392527492) (lf 684626317392527492)) (lf 35738356211759) (lf 14020074998952721350716) (lf 8412490002516081475612)) (node (node (lf 1220629) (lf 1035940071998275660) (lf 1220629) (lf 1220629)) (lf 110514274869385) (lf 3350935) (lf 954857684640038952)) (node (node (lf 87971467575436) (lf 936849886690279432) (lf 87971467575436) (lf 87971467575436)) (lf 5839052823) (lf 83571944390680) (lf 1053936877918699564)) (node (node (lf 26941055131661) (lf 127556637884486) (lf 26941055131661) (lf 26941055131661)) (lf 131407277777063) (lf 83570937102360) (lf 1053958868151468086))) (node (node (node (lf 81000833945388945089052676) (lf 1026938369496236096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 42336097181763) (lf 3227913) (lf 918820090991296540)) (node (node (lf 117658348609670) (lf 116556286525524) (lf 117658348609670) (lf 117658348609670)) (lf 129206509461699) (lf 3490139) (lf 125351036928040)) (node (node (lf 14966579351) (lf 6494001593950499291158) (lf 14966579351) (lf 14966579351)) (lf 991257) (lf 109960223064118) (lf 8486421102795223040044)) (node (lf 3288719403) (lf 109412288167125515646877738) (lf 963853888912834584) (lf 112155286831162)))) (node (node (node (node (lf 872488965) (lf 963886874261880890) (lf 872488965) (lf 872488965)) (lf 97318457409680) (lf 16040943847) (lf 918817894920978456)) (node (node (lf 1433735) (lf 954873079682203720) (lf 1433735) (lf 1433735)) (lf 125908377247941) (lf 3244315) (lf 8412616103305648078876)) (node (node (lf 828746454143238280) (lf 720652914045222924) (lf 828746454143238280) (lf 828746454143238280)) (lf 14027448523) (lf 3441009) (lf 1053958868151468072)) (node (node (lf 125905692565637) (lf 127555698163744) (lf 125905692565637) (lf 125905692565637)) (lf 6241820701) (lf 9329115200) (lf 94566053969964))) (node (node (node (lf 188423) (lf 125351842578490) (lf 188423) (lf 188423)) (lf 11585104751533025091610) (lf 8121147447) (lf 954848888546983964)) (node (node (lf 9731940489) (lf 8634031101774372962380) (lf 9731940489) (lf 9731940489)) (lf 8486430125394151096454) (lf 3457325) (lf 981870488190664732)) (node (node (lf 1286173) (lf 15570763893) (lf 1286173) (lf 1286173)) (lf 6107603027) (lf 3187075) (lf 94561892745260)) (node (node (lf 58827831877675) (lf 855785096081817648) (lf 58827831877675) (lf 58827831877675)) (lf 7181492323) (lf 702645108377616408) (lf 109958679560246))) (node (node (node (lf 1138699) (lf 1035940071326974016) (lf 1138699) (lf 1138699)) (lf 1441187619047702560) (lf 15973728446) (lf 774704905868115996)) (node (node (lf 10182981046451145187332) (lf 112158240014412) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 128107132035209) (lf 3473729) (lf 4295409704)) (node (node (lf 2214846487) (lf 828750301761896460) (lf 2214846487) (lf 2214846487)) (lf 14430027926) (lf 954848892238331932) (lf 918828887084367916)) (node (node (lf 90673421238059478307651620) (lf 1071971072872398928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127558852591782) (lf 774702706844860440) (lf 1026938369496236086))) (node (node (node (lf 112711552966797) (lf 1035953265466703936) (lf 112711552966797) (lf 112711552966797)) (lf 55531042086981) (lf 3260685) (lf 1026906483658801180)) (node (node (lf 1677910037) (lf 1026938370838528086) (lf 1677910037) (lf 1677910037)) (lf 8634004080183119200394) (lf 3391845) (lf 112155286831144)) (node (node (lf 4362346525) (lf 1071957876451164182) (lf 4362346525) (lf 4362346525)) (lf 104576584825608357357961242) (lf 119856096297014) (lf 7896161321232462676012)) (node (lf 11879702699) (lf 15772237994) (lf 954846689523925016) (lf 125351036977210)))) (node (node (node (node (lf 9463472261) (lf 116555749425210) (lf 9463472261) (lf 9463472261)) (lf 1515685) (lf 62129856716849) (lf 8634031073187070640152)) (node (node (lf 7600842271574581133446) (lf 963880279473832008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 8412670172896167502018) (lf 3490077) (lf 8633995046589074866204)) (node (node (lf 32437673631771) (lf 792724802137096230) (lf 32437673631771) (lf 32437673631771)) (lf 14966972619) (lf 3359091) (lf 117655797940264)) (node (node (lf 56628540153895) (lf 127555698196516) (lf 56628540153895) (lf 56628540153895)) (lf 122610245099727) (lf 109960223457352) (lf 119852807700534))) (node (node (node (lf 1237127) (lf 128650377510970) (lf 1237127) (lf 1237127)) (lf 4094124061) (lf 206716307161204) (lf 85769423487004)) (node (node (lf 10805715081) (lf 963882478497087564) (lf 10805715081) (lf 10805715081)) (lf 1646665) (lf 3424567) (lf 1035913683719208988)) (node (node (lf 15944730714125) (lf 6051252706886319079432) (lf 15944730714125) (lf 15944730714125)) (lf 5704818709) (lf 3416479) (lf 1035922479140749356)) (node (node (lf 90068884478223274941366282) (lf 1071957878195994672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 128108474179749) (lf 7822122132363240767512) (lf 981896874993221686))) (node (node (node (lf 614411) (lf 963886874261880896) (lf 614411) (lf 614411)) (lf 1597507) (lf 3260675) (lf 918820090991263772)) (node (node (lf 10537312389) (lf 963886876543598676) (lf 10537312389) (lf 10537312389)) (lf 1044949476249731208) (lf 3162439) (lf 126450682740776)) (node (node (lf 4228112407) (lf 7010456383720266088468) (lf 4228112407) (lf 4228112407)) (lf 991319) (lf 85771236081692) (lf 1053936877918748716)) (node (lf 95119232770189) (lf 15638249700) (lf 954846689523843096) (lf 1035953265466703926))) (node (node (node (lf 7527046286980775231620) (lf 126451891093568) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 112713432342723) (lf 3244303) (lf 900805692213428252)) (node (node (lf 18143619751945) (lf 1035947768579670106) (lf 18143619751945) (lf 18143619751945)) (lf 100344827939109294114947140) (lf 3539301) (lf 125351036977192)) (node (node (lf 88521223381137) (lf 855785094605422618) (lf 88521223381137) (lf 88521223381137)) (lf 14899962058) (lf 9328656442) (lf 8634031084182186917932)) (node (lf 11745452199) (lf 7315742797) (lf 83570937298968) (lf 8053588026))))) (node (node (node (node (node (lf 286725) (lf 954875276826345530) (lf 286725) (lf 286725)) (lf 1450033) (lf 7315693645) (lf 900803495874592792)) (node (node (lf 1302673) (lf 7896125307828606435400) (lf 1302673) (lf 1302673)) (lf 125908377182403) (lf 3277077) (lf 1026906483658850332)) (node (node (lf 88520954929289) (lf 1035953266674679908) (lf 88520954929289) (lf 88520954929289)) (lf 112713499443340) (lf 3539303) (lf 109959216431144)) (node (node (lf 88521156264080) (lf 6494001599448057430048) (lf 88521156264080) (lf 88521156264080)) (lf 6241869909) (lf 9329115194) (lf 8634103141776224976940))) (node (node (node (lf 11074117765) (lf 117655797940282) (lf 11074117765) (lf 11074117765)) (lf 34638307581975) (lf 1007715) (lf 1035911485232824344)) (node (node (lf 5435957261) (lf 1026930674257133640) (lf 5435957261) (lf 5435957261)) (lf 98530627489893313900199942) (lf 3457321) (lf 8412670146501176623132)) (node (node (lf 50031738707987) (lf 855780694075883568) (lf 50031738707987) (lf 50031738707987)) (lf 7583965257) (lf 3252619) (lf 125351842578472)) (node (node (lf 26940786663461) (lf 7674638259462424887334) (lf 26940786663461) (lf 26940786663461)) (lf 778273) (lf 116557293224020) (lf 125351036977206))) (node (node (node (lf 79791760533807327459983364) (lf 1035937872303685696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35738356244535) (lf 893021) (lf 7527046286976412385308)) (node (node (lf 1812111379) (lf 8634103159368411021388) (lf 1812111379) (lf 1812111379)) (lf 5436416069) (lf 3473723) (lf 94561892663336)) (node (node (lf 88521223397517) (lf 6494001586253917896712) (lf 88521223397517) (lf 88521223397517)) (lf 14295793812) (lf 3383707) (lf 954857684640153644)) (node (node (lf 1417261) (lf 936856486981271620) (lf 1417261) (lf 1417261)) (lf 13208400242012121219110) (lf 8633778871607937433624) (lf 981901273039798326))) (node (node (node (lf 1155085) (lf 116555749425216) (lf 1155085) (lf 1155085)) (lf 13624729795) (lf 3383707) (lf 85769960472604)) (node (node (lf 84022336846697872777953286) (lf 1035944470581657684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 129206375243971) (lf 3359067) (lf 116553870164008)) (node (node (lf 12819095707) (lf 855785094202769428) (lf 12819095707) (lf 12819095707)) (lf 696345) (lf 954857688062918700) (lf 7822338316140471222316)) (node (lf 95119165653132) (lf 61030076604459) (lf 83570937217048) (lf 128650914381878)))) (node (node (node (node (lf 1106053) (lf 1053954470104891450) (lf 1106053) (lf 1106053)) (lf 62126769446957) (lf 62129856929895) (lf 8043699234030272217112)) (node (node (lf 1433739) (lf 8412670170690432434248) (lf 1433739) (lf 1433739)) (lf 125908377215173) (lf 3227927) (lf 85769960554524)) (node (node (lf 101715631349897) (lf 1053968764695822438) (lf 101715631349897) (lf 101715631349897)) (lf 5302214727) (lf 3457387) (lf 112158239719464)) (node (node (lf 55528357437477) (lf 909828290536620064) (lf 55528357437477) (lf 55528357437477)) (lf 761933) (lf 117656804573248) (lf 1035922480349102124))) (node (node (node (lf 13221798021) (lf 119854284357690) (lf 13221798021) (lf 13221798021)) (lf 1515672) (lf 958549) (lf 85765799608348)) (node (node (lf 3288604689) (lf 109959216758856) (lf 3288604689) (lf 3288604689)) (lf 127008023060679) (lf 3375405) (lf 8486466129995403804700)) (node (node (lf 86871888846986) (lf 127555160989744) (lf 86871888846986) (lf 86871888846986)) (lf 114912791167120) (lf 3449251) (lf 128650377510952)) (node (node (lf 1333091880732508196) (lf 828759099868315690) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 663585) (lf 9060679792) (lf 954873077803057206))) (node (node (node (lf 7379382255801213173892) (lf 963882476215304256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819218590) (lf 1958111) (lf 8486276978811053899804)) (node (node (lf 10182728842672787832836) (lf 1035940072535146572) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 128106595147913) (lf 3375425) (lf 1053936877918584872)) (node (node (lf 86321998758028) (lf 127555697967112) (lf 86321998758028) (lf 86321998758028)) (lf 122609976533143) (lf 85771235573788) (lf 94565516656684)) (node (node (lf 59926672416811) (lf 1071965575314260038) (lf 59926672416811) (lf 59926672416811)) (lf 128108608413863) (lf 774702703086764056) (lf 116555749425206))) (node (node (node (lf 81000834017446539126980612) (lf 117655797940288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 55530505150531) (lf 3260681) (lf 954848888547131420)) (node (node (lf 1253401) (lf 8486484176279750525014) (lf 1253401) (lf 1253401)) (lf 129207314800843) (lf 3318163) (lf 128649974464552)) (node (node (lf 1318945) (lf 828759098526138390) (lf 1318945) (lf 1318945)) (lf 1794139) (lf 116557292929078) (lf 8633995055385167888428)) (node (lf 4228259887) (lf 131407411765419) (lf 83570937249816) (lf 116553870213178)))) (node (node (node (node (lf 1409359877) (lf 981901273039798330) (lf 1409359877) (lf 1409359877)) (lf 11879694508) (lf 16040943823) (lf 7896161310237346398232)) (node (node (lf 1695879) (lf 954873080219074632) (lf 1695879) (lf 1695879)) (lf 117111747289221) (lf 3277083) (lf 900805694897848348)) (node (node (lf 828750302635278472) (lf 720652914447876108) (lf 828750302635278472) (lf 828750302635278472)) (lf 14027448519) (lf 3457393) (lf 116555749425192)) (node (node (lf 15369281669) (lf 1071957877122252832) (lf 15369281669) (lf 15369281669)) (lf 6241755165) (lf 954873077803057159) (lf 4295442486))) (node (node (node (lf 319495) (lf 125352379449402) (lf 319495) (lf 319495)) (lf 11585104750433446215706) (lf 7986798679) (lf 963856087935942684)) (node (node (lf 10805715085) (lf 954875278705459276) (lf 10805715085) (lf 10805715085)) (lf 8486466154191170060422) (lf 3522861) (lf 981870488727535644)) (node (node (lf 18143888236565) (lf 15570763899) (lf 18143888236565) (lf 18143888236565)) (lf 6107619411) (lf 3219847) (lf 94562295398444)) (node (node (lf 58827831894059) (lf 891813893100847152) (lf 58827831894059) (lf 58827831894059)) (lf 13134604257418382426180) (lf 702645109048705048) (lf 109959216431158))) (node (node (node (lf 106507) (lf 1053954470104891456) (lf 106507) (lf 106507)) (lf 11806208975238779502624) (lf 3162371) (lf 85765799723036)) (node (node (lf 10537345173) (lf 8412679184486756958292) (lf 10537345173) (lf 10537345173)) (lf 1044949476249747652) (lf 3522881) (lf 112155286749224)) (node (node (lf 4228128799) (lf 7010483400919983849484) (lf 4228128799) (lf 4228128799)) (lf 122060220711062) (lf 981870490002604060) (lf 954857684640202796)) (node (node (lf 90673421238059478307651596) (lf 1044943978355015748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1071984270166769830) (lf 83567179120664) (lf 1035945568885194806))) (node (node (node (lf 6346382602072256233604) (lf 125351842578496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 55530505150469) (lf 3293453) (lf 1053928081825677340)) (node (node (lf 18143619768329) (lf 1035945570093285462) (lf 18143619768329) (lf 18143619768329)) (lf 8634058124478226456714) (lf 3424613) (lf 116553870213160)) (node (node (lf 4362346521) (lf 828750302701420570) (lf 4362346521) (lf 4362346521)) (lf 104576584825608357357895706) (lf 8053506055) (lf 8043735273822407524396)) (node (lf 11879702695) (lf 130857655943338) (lf 963853888912883736) (lf 126450682822714)))) (node (node (node (node (lf 10000343173) (lf 116556286296122) (lf 10000343173) (lf 10000343173)) (lf 1515669) (lf 1657386792662171728) (lf 954846691940007960)) (node (node (lf 1187857) (lf 8412697192288196706376) (lf 1187857) (lf 1187857)) (lf 7822338331541218279556) (lf 3522845) (lf 918820093407363100)) (node (node (lf 50029859676187) (lf 127554489851942) (lf 50029859676187) (lf 50029859676187)) (lf 1712209) (lf 3391859) (lf 1026940568519524392)) (node (node (lf 88859811084653856798556166) (lf 1044928583178731558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14967070935) (lf 954875280517398604) (lf 126450682773558))) (node (node (node (lf 1368199) (lf 128650914381882) (lf 1368199) (lf 1368199)) (lf 4362575917) (lf 1007723) (lf 85769960357916)) (node (node (lf 11879456905) (lf 8486484170782192386124) (lf 11879456905) (lf 11879456905)) (lf 4899528773) (lf 3522871) (lf 1035913684256079900)) (node (node (lf 18143888187405) (lf 6125039683181291503624) (lf 18143888187405) (lf 18143888187405)) (lf 1745092) (lf 3441021) (lf 94565516623916)) (node (node (lf 129204361732267) (lf 882809992917844030) (lf 129204361732267) (lf 129204361732267)) (lf 15571132612) (lf 7895909108658213191704) (lf 1026932871938015286))) (node (node (node (lf 1155211) (lf 981901273039798336) (lf 1155211) (lf 1155211)) (lf 4765294659) (lf 3350935) (lf 954848888547098652)) (node (node (lf 14295474325) (lf 981901275053113428) (lf 14295474325) (lf 14295474325)) (lf 1663051) (lf 3227975) (lf 7516635176)) (node (node (lf 10805829787) (lf 828750302298767380) (lf 10805829787) (lf 10805829787)) (lf 712729) (lf 109960223064104) (lf 94565516705836)) (node (lf 97318390243469) (lf 128108541542600) (lf 963853888912801816) (lf 125351842578486))) (node (node (node (lf 253969) (lf 128650377510976) (lf 253969) (lf 253969)) (lf 117111478853827) (lf 3326223) (lf 918820090991345692)) (node (node (lf 2214797321) (lf 1035947769116541018) (lf 2214797321) (lf 2214797321)) (lf 114912724082829) (lf 3359079) (lf 126450682822696)) (node (node (lf 725166411895472272) (lf 936849887898239002) (lf 725166411895472272) (lf 725166411895472272)) (lf 14899962010) (lf 109960223064122) (lf 954857686519414828)) (node (lf 12819226795) (lf 7315742765) (lf 7527172385566955733016) (lf 954873077803057210))))) (node (node (node (node (node (lf 548869) (lf 963882476215304250) (lf 548869) (lf 548869)) (lf 62126769446959) (lf 7315693613) (lf 900803496411463704)) (node (node (lf 1433745) (lf 918844283200045128) (lf 1433745) (lf 1433745)) (lf 117111747322053) (lf 3326229) (lf 1035913683047809052)) (node (node (lf 101715631349911) (lf 1053967664647323748) (lf 101715631349911) (lf 101715631349911)) (lf 114362968211596) (lf 3359083) (lf 954875276826345512)) (node (node (lf 2886000675) (lf 828759099197227040) (lf 2886000675) (lf 2886000675)) (lf 6241869901) (lf 116557292929088) (lf 1026915280557473836))) (node (node (node (lf 13221601413) (lf 1026940568519524410) (lf 13221601413) (lf 13221601413)) (lf 1396180759832092710) (lf 13651140118578578866258) (lf 1053925883742339096)) (node (node (lf 2214731785) (lf 1035937872975020104) (lf 2214731785) (lf 2214731785)) (lf 118210990497987) (lf 3195179) (lf 8634031075386093895708)) (node (node (lf 85231410240267290920763402) (lf 882802292242808880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7583965201) (lf 3375481) (lf 125352379449384)) (node (node (lf 22542605918217) (lf 1044931881713664038) (lf 22542605918217) (lf 22542605918217)) (lf 761937) (lf 117656804851798) (lf 126450682822710))) (node (node (node (lf 110511187370117) (lf 109958679560256) (lf 110511187370117) (lf 110511187370117)) (lf 35738356244527) (lf 892989) (lf 7822194192156302082076)) (node (node (lf 1812127763) (lf 1026932872743518284) (lf 1812127763) (lf 1812127763)) (lf 4899512329) (lf 3506491) (lf 94562295316520)) (node (node (lf 720662262378037388) (lf 1044926382142177288) (lf 720662262378037388) (lf 720662262378037388)) (lf 1761367) (lf 9328607239) (lf 981879282807029804)) (node (node (lf 26941055131685) (lf 1071964475802632260) (lf 26941055131685) (lf 26941055131685)) (lf 13208400238163494748198) (lf 702645112806801432) (lf 1026937269984591926))) (node (node (node (lf 42334217805837) (lf 116556286296128) (lf 42334217805837) (lf 42334217805837)) (lf 111063963566275) (lf 3178761) (lf 85766202408988)) (node (node (lf 84023517438318590189256710) (lf 1053958868554301524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 129207314784459) (lf 3391835) (lf 117653516009512)) (node (node (lf 14966579355) (lf 936849887495585812) (lf 14966579355) (lf 14966579355)) (lf 991305) (lf 94566053412871) (lf 8043699245025388494892)) (node (lf 96768634421388) (lf 109412288176133265261609034) (lf 900803493190123544) (lf 8053981238)))) (node (node (node (node (lf 1597573) (lf 112157702848570) (lf 1597573) (lf 1597573)) (lf 62126769446953) (lf 62129856929871) (lf 8412634115505134338072)) (node (node (lf 1695883) (lf 8486457146985404858440) (lf 1695883) (lf 1695883)) (lf 117111478853765) (lf 3277079) (lf 7896107269240841109532)) (node (node (lf 720660063086346376) (lf 126451891175526) (lf 720660063086346376) (lf 720660063086346376)) (lf 7449731147) (lf 3285391) (lf 963886874261880872)) (node (node (lf 11611185285) (lf 936849888300892192) (lf 11611185285) (lf 11611185285)) (lf 761885) (lf 119856096297024) (lf 1053936878321745964))) (node (node (node (lf 7231862348606289805445) (lf 119854821228602) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 34638576050203) (lf 8121147495) (lf 85766202261532)) (node (node (lf 5436088337) (lf 8043735291414593568844) (lf 5436088337) (lf 5436088337)) (lf 127008023044291) (lf 3391789) (lf 963856090218020892)) (node (node (lf 119857237680266) (lf 114361558278224) (lf 119857237680266) (lf 119857237680266)) (lf 114912656949392) (lf 3473785) (lf 128650914381864)) (node (node (lf 1333088032240467976) (lf 936849888971980842) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 6913040483) (lf 702645107438092312) (lf 963880277192015926))) (node (node (node (lf 900799099506311300) (lf 981896874993221696) (lf 900799099506311300) (lf 900799099506311300)) (lf 35738356162593) (lf 1958079) (lf 8633850931400998748188)) (node (node (lf 83418980732527781374738436) (lf 1053954470507790412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 128107132035269) (lf 3408193) (lf 94565516541992)) (node (node (lf 87971467526284) (lf 7010429357724455305228) (lf 87971467526284) (lf 87971467526284)) (lf 14899929286) (lf 85771235622940) (lf 94566053527596)) (node (node (lf 33538124898341) (lf 936859785516154954) (lf 33538124898341) (lf 33538124898341)) (lf 130857454854342) (lf 7527046284777389129752) (lf 116556286296118))) (node (node (node (lf 95118293049477) (lf 119854284357696) (lf 95118293049477) (lf 95118293049477)) (lf 55531042021443) (lf 3178765) (lf 963856087936090140)) (node (node (lf 18143619768341) (lf 981902374564741206) (lf 18143619768341) (lf 18143619768341)) (lf 129207314768067) (lf 3514795) (lf 7516667944)) (node (node (lf 35736342732825) (lf 936849887629803542) (lf 35736342732825) (lf 35736342732825)) (lf 52232909840411) (lf 116557561364534) (lf 918828889500385324)) (node (lf 3154468903) (lf 15973834954) (lf 900803493190172696) (lf 117653516058682)))) (node (node (node (node (lf 1409392645) (lf 1026937269984591930) (lf 1409392645) (lf 1409392645)) (lf 11879694480) (lf 16040943791) (lf 8412670144302153367576)) (node (node (lf 1433759) (lf 8412679177889687191624) (lf 1433759) (lf 1433759)) (lf 125907840311429) (lf 3293467) (lf 900805695434719260)) (node (node (lf 828750302635262088) (lf 792721503199559712) (lf 828750302635262088) (lf 828750302635262088)) (lf 14966989007) (lf 3482023) (lf 116556286296104)) (node (node (lf 125355869642884) (lf 1044926384021225508) (lf 125355869642884) (lf 125355869642884)) (lf 1826911) (lf 954873077803057163) (lf 116553870164022))) (node (node (node (lf 581639) (lf 126451354222650) (lf 581639) (lf 581639)) (lf 4362575931) (lf 7986798647) (lf 981870486713860124)) (node (node (lf 11879456909) (lf 954875279242330188) (lf 11879456909) (lf 11879456909)) (lf 8486466157489772093574) (lf 3359031) (lf 8634103132980131954716)) (node (node (lf 18143888236557) (lf 936859781019861066) (lf 18143888236557) (lf 18143888236557)) (lf 46734814781461) (lf 3375485) (lf 918828887084285996)) (node (node (lf 58827831861283) (lf 936849889374634032) (lf 58827831861283) (lf 58827831861283)) (lf 13134604257418382426148) (lf 7379400274593406222360) (lf 954875276826345526))) (node (node (node (lf 221195) (lf 112157702848576) (lf 221195) (lf 221195)) (lf 1441187619047604256) (lf 3195139) (lf 85766202376220)) (node (node (lf 117108525703317) (lf 8486466160781729382484) (lf 117108525703317) (lf 117108525703317)) (lf 1044945627757707400) (lf 3547567) (lf 116553870131240)) (node (node (lf 2080595991) (lf 855785093665898508) (lf 2080595991) (lf 2080595991)) (lf 712789) (lf 1053928084040663068) (lf 1026915279751872556)) (node (node (lf 90673421238059478307602444) (lf 1044949475913236548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 130857387475110) (lf 900803493190090776) (lf 117655797940278))) (node (node (node (lf 7526974222789667537028) (lf 125352379449408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 55531042021381) (lf 3162383) (lf 85769423634460)) (node (node (lf 2214797335) (lf 117655798153302) (lf 2214797335) (lf 2214797335)) (lf 8634058123378647646346) (lf 3457381) (lf 117653516058664)) (node (node (lf 87045020344130017658339344) (lf 7010483408616565243930) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104576584816600607743361050) (lf 9060679734) (lf 8412670155297269645356)) (node (lf 12819243183) (lf 7584194667) (lf 1026904284635594776) (lf 128649974513722)))) (node (node (node (node (lf 11074084997) (lf 981902372551442490) (lf 11074084997) (lf 11074084997)) (lf 1351829) (lf 1657386792662171696) (lf 963853891194765336)) (node (node (lf 1140957193) (lf 981894677446475848) (lf 1140957193) (lf 1140957193)) (lf 8412670172895966150788) (lf 3211553) (lf 918820093944234012)) (node (node (lf 32437539397651) (lf 127554489901094) (lf 32437539397651) (lf 32437539397651)) (lf 7583965263) (lf 3424627) (lf 119854284357672)) (node (node (lf 11678310534) (lf 828759099599880230) (lf 11678310534) (lf 11678310534)) (lf 122610245099679) (lf 1026937272333533268) (lf 8053538870))) (node (node (node (lf 1630343) (lf 8053981242) (lf 1630343) (lf 1630343)) (lf 4362575901) (lf 1007707) (lf 774704901707366428)) (node (node (lf 11879587985) (lf 981896876469731404) (lf 11879587985) (lf 11879587985)) (lf 5436416071) (lf 3359035) (lf 1053928082765594652)) (node (node (lf 85837127663781805736280084) (lf 6493974564656153624584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1745044) (lf 3473789) (lf 94566053494828)) (node (node (lf 95669055742090) (lf 891817192172601406) (lf 95669055742090) (lf 95669055742090)) (lf 15571132580) (lf 8043483061248158040088) (lf 112157702848566))) (node (node (node (lf 1269899) (lf 1026937269984591936) (lf 1269899) (lf 1269899)) (lf 5033746499) (lf 3449251) (lf 963856087936057372)) (node (node (lf 14295408773) (lf 8634103163766457532500) (lf 14295408773) (lf 14295408773)) (lf 58829979623499) (lf 3260743) (lf 8053506088)) (node (node (lf 10805829783) (lf 7010483405318030360596) (lf 10805829783) (lf 10805829783)) (lf 8120885321) (lf 116557292929064) (lf 94566053576748)) (node (lf 792728653582860428) (lf 15638249672) (lf 1026904284635512856) (lf 125352379449398))) (node (node (node (lf 81605370723245044590002182) (lf 128650914381888) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 125907571876035) (lf 3178773) (lf 954848888547180572)) (node (node (lf 88520954929301) (lf 1053962167626055770) (lf 88520954929301) (lf 88520954929301)) (lf 112713566560397) (lf 3408231) (lf 7516717096)) (node (node (lf 88521290514584) (lf 1071957876719599642) (lf 88521290514584) (lf 88521290514584)) (lf 14698496154) (lf 116557292929082) (lf 954857687056285740)) (node (lf 16040452267) (lf 7584194661) (lf 7822320290746845429784) (lf 1026930672914726970))))) (node (node (node (node (node (lf 286739) (lf 981896874993221690) (lf 286739) (lf 286739)) (lf 35737416605737) (lf 7315497005) (lf 7822338305145354944536)) (node (node (lf 1695889) (lf 7896161336625625464904) (lf 1695889) (lf 1695889)) (lf 125907840344261) (lf 3162391) (lf 1053928081825726492)) (node (node (lf 101715094462601) (lf 1053967665184194660) (lf 101715094462601) (lf 101715094462601)) (lf 5436465223) (lf 3391851) (lf 1026932871938015272)) (node (node (lf 1351717) (lf 855785095008075808) (lf 1351717) (lf 1351717)) (lf 6241869853) (lf 116553870213131) (lf 1026915281094344748))) (node (node (node (lf 11074183301) (lf 1035947767908483130) (lf 11074183301) (lf 11074183301)) (lf 1396180759832092694) (lf 991349) (lf 83570937692184)) (node (node (lf 3288473609) (lf 1035937873511891016) (lf 3288473609) (lf 3288473609)) (lf 127007083520195) (lf 3244331) (lf 954848890963263516)) (node (node (lf 85232590831888008332066826) (lf 936845487368699952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 114912791199944) (lf 3408249) (lf 126451354222632)) (node (node (lf 26940786663433) (lf 936849888703545382) (lf 26940786663433) (lf 26940786663433)) (lf 761889) (lf 119856096542810) (lf 7516717110))) (node (node (node (lf 110511187435657) (lf 109959216431168) (lf 110511187435657) (lf 110511187435657)) (lf 35738356244511) (lf 761917) (lf 8043555121041219354652)) (node (node (lf 5570224147) (lf 1026932873280389196) (lf 5570224147) (lf 5570224147)) (lf 128106595147973) (lf 3522875) (lf 918828887084204072)) (node (node (lf 87971467575444) (lf 1044931879700398088) (lf 87971467575444) (lf 87971467575444)) (lf 5839151127) (lf 963853892201398296) (lf 1035922479140782124)) (node (node (lf 33538393350187) (lf 936857586492899398) (lf 33538393350187) (lf 33538393350187)) (lf 131407277777095) (lf 83567179005976) (lf 1035944469373550646))) (node (node (node (lf 80999653353768227677749252) (lf 981902372551442496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1613893) (lf 3211529) (lf 900805692213379100)) (node (node (lf 86871620378758) (lf 1053958869091172436) (lf 86871620378758) (lf 86871620378758)) (lf 120410416439491) (lf 3440987) (lf 119852807700520)) (node (node (lf 12819095703) (lf 828750302432985110) (lf 12819095703) (lf 12819095703)) (lf 598041) (lf 9328607286) (lf 8412634126500250615852)) (node (lf 1433647) (lf 109412288176133265261609002) (lf 954846689523875864) (lf 109955995140154)))) (node (node (node (node (lf 106661890015364) (lf 112158239719482) (lf 106661890015364) (lf 106661890015364)) (lf 62126769446929) (lf 62129856897071) (lf 8633995044390051610648)) (node (node (lf 1302663) (lf 8634031099575349706824) (lf 1302663) (lf 1302663)) (lf 125907571875973) (lf 3162395) (lf 8043681221830785957916)) (node (node (lf 828750302635278484) (lf 128650914431082) (lf 828750302635278484) (lf 828750302635278484)) (lf 7449731143) (lf 3408241) (lf 981901273039798312)) (node (node (lf 15369347237) (lf 999900283084193824) (lf 15369347237) (lf 15369347237)) (lf 6241820749) (lf 9060679744) (lf 1053936878858616876))) (node (node (node (lf 73735) (lf 1053967664244621370) (lf 73735) (lf 73735)) (lf 11585104751533025091626) (lf 8121147479) (lf 918820090991149084)) (node (node (lf 5436219409) (lf 8412670172889455689804) (lf 5436219409) (lf 5436219409)) (lf 7896134315035445444742) (lf 3440941) (lf 8634058096983858167836)) (node (node (lf 119857371897994) (lf 114361558327376) (lf 119857371897994) (lf 119857371897994)) (lf 5839167571) (lf 3539321) (lf 8053981224)) (node (node (lf 1400875) (lf 1071957877793341482) (lf 1400875) (lf 1400875)) (lf 7181475939) (lf 6346382606463792283672) (lf 1026930672914726966))) (node (node (node (lf 900803497552822404) (lf 1026932871938015296) (lf 900803497552822404) (lf 900803497552822404)) (lf 1441187619047702576) (lf 1827007) (lf 774704905331245084)) (node (node (lf 10182981044251920580612) (lf 1053954471044661324) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 128106595131529) (lf 3440961) (lf 94566053412904)) (node (node (lf 2214846491) (lf 7010456379322219577356) (lf 2214846491) (lf 2214846491)) (lf 14899929238) (lf 954848891969896476) (lf 900814488306450476)) (node (node (lf 33538393350181) (lf 127557308973136) (lf 33538393350181) (lf 33538393350181)) (lf 130857454854310) (lf 7822194189957278826520) (lf 981902372551442486))) (node (node (node (lf 112710479093893) (lf 119854821228608) (lf 112710479093893) (lf 112710479093893)) (lf 55530505183301) (lf 3244301) (lf 981870486714007580)) (node (node (lf 13745439023113) (lf 8486529212276024311894) (lf 13745439023113) (lf 13745439023113)) (lf 8043708269824413548682) (lf 3375461) (lf 8053538856)) (node (node (lf 2214830105) (lf 127555698081814) (lf 2214830105) (lf 2214830105)) (lf 104576584825608357357961290) (lf 117656804573238) (lf 918828890037256236)) (node (lf 4228243499) (lf 15973834922) (lf 918817891968090136) (lf 119852807749690)))) (node (node (node (node (lf 4630683653) (lf 1053958868151468090) (lf 4630683653) (lf 4630683653)) (lf 11879678096) (lf 16040911023) (lf 8486457120597125791768)) (node (node (lf 1695919) (lf 963880278936961096) (lf 1695919) (lf 1695919)) (lf 125908377182341) (lf 3375389) (lf 7822338307344378200092)) (node (node (lf 1269787) (lf 792724801734443046) (lf 1269787) (lf 1269787)) (lf 13893198023) (lf 3539313) (lf 1026938369496236072)) (node (node (lf 1368103) (lf 1044931881579446308) (lf 1368103) (lf 1368103)) (lf 6376087639) (lf 109960223391816) (lf 117653516009526))) (node (node (node (lf 1122439) (lf 126451891093562) (lf 1122439) (lf 1122439)) (lf 4094124077) (lf 7986667575) (lf 1026906483658653724)) (node (node (lf 14026940557) (lf 8412679180088710447180) (lf 14026940557) (lf 14026940557)) (lf 8486466157489704943750) (lf 3408183) (lf 1026906485001322524)) (node (node (lf 51129505521691) (lf 828744803935240200) (lf 51129505521691) (lf 51129505521691)) (lf 6241820741) (lf 3391869) (lf 954857684640120876)) (node (node (lf 90067113590792198824411146) (lf 127555698294832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13134604257418382180388) (lf 7526974227183351070744) (lf 963882476215304246))) (node (node (node (lf 352267) (lf 112158239719488) (lf 352267) (lf 352267)) (lf 1441187618913386528) (lf 3227907) (lf 900805692213346332)) (node (node (lf 14295441557) (lf 963886876006727764) (lf 14295441557) (lf 14295441557)) (lf 1044949476249747592) (lf 3342661) (lf 125351036895272)) (node (node (lf 4228112411) (lf 936849886958714892) (lf 4228112411) (lf 4228112411)) (lf 712777) (lf 85770967646236) (lf 1035922479140831276)) (node (node (lf 97318390292645) (lf 1044949476047454278) (lf 97318390292645) (lf 97318390292645)) (lf 128108608659657) (lf 918817891968008216) (lf 119854821228598))) (node (node (node (lf 7527046280383705464964) (lf 126451354222656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 97926090784102505085681668) (lf 3211535) (lf 85769960505372)) (node (node (lf 1677910025) (lf 1026940569861783642) (lf 1677910025) (lf 1677910025)) (lf 1679437) (lf 3506533) (lf 119852807749672)) (node (node (lf 88521357631641) (lf 828759098794573850) (lf 88521357631641) (lf 88521357631641)) (lf 122610245001371) (lf 9329115190) (lf 8486457131592242069548)) (node (lf 16040468655) (lf 7315742821) (lf 1053925882802470936) (lf 7516717114)))) (node (node (node (node (lf 13221568645) (lf 1026938369496236090) (lf 13221568645) (lf 13221568645)) (lf 12416491669) (lf 1657386792527724592) (lf 8634103130781108699160)) (node (node (lf 2214731789) (lf 981894677983346760) (lf 2214731789) (lf 2214731789)) (lf 8412670172896167501956) (lf 3244321) (lf 7896161312436369653788)) (node (node (lf 50031738724379) (lf 101166881873968) (lf 50031738724379) (lf 50031738724379)) (lf 7583965261) (lf 3506547) (lf 119854821228584)) (node (node (lf 15436406918) (lf 7231916401692590342182) (lf 15436406918) (lf 15436406918)) (lf 1004422578034032798) (lf 1035944471588290644) (lf 112155286831158))) (node (node (node (lf 1122313) (lf 954873077803057216) (lf 1122313) (lf 1122313)) (lf 4094009373) (lf 1007675) (lf 774704902110019612)) (node (node (lf 14027202705) (lf 981896877006602316) (lf 14027202705) (lf 14027202705)) (lf 44535120453641) (lf 3391803) (lf 85769960947740)) (node (node (lf 85837127663781805736280076) (lf 828750301493461000) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14295793812) (lf 3506557) (lf 94562295431212)) (node (node (lf 128654404575370) (lf 936853188446388286) (lf 128654404575370) (lf 128654404575370)) (lf 127558718357668) (lf 8412417942723020161048) (lf 112158239719478))) (node (node (node (lf 1400971) (lf 1035944469373550656) (lf 1400971) (lf 1400971)) (lf 13356277955) (lf 3482023) (lf 981870486713974812)) (node (node (lf 1237015) (lf 1026937270790029396) (lf 1237015) (lf 1237015)) (lf 120410416455883) (lf 3342663) (lf 4295442472)) (node (node (lf 12819112095) (lf 6494001592850987663380) (lf 12819112095) (lf 12819112095)) (lf 696393) (lf 9060679720) (lf 7822320301741961707564)) (node (lf 96768634470564) (lf 15638233288) (lf 1035911484024471576) (lf 126451354222646))) (node (node (node (lf 1187979) (lf 8053981248) (lf 1187979) (lf 1187979)) (lf 117111747289283) (lf 3195157) (lf 963856087936139292)) (node (node (lf 84122774184073) (lf 119854821408858) (lf 84122774184073) (lf 84122774184073)) (lf 114362968260804) (lf 3424615) (lf 8053588008)) (node (node (lf 88521290514576) (lf 6125057710773940551712) (lf 88521290514576) (lf 88521290514576)) (lf 122060489179290) (lf 116557561364538) (lf 963864886311043116)) (node (lf 12819226791) (lf 7584194637) (lf 8412616101106624823320) (lf 109958679560250))))))
set_option maxRecDepth 524288 in
private def p17322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfec0d88535143a08ba03ec0c500f929460b1812a949f07c40eb81bc83eb057c0fa4539817214e2526c3fd065127ae4f58438949708ec1284a498476082c4f94a25883a11fe22f852c88e707240338473144907d60fa824a819b0b1419c804308fe033203ec03100f913ae0aa812509d60392523c097034129160b080e8947f0c5c51f421782c607ec1254213842e02141094a4380e20532520c66b047a1faa194c3ad076902de05b8328947f098c158429f89da142214cc299001a0a7a51ec52108be107a14dc261053528ee148834094730a2c1a14a378a4214141f34a3585ca0de224cc4990a750c361c1830c9443287c12841d38416074a508c535143a08ca4f1c23d027f05c409f430d86620dd202cc059061a11d24eec13b00cd276e00c807487330e641bc464f82c204aa0bac24d02a605d2071c1590446038a2aac095142102fe05f821482d305a407344a787e21552245c4a7091628a22a1c22d02ae04922a0c1f51441096e12d80348a7f14fc065448d891a002229fc48708f914f624180088a730074509431386260ada29bc4d3089114ce1d689ec8a63019c2378481019514ae22484d304a1148e16589f688d3138429d406b80a601aa0dbc057036d0fa60618468808300bc0204043805e010a1f3c43b07d10f9621d83e686e710ec1f242a3887a0dca092c0550249049e02a812680cf014c0334035806a0a8a072c03101c9038e01880e280d3014c034451d863e277221cc427087108be21f822e86eb10f41ba4371887a0dc2119c43f046508c621f82308a2b278c327450b8476276a1dbc429076d0ece21483b2876b10a41da44ff8a561472279c52b09fd12e629584b889db14ac27944d58a7214da256c5390959115e29184568903148c24044758a6211d2229c53108a5134e26a84d2898f135426344b389aa12ca24dc4d5093513a627684e889c313b4270449989da1262282c5150a15140628a850089eb145427a44598a86116227dc5430a09135e2a184fa8993132426b44558a661152224c541089114ee29f84488a6f14dc22445358a6a1122290c53d0891147e29d8448884b148421245198a3e109222cc5190849002622c800888af115c004445588aa0022229c453001105d6052802f02e928560628031142928ce05880191425289e21e8a26809300dc024432780be0c9a03cc05b00f101de02d807685e3018417842f580c20bd20cfc03b033d068601d81a08383017c0e041bd80be06f20dfc05f037d0ac601e82b081cf00e407340e9807203a2025c037009501d602d807480e7016c039404d806e0132095c05d025504b602e812c856700f415942b5807a0ad2157c263055d27d600e89f4946300e40ae810501cd05d60ba804081fb057401c80fd01cd12c628a84b0941b029c5064a2f81660602081c03902ba040c0734a2982ae00cc1118a28856f00f415b49fd803a27f2247c531091d28b6155835093ef00dc00e804c8a1b00744fb446d865e27ba035c46d00d5120e28684829433145c26a84d304ad0bce03082f280fb01f450c80e494570a041e0447588ea01f228dc5390a361092275c48b092111de004807d08ee1152254c4eb095111b6236807c88d3004c01780a50266010c23f80ca82eb11a40ba4a29818a038a0dbc22d036d289e1c08333072e0dc20cec03b0339289602b81b6835706ac251852c944708ec1038256897f14e425f4473895213ac2394a21816a076c108447b80b602d40ed847a943f129426745298872112429385390a6d128e28a84a2833b07cc0ce44e58a721392265c20d049d12f625e85430995129629585288943093c231c463097911fe23f853308cd012605c8103009105ee05c817a837306e403e84770949127e29184a088d3127c2918468941b00cc0d38a0c943b150c25e4a0d802601024f7c425089227bc28c44df884a2834277447b804601ca0cdc033033511b623a853108d9116e26f807d08b611ea23cc47900f9136e29184da833706140cd4a1b80c20c4404c448b8a46122a50cc48b0a4611e2243c531090d285e01d819c892714342494a1582aa038a509c0370091136629884d888ef14cc23b4a118106084224ec17501961274507c53308fd28362a185188a0f14e42834a0b807607fc0ce404f806e013a289c41d08bf117c289412f80ba04ba25dc2850675118623084ba8997132c128413d823e04f2504c17902991176294845d099e093a231c4630995281e0118194940b036c19e4a0384a2089c500c4cb096b150c25a49ff81aa0cf2070c0e1044d147628e8424898b13a427684c489c7150c27144e786e20cb621284e70a561472193c1fb0379021e1938087065927f601b80bb00910bbe13182ee93f71374246c50d0919024e0468093001d27e622484f30a5614ea157c03d062e0aba4fbc0b9006e042c02441838102023c0bf417d8306020c0be4315862a0caa4fac03701760132177c061062e0bba4f9c449049e14dc29c84cc93e3064c007436f870a10f416e83f906de112427189ef8a8614d24f6c42708720ed44f5c52709e314e427849e9889212c428a853c93cf0d641b088d693cb279411a823d0ce9279634482390fed278e11e823f0eb5193e344823b0c9d2786200820b083d277e21f8243046a08ba4eec3ff07160be23d6c35906ca1eb24edc20b080207424ecc1990355) (ReplayFast.packedGroup 6 0xfec3b148ad87160e0445640fd86c603f24c5c98b07ea0fec3bd4ac5886210b43d24ac3841228f2560c20903a122661af87b2910f081c127460586ca20fa07ec60506be186a046c05b00c201fc04680fc86af22644438356957f0e0446d435791b20d5c4494abd8762102c1f24abb872e23d255cc179029a02c4086414983020522517c147145e052a556caad07f60fd43c84ab7956e0fe41fd876e956f1e3c20388ce81ab03541a14ab5822e0dd2559c16b028d2ac626a8aaf899a095a556c90f08021e3a555c38d07161a62482c90508020ff43c14905920a10143c64aa981ce0d4a357c38d07021aba553c6b5080a1932552c381071622fa551c381071a1aca550c4a515012a7e1c08680953b0cec54dc26713d52a661c6868a952f0fdc1fd8648952b0e341c5869c95270e2c1c6867a952300ac0138340951f081c4f948af87f20fdc45747c387021f0a546c3810ee51a861c0838d0d412a2e22e843893d70fdc4f5851c9513101426a4a87865e23b2542c18b13d91166197845895070eb421689ec8a5310d42148528950310b421c48c387ee2a023b5c8c3080a100c3b548c38f06101c4614a8187f60fe43b3469787120e341c5869680eb008c03a4a7f82e214aa53ec20303bd29ee0d1824e94f30fe41fb88c694ef05940f24a7580c6079216bc27109cd0b4e131831705e1007e169801f05ad29ce21d83af07ee29c64fc83b486e710ec1d783f706e5297652e86828bff0d941b485fe94df13141194a6d82ee0262535c2870af129a624c814094cf0eb41fe854c910f0d641b288868a6f0aac50145098a6e094a27fc4ff0a120f9a0c8c29503220f0214fc29f076929961fa890894c70d7c530c3611145297e0f8821494bb05bc2fa4a37885228da52dc1f90381294e0b8887e91330d7c1b083551131184e1ac861291bf0fd41fb88de946f10ec1fb83af146d277648783fd120d00060f580008153005c52940058152001209ec23902791156019845489d7031427541ef802a27720dbc1ef036d0fa607c83e892ab00544aa49538032254a52cc1f90379295e287841c94ab062c202832894a70ce40674a4187fa0eca501c39b0699276e1cd837a931f290411a82390cf919fe11a82390cfd23364c788cd07fe0ff446148cd931e241420188cc931f0fd41fc83f71189262e3bc840111c9262647182711195059605889da81470594095406b81460c24035413d870e04f24bcc2e307d925d600980a7008125ce1aa835910c925760f981a092b7100c1d944e7885a0eb4273843892b3082c11d825692ab04ec4aa445580ae061422a4955813e01a20f6c1b113bd066e0f6819a8b0b161410585a0928f0ebc1fb83b488e711cc4a24937875a0eca354c36506ae12542d2457185ca0fb22b5c071060901f60aa807c89bb10142b8449389261572254c20d04ad125601e803906a1124e2cf81990ad503d607a893688e7068c4a34471831e0f02002c46b09ba0afc01a8005008504960aa81571405012e5008250800f0d643544003803202c40254001845a072400181250002001c2394003892a124c2548471036e000c033447383d211ca16fc2df0731254e058804c86e71484282837289cf149c27883b286270e1c21e811f09cd0b5616a831305b1006e00d804e8a3b0ebc1d944f785ca0c0a270c4e109ed0a6e1de83bb00560a6a234c38b08d2147213ec27d051e003a4a8c06100be0fc24a7c4ed0a2125360cc89a88b4f099c19f458d85160b522bcc3d7077515de21a83b113dd15c60c583b68acf0eb421489ee8a8b016c02f85448ab3016c02e80db0295154e21884388237046c11844c1872604d222dc431026b109c294411b8982129421c410180c201741be40e1886e0382028c55300a2116c08d808901ce03a4045824b026a04042ac41358ab2017412485a7023e25e2080c105020204d22a9c051023615dc12185908aa3148422f841a8987141426145138a2614822a6c5210a9713d41d94545831e078a117c43f046e08ba1f0c3af07690db621f822e826b016c02e813506d9014604480e9049201441f08544826b04d44ae813912a5151608d845b0aa608e42b8843101be022c044805b049616341218545044e04d411884a7897e12da1f0c08900a20cf422d811b0116092c2bc854b01be0f8408f805b00ba25644a7813b0a8a159a1f0c431084e10fc030805f0aa215341988383046a090c11384b7097e146c26a89df07c2129a1b6c36d12e9166e230852e80a30224045824b00a1160e0c2845281fb0cac18040518112039c07e810101d2116c06b857900a20926030805d049101462b3805106c215422c0c3610b35151611a85448af30d842b6456786c216222a5c3610b12090c2b645458862090c501445b80b6017422d80fd0295116e04480e700b6017406981448237046c2a5808901ce034c08d854b0697016c02e814a82370d2c08d437f89e2135421183b48697022407381010696160a1b6c9590276253a09ac133026a25321a5c361067a15fa08dc5830af2159c04480e701d2022c125806100ba046c028824987360dfa08dc131011201fc0bf405180b625cc08d824300a2160208dc955026a261a028c973023615141a2806100b60144124817112a2262c09c836d12b6263c07f834b127e262404e836504ba0c2c22d803492e701740b88972845f)) (q (ReplayFast.packedGroup 6 0x140c1e1413d8472126409e44638486277c2318252834b06f40df81fd12f1068e49c81a3127a06944c141a38352068c49d4939930224e40d3897e92b70074027441b863e106a0d5c439041a06aa489c27112b50a4e1498340877f0f5c1df43d185560f42488c791063e1dba30ec3690c39185e1b086168c3b0d6c1b188d881df25b44b280ef1291184e309861d0c35184e1b086128c0f181c1b0861081ef24444898a6881eb03d407b4abd87ea2af2142c28506852d0617283f095c30e345a04abf87122afa1f2c43d08562b82108c40108160ec41f241f383e608425a9c085142d291e1ac836110b10ac60268a4705612d4617b82ee894308d425043eb87d60f3a414c43b105103f607e85fd86ca17f22dcc5b906c217125a7c3631035259e1b0885c927f0d8439b40f7927e03dc4b34b218ea60d843ae49a98b9e2c82414c43d087e20a2158c00d05610a76015829c933326644d481a5129516b62d6817302de18b22d6c5c702e216b2333c23d046a199a320c23b047a19025a6c0d306950db611a824306d92d2e11b81b1041612825a4c28b0675142611a85088957035c19e437388520dca1f9c06100be0fca1f2c1d103620f942554a49880229225a3ca1d13bd04761c68239087e05c455841198232047423b4b0f811a0a1c5874b4588760fe41c984d48cd70e341c4866a96870e3433e4b4187121a9a351c38d07121a8a59fc381071a19ba54fc38d153d2cf6138851c8a0711842814a1f943e2a0226fc4df076515361d6854c96770fdc56d4a2188622882531ca6311150416082834e8c2f0da430b4b39879e0f5415583de878710d41e14b3788220fba53ec2350486277c12781af14f92cd61218b33887e08d44f943b584060ed256cc1b1128e2b6428540a386fa028c1bc41d1846e074203cc4110799008601080789663063c1de4b2f846a2c324cbc2910675265620883ce928306641124473932a11cc4a04995932a069c0d28996932b26540d489a492ab1b24106877a928b068c4a248998276005404f8067080e255200cc01911312cb61708264965707f40e04b29886a066458d44a193be090c2504b2793322c964db81a3135103ee215839109a903d607d80f481cb03140724a2f959a0f422e0c48101a100460088042891b17040b9868483f307e450b4317942e00740428a12856f28bc0ae814684c70c5c13182b682b308a40ac803109192c8e172837c867f035c19f4159844a08a40ac80e48b9f0da41b085ce96431df41b185d095bb0bb41bc4497847213521dac3af09ea141456e83b4827f0e3411c813f0486125c58fca1d04610bee0158b00816f0bec05b44c587360de21b8c4c506e1097620188ce82b7056c09540358616097401a40cd80260332234c3ff08d12c7608f8a2693f327e44ad4b1b8486089256ecadd030e06bc0ef4579851615e2002c30700090c0e038830295bb0fdc56e46a187121a8228ec3f70a3907be04f81ee8aef10ec2bb4125829e049203ec05500f92c6600e800e951310a4544437f88520dfa58bc3850a3d2c56106847f88fe10e2589c20d13e52886510843896232c4448783ff119d2c461fa83f911a101fe1f78a5907a9017602e805b00fd2c3e02d806106052c36121824e913302c403b4001814200023d5c7ab11312bde14b8af69617056c09741d183620742584c1c5049d2c1e1418340960b101c1fd880a8293101c1fd885281130e241c588b480ff01fc0448148960301845804a0981a628220fbc1f103ee0fba581c16101cd058e0b1812e960309840074af986c22be217ac2f504c20f0257fc0c101c92bf61b085e68f570d943d548878476221a543c389045d0bfe17082fe85e30bb41f6409386f2024c1784a7394e62a1c46d412982520dea3d5c7ab09f70d843d943e589f60f9257dc25f001d2be61b287fa95ef0a0c0074af58ec22bce1af877c89d708b42754201840206822fec36106d217f24c3c9bf0756261a569c22b044103f607e8ad295e3036c1104aef825205dc0a34aed929626dc0d389a895d705340a58177025d0c06038830095d3034c110489991321f32302c60515cf211c1af88648c0b0d843024ae5905a277c3eb4a6d82f229b2493c92714792b8e0fb821495c30cc41c18ad082d30d440b4834c87cf06bc16d83e695bf0cc4197886695a32b4429a4a8b89be2932542ca4d10f111b621b846c94e70cc419988d8838f102c0e348d388621dc213fc27f06811dc61d783f7150913be1ac83610ee1116622c84ee899310141fb878e87c30d6446941cd84162a2a0e3c4050852071c26a853514e6143c27d841d038a2b720e3c1c70a1e13c428383e1039a2b7213bc4c904ed05d60d3817492e725cc435429f80de05320e7c3ad0a35071e1d7841d038e073c14f8adc920b24141fa83fb07ee1e123e1c3890f852a361c48a8c95bb0ebc1f24adb887627e428e4ad9896613e250cca19083d134611d820b13c21344127494f929e107a3c6c20d0f192b5e1d8843508160f0e0cc83c29187066448b476b91861daa56ac42914e518761aa861c95a7186c1b3889289a3117c268447f88fe107a18cc20b04121bda179c31905e5144e105851295a3138c1b84acf841610721dfc28f077d2ace08b8ab2959b0f34565c201142d2b2615583cc915b0e244564145822e0512563cac7080e0fe43bc4ac79162) (ReplayFast.packedGroup 6 0x32c24e847d049a121c4da80e3033a269a029c011029a088450589a7002226344b2894901f2004c098805b0046026c2a089b5141a119c50780cb0182030c4b6897b007204bc522800f098a0b8404980768023014c008409394160764038818f0046058c226844f07de024c4e783df07b20a9c1ea409b92ca021404180b5016602c44da898d1292004c07c809b0262285c4d381750171026e059898d12ca02c44a480f9002602d44da809b019e25b4327897b018604cc0a780cb093a120c126846b137e28340ff89a6819f02cc4c689650162252407c8013016a26d404d8083010a05444b280c1025625ec099849d049a02e612589be80f700dc011805b026204cc0b2897b001e254c096827905fd00d6060802300b603c401a803712a6059415c82f7001e096413c89c3002e02a419c8277090900d606f847b136a03244a48111014e004c07880c101be008c02d80cf0086119423384d9141e02a44e18939138e0d441a480350a8e0bec4e64053817225940988221020614e44b680eb0182014c4ab81a7002a070c065847d0902121c237806700f62bfc1a489c70a46273a029c539020625b4060803101d602e44fb82b9003a04c401b805b0286003c4bd825900aa014c0ec89ad03b6270c17d8939139a271c1a4803513f603920edc055002e02a423e848f08a6076c0c289a680a700dc00e805b001e09640ca801904fa29ac0d289c3033e26b400b80a9134e061429e40119292014c4b28013044204c401c8051009e2c0c522814301d60d144ab80cf0022119423384d9141e122c4e182fb005624e416089cc80a725944a48013026225b407780c100a6032c4bd847d0906121c247846b03b6269c5148a0d137e07d44da41db941607e44df85431359014e4b2801302620304065848308d61204237847d005e08840a1895700a60274008806700d2070c06882c5136a270c527819d04d226b42c189a6809f25940ed80eb009d076e028803912ca25ec0618055002600bc1108131019611f423c809b013a029c4ab89b50046076c0f98a4f001e269c4d682590b0511e64b28013026225ec06180cb090611ac0288221019e010a162c02b032a0ee44e740cf858a033c01589c2858300d44e341a78442069c4b28957029a04c429c80eb01a2084c4da41a792da040c0a640d18182028400a80cb08fa1204243846f00ce07244d68a59064e269c07189be808308840c6835f0081033e16082c5138e24e44e1404f81f2033a020c2b9038625940278949008203ac07c80ef019f039c0ae898c8083070c15c804f1292004c02080d1019e04c406080c312da193c4bd404183860ae4027894900261204241846f08d601044c681a712ae0274033813103d304e40ad897a834f070c15c804f1292076c4da81a712e90106241846b090211bc0e182b9009e252400980a503de01044ab81db034e26d2027c953009e2d5c4ab80eb131a07bc09d80150b8211ba0d3c1a7139e269c0cf83cb0582271a02bc05703d211e236ac6dd06c21b52264c4c90f0e0fec4834b6987fe14d25b3c28707b9089611282508acf0ff42b34b6582e22d8e08f84bc96c3047c4e04b5f88520ff424b4b5d80962ca2253c9c1094e2ca25adc42916752d6608f843f07ca0e8c09e44bd848612f44e047a3885229fa05fc1f7017d1e7e3d184030f3d2d5e05c89f696ab0f5c1de48e591ca0fe44594b4384862882590c271106520c64068403106120261fe83ff10112c661c8811f06620dc61b8823094ff0e3453f4b13871a19da4e0c243046126c64df89b10832270257dc38916852bd61b08802959f22c41fa88b28e0f1c1c1fe870894b70e6c4ed864f069d294e52986be940f296c59583ce93c71004567494585c2028a0e8c3fb03a106a60d4894486230e344f1400182ae00020b0c1d9140d004604e8010816f0c4405b412f82c204ba579c0371631071e21d81c684bf097c1a040e582aa0392284c4290239103e21f8508840b0814207841c95a30e6c50182d306f10c6e101831b083d2b062148a3c9563090c0704a918852083455844b1886a25020eac4b103a9264e20c899288370ffc20d4a69870e047c5684a25944a10e24f4c23f0802147a4ecc23d1625260e11e851e92f32a440ca439d88022b02094c39d0251255611f8065072627a40ea477788220fb23bac4290856222a0dcc05703711dce10689b68ebf047c11846c9830e2a0a112ca01044909564c183610ea6260c277897906c21d7c21389550e6e10c421c852d0a5e128c22f84d30d92107420f877308120eac1cd82550483090422846c987fe0ff43b1877507ae0a1c3bb86c90782061c4ec47738ee610f45468981146b08d43a14983930610fc3a6499d82e228624c1c77d16420e242158af512aa260c3c383fd146a26024c1c73d071210ac1eb878b04261b3c0cc8a351302260c1dc819f133a267c10f833912bd28d611a874c93070ffc1e082870edd260651e84d507562aba4aac9551641146e21f851a92ab25541b0820d0d9d25fe1cd8a348787144427983c292ab25543a9497986ca2bca212c3ad08661092100c3c9040118fe49e863f046a18f249ec23b046e199249dc23f04721d3249cc03d15f5125e21f849683ff059c0ff824a89170ce406841b7830a122c0db415f82be05fc042824a8a0706c455e43b38a3e108c1d944999282))) (q (q (ReplayFast.packedGroup 6 0x16842b1809d03561004512849308120f5c1e94037800a168c0058077006e0f5c2d4849500f9002e01c80050066087c005833d0b45002e01c8033043e0cf4005406981aa060a005c077086201440058039032a070c002803d007616742ae85a107fa08340348a2508120f5201bc03d006e163201cc08f010a00140288091010200ec01b82150072153c045855c8127099c19d408f810a060a03ec093013500e6042808f010200e401b80d700f90216002808513fe168a042c085000a01dc02889ff0afa154c11a824308b902762c28562810b001402889ff0aba08342d0400586c2024c002401380e20792002c35500720d842d28005145a16a2002c361010a04c403b80eb012202042af80d30332085401e803b007200dc4af89691342250c4d280c100260ce4065899f09060b3400289a2810b0d84042409b8b4a0244040803d007600e42af8215033225a41a489a0812716ac028820d0abd0216028855700660244040803b006e157c10a80850212087c045c17103450216040808f007200dc03ec17f021901ee01b803901ae043203bc077092a15ba03bc3590ae9019e20183ad13f100ce24a803280b708d44e0403380ce00cc2a483590a8d00ce04780810066016a03ac403026901ce1d6854a80cf019c075808f01020602034c1870b3e158c541818f0b39019e01c803701e9016e01c80370225016606d8340806705fc069803280a3163c24a83590b1501362148a66808f08dc11c8650806700dc01940418056065201ac3ed07e207f40de40338072044200ec2431282166c540400989660742000c01d00120874000819e806310a421588e08023083410586288003086400040038c3a184a000c317003a01441eb819507920044168803301be010401b804703f2067450b8a0b011628b419f800f04ca07840f38097012a037c08780eb000200c4228839f06ee000c0bf8131006a26ac4bb804d09d500c64b189bb136226f41a4833911ad000e01889cb135e26e44e2897d060e02bc1a480028067067c0198051803a00dc5658a17011601441e640338066067a024c33310b500fe11c8b58806708740208317067e067401983c9062e0b4401f850d145a25b44b5803512e100fe10c810e806700741e4831705a201040cb8049141603fc019819d067e00fa029c377028d00fe0c3803f0002261c02983ab13262612029c05700a614b425181ad06c21c4a02bc7e510fe090c41e405388720d8421887ca80a30a9c007404f873e1142020c2cf008101364d9834912d5010e39786cf04161bfa020cacb033e0b241e64035883200ba019c107062d00be4f388f506aa23a200bc84502e21a4a00ac38b071a1a6a008c2cb07960ac404281a08007055403e805701d6136c00182b904b500265a9804c8003259400880350c9e25ec0618055007208840288001136a11ec527819d12ae26b44d3801502720614019802f002e01044a4800904b2003c01589c30aaa039c07580cc8013030c02a8457001212442418543019626fc075816701cd01064b280350022193c4bd8055018608840288001136a11ec4ab8139033a269c52789ad030a00cc0178039003a27d44fe8af3032a03ac12c827d03b6270a00bc09f002d00be00a803903860634007825908ae11bc03381ef002f02740214001844200d402880110c9e25ec01c8965000226fc0b380e7005e0634505800f134e096400b8041014e02ac021c0431291005e0088965002a004c00b89571292270c04d807504f20132020c033038603ac06180550082255c0ec89ad030a1154004846709062834065894900f6010e081898c8083030c09c8530805f00d400089bf02ce039c075822112ca0044327897b0186014c1938957135a005409c80a1039214c2000c22112ca004401a864f12f6030c02a81eb02ae00bc0298957002a04e40508001135a29640de89a7012a07f401980e713a203ac065847d0902123c23a805908de049c18789cd00d20dac5a889c6805f088400880350c9e25ec4b2818d008200bc07580e701060574509898d07d22522017c18d0c9e25ec0ab8051018600bc4a48103131a04cc055824d0cca12741168015135a07644ab402f82ae07ac0618055005e004c05383e900862634232846708ea283c065813912ae02a405989c300ea24e417e89c70616273201ac01112ca25b402780350441013e110896512ae0054027896d0182004403981c302b625ec09c8077136a028402d4077809e0044039815b12f6070c4b681d7033a01dc4d689a703ea06dc4df407392ca255c00a804f12da03040088073136a02f40f989a700ee07d44df80e30912283c0f480ca80ef03ac4fe80ee80e725944ab8015009e25b4008807314b206f419389a7012a26fc111809312f604e403b80c10a7e2852049c011025501ce4ab8965009e00444d681e900e501de075817b01dd01ce0e480a112ca00544b680c100b7019c2378481019603ac29c80ee80a70044011809b00e5013e4b2896d131a0044110804f006a255a027c15101da0304496892f002a04ec04f80cb093a016c240846f00ce01a444c81c3127a0e2c06889f2802300440a68053009e00440878a3280a700440a680110442013c0288af312a6051c0978a45054a280a027c011131a04c44b28949002603e40528053137e016c4b6804f022a2c0a02dc1530182) (ReplayFast.packedGroup 6 0x19fc090829285470a8c3a982370fd50a8e11d8a34847f16cc11f85ca85371e4c11c8654852719fc3f6428d8ab20342145c27f0eb208dc3fa427f847608d43a4427d8ea608fc33e427b84f61d6411f868684f708ec11e864c84ef205c11a886084b7096c3f482390cf509a611e82350ce5096e11e82350cd1096630783930b8509361c487ca84970e34352424184fe08ba118c3890f8908be06e8293001d01260248858845b0aac0b4421f843e19c411e87f08447146c293421f846a08e43414217871a16fa107c2a704f22cb20ffc3310aed07f63bd81ed103107d60c983be83e728bc0f7c2a7001d07ae20b83ce83d30d841b485d883cf0d841ac87c0804f0d8401341e186c21f2a0edc1db0d4a0e3c34c41db87220e4c45841d985562b341e841d18b7e0e4c30641c9886210b43ec41c3880622c2097c12f047608d43a341b7887e10ec375417b86c20f820b2c42d02f504c609881650d0506d60da864b04761a120dac23d047e1d5a0d9c3610f8d04ae1b4812a835b0d643cb41ab80b20a3413d800e834f0e2c1c487b4834704a4554405180a208820d0c1a1047608d439841a18f2608dc3994181871a06020cdc389071a196a0cbc38b071a18ba0c2c171081d060e54b8aa683030e2c32c417f82e2288a0bdc42f08621f4a0bbc1770d360e14358417787260e1c45e417590aa0e4c344416787260e1c3dc4165847e1d520b1c43f08761d2200cc0190299057614083ba804f2b3c1ff88e48047008c013814c82b7037c0a641578c5a1b7c08f86f682ab10fc21d87f482a310041ff8768829f2154203875a828f0e241c588b282370d8408d413986b22042099c361158d04460b8848c821f04445ab810e826308ec11e8648825f1d5c11b87f2825b0d641b088d482570d8430a41158c7e045411c823f0e7d048e0068194824308f4336411b86b21c3206ec0dd001d045611e863e8213101c4aa40fb847a03ea081c49f033503e61bd8b03069d03de0a38953025e0432060c0c107d901de0d8807681cb0e5c18940b582e202be03280f681570e5c199831280f306c427f407785ba0ccc08f8a6f06e9005e00b84ab00f1005e00b85ed06d2211a00bc0e5015e10a400b88011156040c34a4017815e039405a80ab00f2042407c838d00ee1ffc00b811514b6227208ac11f097a1ec203bc42900ee0ff44c1813509da1084520811384ce0cfa07cc0b501f20e3408a41098d260424089838114b61a3a089c3fd00ee116c32b410986b21a32057c0e5016a1ff434888a302e20d6444a87af097a045c08f89db113502ae05580af115502ae07280b500f2042421483fd02260e3408a80ab100104561fe842900ee260c09a84ed0842024c52041138d2a0da42da41098bfe228a083c3df1321040e1fe80ab8156047205ac667016a1f9a07fc41108a101a6034814a81f30d6444b40e1863615aa025c24302e6012c07040f5822a04440bb80e881e301c457540ef83621282076cb03056d03965028078800b001450d40e3800a0bea06fc00514d903560028b0081a3001457b40cf800a09f2066c00513e102660028098801f001400740cb82e22562061c6410cf208fc3a740c1855e0f5205cc2d3140502d611a82390cf1027608b89da81030eb42198a8a80f3027403c877514c602d4455884701020ff444983890f5608d403b8535143a270408b837a816b01e404e860506ae1eac11a89db0862090c08b811a814f01c4181814b05b62ad2004c009128d02861218a7e8117047c58f407980f22224448883f0702222c3ba87fb046a0ff403b8701041a260203cc0a10eea01e4045809d14c20d8445583fd0706029c4548ad5030e211c03b8449098e1ecc12189df138208bc0d7811f0ec21a54059c07103c502c622f83fd076a1072048c1b10a15022e0508a6101220ff404540af86d2180a048c77514c2024404e40ab841a1c0a053c23506c2211a048c38300ee029c0488449098e1eac302807713be06bc22d8b37114d029e1c1833100ee0eb427d843513de024611a86048013002427c4079812201e4466877500ee029c44487fb0b2a223c4488593111620fc16e8385046a2da456d8a3706e6138c50e826b04e606d40d98409081a02ac05782a3072a090411840af8242048c23b40ab8642083c51e40a984e20e3c11a8b3a814f01e404e8a61119a18141c7877500ee08d4290851f09ea1294138851d122622a4210843881170d84455407981160f7c03c809f85de1dda045c0910116027405388891126223404f842d070a01dc09a40a7871e022c04e877514c609c405380770152153445240a980ee02a40268842815301dc04d8361114d029e04582351082211c16b8842813b02743fd40a5847204d2050c361113d027e11a883e813b0d84400409b846a0132048c88506c22202047c27114cd022e1ff8403114102161ee829a81030e6c1ab407d88222cdc10b845080f7001456e800e80ef10fc400807709562be203bc43f10020da42f2406996160532028c00501b2003a01ec0bd14bd00ee1cb823914d100ce20589e2800b00cc002822a807308ec1218b0913bd002e1fa89ee800b1aa40028599000a1aa40058596806f10f458b400b80a21aa400285690ab6154c106852f09a62cbc2bd400580ee001401c8187001600dc218818f00760a2c034807a8077014401e803b0aba)) (q (ReplayFast.packedGroup 6 0xd843a9886305460c6c1ce40c3818604d2089c1d101c200dc255843112ce03ec08941d181c200dc25581d081c3009c0708191831e28ac2a28191001d038601b802701c212ac57d823f86c2237c21d8431131e04d2070c0d3069603840c7828081c310c44ff836101c104ce21c85270a0e13c409940e1887214b422f852709e2217443188df13d6251c13380e082670ebc4f5830f128d014e1c983850d01009e21d8037004e014c08a84ab02661a5c22d40c386ca0d84061827d01ae0cfc51c826713d604c2029c027006e27fc07d8053086210e429384bf06c20c2c3b181ed15e9014e013803713fe03ec218805281f70d841514027887600dc07d823f09561a5c013845a847f03ec10bc12d02730d844c7412d895600da07dc431006e27fc07d84390a4e14bc25f84d3025a04e40c780d914fa2be20a3c24314f62c6a09cc43b08620d8418588af0e0a116c0a383a5162904b607d803713fe08d409680d915f104b607d8235006e27fc57c836101f608d42238431006e001c4ff83490872149c278803713fe27ac4a38267030e15fc01640fb806e27fc30280d912ce0d841d783f7006e001c4ff84310b1227ac4f6826701f5014e1b0805281f7061c0164053887621241fc838b026900b60698ae9005a014c007402d80da01140164053854a0d441a682651462014c1794007806e08fc07d8006822710ec1fb89eb066e04d207dc431087214bc269852d0a0210ec07d8113132e13bc11d83fb0236116c1d38a2281f704b40bd8217086204b40bd83af07ee27b40c389eb04ce10e429784d30a4e141c25f843b056e29f414980fb027104b621880d7050a0d0c54d8290800f04b4218823f0872149c25f800709de07b412cc3610271001e003803701ae28141ae8296842f13bc469811a825b00dc0038431087214b428081138226063c1ab8b5513ce046c56b812c8227035c12c4007886208fc21c8527006e085c1438113000d0a1e10b8361088e10c411f84390a5e134c01b80d307a627ac13383430236279c1dd813882271a5c08989ea842f10c411f84390a4e10ec01b83e1000e0fdc09a823d0526035c10b4007884e001c11e8b45050d0f86218823f0872149c278843b006e034c1e983f7075e27ac09a8267046a0d0c09c891315e90f4e4ff817a87a30b8406643cf823e016a1e6c63111a619121e5c18714f90f2610c80e9021d0a061e08281052a003a1dfc74311a61b8a1ddc24309950d7606b825902290a5e1858a39052d0c2e21d83f906150a5e1b2835911050a26144802c85230a441b2889485230d7400b428786b222da024cadf009109662a28471160e0a5a11fc0370956291a10bc4f10b4e14720aec15d019a0ef2070c18701c103662a2818f019e0f0202cc29100b100de01b80d906d2178206cc03706d203641b0861881b300dc1b48a050bee170c11e84310872149c27884a506ca180425d80d91692187a06cc60f0806096404982cc806f00dc0f4803706d2174c21d80d9047e265c2eb83f9140a16c411e8393042e04d211fc03706d20d642ed40d9806e0da42ee80d9153a085e21685df06ca08b42ea40d9806e0da42ee85db085e2a7201bc369006e036410b84310872149c25f89a903da2bf210bc369006e0ed20e8c4310ea621743b886f2806f0364218843b084e0da40e88a05042e0a1c21c8527094a08fc4cb83bb08b62b4401b43bb87f60fe42e6423f886210e42938287084e2d241dd8b45132e0efa10bca0503a20da406c84310876172c2d9823f07f6265c26085ee83a30da406c8431042e10e429384f1140a074425d833b04ce14742ff41d1850e10c421d876b03a2116a143c23d047616ba0e8ca9d03a100de01b8b45070e182a01bc5bd006e16da10bc36901b2172c2fa88d30b8d036606c8369042e0f2421884270bfa16e41da823d0872149c5a282870c0d0f2610b836901b210ec2dc812b07ee0ed411e838d08b5085e10b83178a8a0344238421786d20364218843b07920c5c1e5823d042e116c1fb85fe842f2a7410b43cb86ca16d218bc431087612ec18b83cb08622a742df43cb847a0e3409a43c98bea10c454e4287850e11c21dfc60906ba17ea1ddc5bb06ba16d218bc3f707f2183206cc369062e10c421c85270a0e281421d85fd0006036409583f7075e27ac4f68267030e0adc30382710716116c11a85e681b315140c780d915a50c5e1b483ba81b3036418b43bb940a0ed61b085f0871f0e3c3bc43b38d9600e4375439f910e1e3412743958d961cac375820b16190e3e4438243102d070e0e188dc80830a0c02042fb82da0bea1bdc3610de500f6009803d016507661eb81d8850701642ac828305710dde18f880286e708d411d86c2869310ec4578815046a116a180c56b01aa0c02020caf100820162070c0e100250d161b087a086730e2c458432187f60fd43ad431b8fd606c43a9431782d20a94007430f830e099c15b430b8716116a183c23d0476191217fc23d046a194a17ecb050e910bee0b98688852f0a5c007404b846a012a16bc235094d0076216801c851b0a3402c41ab87ae2b2208cc559035500c6213803080ab015408c42d1887e29a2166c429076504f621f813c859310d424c42c5846a118a160c42908490ae60668050856f02cc1f3830285630ac40b88a5c85631a0c0b985be85270d841ac869e8243) (ReplayFast.packedGroup 6 0x1db20e1c8e906c6189a0e0c401080a24220d5c051031a003a023c047127619da0d3c3df145d068617781688297052c396419b940a0a620c1c8ab063e22120c0c1f904020fba0aac155002d059e15783c707d900ae205841c805300a401582208037006c4ad822082c72d7c52b41559296273c15f89c882971c2c16e871e829306c43be41338762102c164412d8786106a092c36106ca2242089c4c5147e280a081c38b070222ea061c0c307260e1432340c38c860e1c3b240b381660e4c1c2866e8167201c1c3866880a7014c42683870cf5024631a83830c61004e00980b303e2070201bc4c505c2003a004c3690769001e0048007006e0d8425587c880b3001c004803713fe0d843e4402d82ce19641c2865e8013002402c802d000e00dc4cb819b01a606441a58281030e093404884af094a030c21c409187121cdc3d080910f29002602c8443005a001c01b8113095608c43e181e70f56002419b84e702050026003803709560d1439b87950daa062c1038008822712ac0cd82310f86079c3d58113085a040e29b81b280b300b4003843b00b2265c0c881a10f5629ac0d9842d026a0fec49f4059800e040c0968059025a040c01680070876109c09283f7075e2b545ad8521030e099c28282b70daa0d141b0842709aa133432d817109520782081c007025a0d843d082350f29030e3d5842d14d606ca016c007005a030c0d3828d0301030e016843b000e04b408180c307f2001c213852108be1eac0f38135085a06cc0d581e10812106a081c12d005a001c3d580d9034100b60038037005a069c4ff818081870d843da40a985fe0a6a02cc12515aa1b540c5893e805b10ec0038103005a109c26a84cd025a0d1436a81e1041a095c1d58a3c805b085c0618037000e0164081843b026a10b44ff81e70f5604940d98ad516b60aac0c3826703c2049c054802d0daa28bc0c582548153109c2b680a90b01030e01b800700b208d4061812786c21e52092c3610f89040e1fb83f90f7501661b089ff0f4100e6121839e804f066448c40078072001c02c80271556265c0e84027804e001c02c8039024a040c4cb8431087214bc26983610d4a1de40bf8710824b009c003805904f610c409284390a4e14bc25f84d3024e116c17e824313be0944127817103961932093c431087214bc269843f02c619cc0b88a230dd50496013800700b209ec21887590292052a02cc0070072009c218828b024a016421c852d0a5e117c2698395073e090c3a4883914460ea44f0405987120e2c430805910a504960138007051600dc01c80d30862040c21c852f09a604941ca8b0f04260e7c14082430e9220e41038401026a08644904125886210e429784d30a5a117c29384bf024a116c17e824300b62acc1284125887e058c40580c51071040e0138007051610c43ac8155026a100443d40c5863e278201cc431026610e429784d3004e001c0e180390d6a1e0c0b88a230e4100e613d8431087214bc2698525096a149c25f818304461abc1b5824b0486016c4ef8b1b04a2089c0928137018a19340938039110e1244541810284970e343394183880a060c3a4823f82e22d0a111c27b086210e429784d30a4e12fc1bf813502c6062c1d941d18712092a0e1c431026610e429784d30a4e12fc0138007006e034c0e1882f047e1e0a0e1c027000e04cc01b81c303a20e24111423f8486016c5598a4a844710c421c852f09a60e3c38841d1800e009c099827f0862088c22081d0844710e4293837f026a10fc0b1818b0dd5070e06981c303b70d2c12041d184fe241422d41c384fe10c421c852709e21dac4ff81c3026a0e2419c41c3884610fc0e1880a8297055409a4027829606440a58027000e00dc0998269044607440b88a210486076a111c0d7050a07f61b28016829700dc00381330956052c21884390a4e12fc29784d3031e29f40edc361102d07461b086a4829723340998007004e10c421c8527094a00dc255814b03b6109c24b880b0266001c01384310872149c25280370956052c11e81db08b6108c213849709e2070e40b8913105d052e0ed84f10d321ad4352840304e209a41664133800e00dc1b084ab10c1009e0038431006e009c21c8527097e034c09980710296045c02d836113fe205a099c037000e27fc0e881c3000e009c21884390a4e14bc26984bf02660ffc0c78a7d1071070e01b89ff000e070c0e8c3611161070e01b89ff000e04cc1b081c282670e2c01b89ff000e10c41b0813304ee04d2099c43f102d030e4ff8036804f001c01b89ff06c22182003c027000e07444cb8133018610ec5878281044607f41fa80fb0712116a111cb0f086210e429384bf0876262c151845b04460f4426241d1818604cc4828037047e12ac1b081d0847f00dc00380c3026627fc4828361086210e429384bf08760a8c22d822313b6045c02d83bf102907f621884390a4e12fc1b081fc8267009c0c880c3006e09f42558431087214bc2698527097e13c4099823e84fb009c061803706c210c421c852700e2044c4ff84bf01a6052c08b805b1029088e546838103da204a0e8c43b060e116c351838d079904ce351866b0796251a089c3f70265038619882228187044c070803709562bec190843b0862030a089c0e1006e009c08980d306960a040c384ab08620dec21c8527095a)))) (q (q (q (ReplayFast.packedGroup 6 0xbee20083ff0d8d0ade17d801684bb24243c3825d10ea20cc15b87dc85f704bc13b8aa3077610a417d42c58d6e24243c3825d10ea20cc3ee817104160b121cfca270fa90e0e1cf868b04721fe2045c21f01150af63c383a705790aee0a482bb07061f5c416844710dd0fde1a88994861705c433a427f93ba0fdc532424b8992147c12584ed04fe113210bc12f0382147c276830b025e070410b444d9066240c3c3890704160842223c781169623f20a4c81b0f9a21943be88e902920ada1b6c83d0f22015c543890e82db21d40b684c306d90ca640d832910c90b0623082c088770a1c01a806f05ca01a2217c27f04950e9e1e88874807f00fc1cf83a70ff100fe13b8ae1007e14ea1d3cae1074e1a2a212c35f10010a5613b8521089213d4263829486531df447088e915b2239a0c2c0310382045429084f5030a0c2e43a8879149a21fa0c2c0310382045429084f5084a1124263830b030a0ca44864185949a1aec3f0878b0486082c0c2430b8fba0c2c15f4425906e20cc526883c807f13a41f3803f08371a9c1e1c3550d5900fe1e1803f06aa23b21e1c8d9163a236a1b3c277121a23d4474890906360cbc1e1429586360a54542887486371afc41e80570ebe23fa14ac3d3052a0ca435b429587a60ca441987dd079e23da0b7c00f052a0f020a0c31b0eb904f6551813d154609dc0b78141040629d217dc1c105860d9c2fc42c3822a0e641e382c305f5071e54c81c688330d2c1cd807a842f148427a8217078d01ce2148072881b0d7c423440584e21efa1fcc8370d7623cc47d88cb00ee1e2a1f4c7f102e219c21f3c82306aa206a1f0c8f106aa23821e9c8370d7623ec5b087e083a30744468408b84ee231c43a883312121adc47b83d101162da21e8c83304861f721b6c9071212240c12e8abc857f21d448388330fba0db43c3425d857e241a0b6c7dd120e20cc0f68786827f10f421f87ee816b23cc1aa88e280cb231c41986b70fba23dc3c38065027d0256187825d152a05f41db80c9022a00840e380b5061e0c6c08a816d01290f361cf8b470a69068e16981a287971844311861b0bd609c404d43a5873e0e9421483ba874b0e7c1cc84d502e62aba0b7c277073e0eec21484d5074a0e64266816f04ad0d8e2fc836310c9085e0b98216878f04bc295839d00ad023e018808f10fd085e31382170c450f0e26382c086370c6c39e43bf887e29fa05aca950ba2184405a85c4812b025431340af82fa2a5402380ae82db10a41ce8a8902da12dc33186ad156219da0bbc90f11a223d43c886bf02ee23fc03b883c877721d415883b2854b013415243b7887e10ec41d41c790fe21d40e38878876b243c5ad8908876723dc35b883316c61f721ccc5c5073229fa1d5c1b105890ea62f586270ba2178c2fc8b4b0c490c3e1878874812b025441e43a790de00fc4324141873e112424d83a502e205021d2c677036a198a09ec68b0ff221bc17e813c873f08f411a8676815f02bc3ae42c3873e2924161852a837b154411d8910812f20f4313887f012b1f9402588f4809f06f41938095012e1054027408f90ea023c432439f873a05cc1cc41d3889212cc26381d30e9a277c39e439d889214ac26989590e9a090c39e40af8d16215c17e80ae8463015c11843998bd6090c2f142c3858617421cac407080223421c7c1e7148e128412c42e985d2104c1f6438b87fa116a02fc3ef00be0bc40074385820209ee19e80dd84f603721bfc4d70a6900de124803686d710fc190435d83961a5c26a435194b22cda1a6c3fd080a0d843bd4349887a10fc0658a1f104d0c2e18589de868710fc12c40cb887e10f412687450fde032c33741c586520c7c11981c5147906ce216843103650ce621e843f06c2204a059c0b315250cde21e843f06b220720e6c13508b610b41b485de818704d422d842d0f3502ce0618177016600b412181cc86430d8440c431b8e9a1744025877e861f18843ee8833009623c2185c1af16810c1e0b982fc84bb29e412e412b8256173a17fc4290a990bf62fc816f0d150bce40d8a7d0f99071e43e81c70eb90b8e08f88f8844721c43f98685014b0ff405241b5846a135422484cd098e29f2098c439026a149c28a8131044606d2047c879011e215a11dc23b0a250b3643e823510750b26473877d10361f340f68864858705b432842bd9212292443a42b7841612820e0c1c10f220ff43c3412f857a0ada039c52100e604ba15fc83303621e1a155c2ab101d0af611b823b0ff10aee474838311fd0ade3a682350eb90aae42b87bf0ede07b4467412f825e0a965ad890a8293239c0a4881a854721fc11a883c852f0a2c14b8908844f2d3402e41a5834a089a095c12b0c2d0a6e14d89d5057a274a14dc2c30576275a14cc8e9063e22d209fc11f027d0a5e1fe840311a10a4622d81e683070c8c0c140d58782035401a412b82561014299428b87fe0ff44634287801e06941344281885229c213fc947149a242a13ec3b7065209c4464427b85da028a13bc43d087e20b2134c227001d095621e843f1049093621e843f1055092e4878ad5121108c647486bf11fe2c6441e422785c60fc2111c4f114990886310836311c1085e526862084030bac1cc41d184e223a2079c94b132203cc4b741cb839610041ff83fd0ecd072e0e58785080e23120e5c403080a) (ReplayFast.packedGroup 6 0x20421480ab0faa1f5c3f0866306662c741d6832c815702ac0308aa301660424030811f0262032c4354131823e10a4199839706260dc41d6824310f102ae03080ab0e3d020647b80810e4904861c1806104ee20dc416882310660ccc2b3883c82131a2c35686bb06660b0459440cb82e212f2055c4290e521c6431d83ad015502ce47d86b310de1c7c0cc824302e20892051c8f70e4a20cc040c6b712061f7408f82d710e901de0088073010201da04ac4030e0d02060b2842701021eb41b48359035a10e42ed865d0f9e149c06b8387092e0a1420187b68103059404084390a4e12fc1b2836906b2005c0908095087e028c1c08135080602cc2f9884b01ae0a12059c01d00b6047c35540a391d60074433409582422cfc2f4881d1042035c21e8529050a100c402408186b21bd40908633047e1b9203bc01100e601dc040835910d2207c00e88ee81030d643e8407786b21c5a039c18f0845018603087d508661f82030c435086e23ca010c73d0f1610d40bb4011833e00840088061000e06fc0e38073128a0404117820b018901ce00382c50852071c1ec83b709920454551844d03620a5429d818b09d21bbc38c8b1d0c75018600881150042069401a806105ca08bc02783ef00621024350813704ee07040408367047606c2008c011000e2a541db80210ed60454162842900e614d41338a1d055609c4164834109560252008c1150042067c10983d900ee028c0308011016609ec0988b27021102ce00881cb07b204540b2827b0d2e24cc09a40118436004203bc02101660192010c021007e061c10c821d032601dc0038a3b019501de4a88286807f0ef45b383c0804301dc0c38219007e001c01080cb87a6012201fc077030e04544a88035019a0bb417d80cb007d0bee03b8231843a0cf203bc0d500420314003804784160bea010c047020203441a0821b0041011e0038077008e08c206ac3bd0782035414783dc8847254406883c087f70cbc45c4047872a011a12ac03110ea1bfc3fc8865087e09521a6c20702390bee003897285870cdc43e420b95c20524077842b069903762038854815f0bec36684070e11008610980d701ba001c1db8aad012e05044cb80c9004202bc54a82c30416247a06ec10101b908c600387e310fa08c435e40cb82ca032a1fcc4550d4d0e46232875c86b71d6c3a5878916521cea09bc1150d4204dc1ad40a18e9a10fc050435d8d6e05c443a435b82ca0d0c09a41778e7a1e2c3a6851b09fa2b5a048c091070e0e44387412d8e7a1e2c227876e808f2a54023817706b60ec420583370e7a04b43b7435b808e0fe219bc2090816107428785110a0e13cc2818ad70f3909f61ad871880ef011c03b425586ba1d72098c3d90062061c0e58697026225cc1f3843f0a4213d4084825511d209f448441318d2e072c0b28933026102ce0b2833701650f4e1e988e908560db21e9c3d30eba21e43fc844710f90f4e5568ae10426083409d836b923e0d3212ac3950d2e083412a813a82a3054420083ff0e6a1d0400e875080ef01dc367404980921cba1aec7a910f221ac21a83ad08b229520dbc72d0e4a18ec1c68b5a8143045439e874d0ca202843ae41858236042638c83550e2903be328820701dd031600381b70e5a1bfc3678ae107f60422008c0c507b2084c08a801103820dac19e8ae1030a21d443287a910f221ac3fc887f065e10d421f8566830b00c457081c107a60af41e3818514a6062c106874d023a1942008c35d067a0a4c0b284390a5e134c29384a507b2291c25f8427042604541e9802f03ce13bc12c801113d10f4e21f892b041a081c3a5435d867a046a062c1150396031454a836b067a00c44b983e7087e0d7428f82bd096e13b405a8b2914aa1cf21b5c7250dfe18ec37780430a1103161ec81650872149c062836b067a0a4a1b5c4270396084c08a833d0d2e0d7424b836b12560834104873e818b059421c852d08be149c21381cb018a0cf434b84970dc60d54372439d800e1ea443c887f15ae21f21a6c007076e2ab422e4255805e0e54106817114320a6418f83551171031631786390c52031431640e5875a039203bc71f0c760e1c03b40ef8cee198c07786bc80ef1c7c396863b0e321bbc03b870a846320ec47e8453121506c623286ce82131cb438a86dd0dde06c421583cc810309dc43788750dfe1d7443c886b10fe0ccc214808080cb09dc03288750dfe1d7434588570852062c084820910fd019655181c104ee0454032842908920f1c23084c702e20f4c31d86771652198a040c18b010104de1a6817a8023090c02d8a21049e04dc00840b3822a072c0598134842310e409a8527087a108c21f825509e2204c4898806807f00fc0eac8ff157608c201fc03f0eba100401d403f8d4208441068465080200fc09dc6a70cee198c2158b34807f100413b86a1022a1154215803f0a420e7409d81d488cb1cf43c5874d0ca2114c3c042118e2a18ec36786ef008610ac200811c80931cb439486cf0dde010c108403b84ee21bc432868b10d61fe4024842b0075118e215845d82e20f1a065c697022a10e429784d3019604d40178457880213ba22ac8db0f9a238c38a881b08a7047c16b444f88160ec4096444d8e3e1f5c47d882d0f0223f40cc81b113350e561ca876f07fe1e42223c20904210eee21e843f0dcd)) (q (ReplayFast.packedGroup 6 0x1bfc2008243071a05c4207891502be248a01dc011018625fc01d8091022a040c08e887710c621b434487f71502047c29384bf09ca08cc18681af05b60fc208ec1e1086210e4292852f096a134c1ad88871446090c1854103818612ec05a81fc818700ec0488427022a00540618103099e147c21f874b0fee05fc33a4103884e129425c8a8106b620d435c834d10ed030e01d8091039602d406e80c3029d037639d84070f79030e218802f04860c82048c1150dfa1bb436d823f0c7100ee0088a5b0076084c08a83490186037404886a1153e12ac25d80b504560f6c3b940dd818600ec20083fd01ba24fc08a85530a5e134c08183610ea5040e1068257049e090c0b8863c81bb12ac25d80b50bfd030e01d8349022a00b4060c1510123024405a8053884e147c25281b3087100b6081802d167e00740294091884e147c2528553026a108421681c90502062c39c403b8022296c01d80910186065a01dc11500761004049843f0182030c062c45b0da9030e25584bb016a08ac0be85ad07b62642060c11500761004049843f018602d4060837a8187109c2008093087e1124263851f09da030437d81570de2071437c40c1884e100426a850f13c2116c18f86d2816b254406882310781024e59f86e7009f10f4061403b822a1b1431486c1047e1b0a017c4390a4a14bc25a84d306b6221c06e40118182013c00880b507cd0046060804f15c200ec008802f0062024c1db827f0242032422484d3018a21fc02b8a5304a103161db803115c206c408e886510ea1ea4062886a823b00c4570820d0203047409d409380622b8420883ef0ae206bc0c2829707ce10fc4b983cd0fca10fc10683cd147a0c7c3df402f809e00bc09e8010809f03041c180c1005e0c5c008804f04fe0edc0b3842901261afc43f805714fd024e060803b0202024c0b28a948127004401780c1009e0c5c1db827f0192059c21481b101262d6a0b3c31709560c3a064c6ef0cee2c4c41e88330ff205c4548403b818203241f3803b016b08e420d403b802200bc06080c907ce29cc13b8aa303aa04f401883e107fa14d401d80b509c6083409d81ad0212047c1cf413d82820d5a064c0c10706032206bc6dd023618ea064c0c1002200bc0278167062e05dc214827f04ee2a8c22484c7063606c456a8b5b030e099c1a080c901ae04f20d8c17b10f906b638f81090fad05ee35e872d02121f8a0bbc6b70fba23dc08f80cb10e9059e0608011005e013c18b827f04ee2a8c3ce8823107620b44198437066610a41d789ee82371bfc1e7871e8183001c008841107de06bc060811b13ce291c106838e82c710c4108414187ae2cc2060c011000e013e20883ef03f22654060804f07a9048601883b70e5a1b7438c87150e4a03161d7846c816b1c6431d81210e3d02860fa83d703e5011e1f783ed07ae07e41f5402f805e004405a80a1008e0312090c39705a102860178011016a0454208835107ee0f540b383d7058e00c40e0804b0ae20614050883d0d7e015c1df887e81430704018821301420824090843f124a206c590880e824300c40e080a104122b8408a8521057a28f427a829909ba09c440781210f7d02d608a800708220d441fb80b50ae21a5c0a08343052105060e583d7018102d64f3818508ae1a8421381e709de096452382091669025e1d7818b050100be01780b50956084c115817d012e05041d4827d04120c1c4c240e5810e060c49340b5800e00be008841106a20f541fb802f07be013e163833a8097013c59b402f87da01fc2bc82ae8057203c34e88cb10ae114c45f4011805e001c03083b70706012c0088ae1001602d4018827f0266135427e850f073a03943f087e30fca083401540e5800e2b841db8383028e039205ac00707062b84005818f032202d40038b1115c20edc1c180e5026e10ac43286a711d20a64106899c826f135429a84cd09fa287453e839c81cb20ec40d883d08560fd40b1400b80c20edc39687290e321c5439783b1065e10ac005404b805e0394008831704fe0184025813302ee1f843ce86630fc61f943d4840b071a04da0bbc13308520e0c13f83b702c6051c54a8aa3020205964a2822e828f10a413f84d50a3e12dc26684fd09da0e740a3842e82c70edc41b883b162620f41bf8ad680970e0c18b81b70dba1bbc38c86ff04ce012c1a080d70b9104de10681628267241c48489030fba0e9c09940e5805e001a052c7cd0fc201ce03387be805f00440528073019e00c4072806102ca0f8401780b5826e1f32017c02f07fa061421f8ae1016a2d045918383035e045c50840b5805e0ff421f8ae102ee02d411c83c282ef00bc1fe843f15c2238c35388d9075a066411c8b5f13de12dc1a38228816b148427a80b5075a159c48983fa82cb01cc1f380e580e60044067803102f6079c12c829313ce154c1fe8527071a125a052c0730022033c052803104ee0f9c1f080e5078600bc0308a730d4208e42b380b4826f0d543ea40e580c229cc47186a711b2039446d40a5802201cc06786a102ca04dc21f817b052602944f3413780e60962098c18f007d033e2a2818f07820ef406783dc8243215c385869d0213090c4ec40b387f22192033c27100cd02ae19881ce8103100c1fe87bc80ef100c1fe809510aa00744644073870a00440398077154609dc03083830242) (ReplayFast.packedGroup 6 0x4402a887f0056001a02dc7a31211015601d89e5002a004401580070fca20f435f804f8196045c08f89db11fd00ae208802d07da00ac1ea403b802a004402783830076010c1db808b04fe01543fc868b0dfe21f443a84291532025c22485350a421d7426384e30162016c432806b14b621ba035c11f04660f8c186405b895612ec115817d05fa041a02ac08b05ee013c01d8011002a010c13f83b707060324046803115c205ec26a8449099a143c24d84c700b6083409d81090ae61f743e68171012e094c5ad8ad5147a1074122824704ea09b40c4831d064a01ac02a831080b71b7406b809d00b502361c184ab097608ac0be83df126226440b983988117004400a803b0086013c1c1808b0d1621f443a885707262d6c133827104de21940478846811700ec027828b0022005402183b707062a54064808b0062147c0bd84ed011a083409d81090f7e1f7459e87cc811b2a541c18449098e296c06b408b80220054027803b0086296c1c1808b08520d741d9408b87060edc14580c9011a083454a84d50a3e05ec045850f09da107c28e818304ce023e19f822c811b0a2c36e863b0e4a090c3d14043882200b459c403b802a010c01d8a6b132e181201dc04f00860054008803b03b22b9a01dc04f0086164401d80150022034423886ff011a08243ae4043809e00ec021808f132e0644105408f80860834027803b076e00541c1801116222a5404781d9031e0f042a2818301a2107c51e850f0a2e10ac25f84d305e5023e106808d84262a5458883b7070607640724075876e27cc21581488087013c2b080150022010c0ec818f07821c0c068835f0e2900ee00a8011082200b41f6803b07a9013e00a8011000e104401683d516720fb401dc02b055a10441f9800f032605ba016c41103f20fba015c2ef073603fc52889da802b00541c18091002a0e0c01d80110056064403a802d10ea1fe443c87a90dfe10a41fe843f075a10d44f7814712fe0234437833110c900b60088015007600ac03a8191070600b41db827f0192013c099842902f614840588ad50816061c09b87e080eb296c551404f8e5218ec3968725071a102c21480b10a4100b6008803b005600541c1897f02622a8c13b80a308520ff422480c9098e035c106808d020100ae02780150056215c34583930f5221e421a86ff03321fe421f8383002221d41d6808f009a2d7c13384fd078a0cfc150816880570054008802d009e08341c1828b00561e7433187bf0fba10fc1c980748057083452d8a9505160e0c13b80a3005601d618f8ac0805b005400886dd0e16013c31d83930dde10fc1c1872508522da450e8a5b0235005601d8011084e001c0168093002a25fc098808d00ea21dc3fb887310da218c2168a81075a038203ac1e1086210e42938525097e12d41908b2900b60b8c35c4015812600b44f28011009e005443b87a70fee21cc0ba842d087e01dc09a401593ca005405980a90fbe1ef43ed842d00e902a6218845b0872166c05440b394b60932054c831165201dc480408181021f6a049c02d13ca001c00886fd0dda1b6c31c809312fe2d9438e4093805a1bb421f86390db61c9c4f2804f0e121c8c1c980950a5100b6003803b0022024c01680a912fe04c409f8a9f011a02cc1a28431027204d2059c3fd12cd023609883d9095612ec115819f003602345768999031a075c13440a9805a024c01d8011009e0f6405a8a9314b6067c09f80b304b6087c054831f086211fc11182031506061c53b81a8816702d4213851f094a154c54087a4805b024c003803b00220834016897f02620f6406280ef0d4202cc09c8052816710f421f892b0f32257405940ef895612ec115817d033e006c4c8899905621b2408840c5841a11141fe81c9087214bc269824f04ae0fa40b882430cc100b60498011005a1a5c027801d0272014c52d8338809f033c01d402d812600ec0088a5b033e033c01683d9003a0314054804f087e12ac0e6404f809e1e62062c20d086211fc059845b063e096a059c43d087e24740cc8826803b0ffc1fe8809118200743dd40938076024c36886df0c5a0e3421f823901661bc4098838b0df102ce1ff845a8127001c01d8011016603bc4bf813107b2040c25586a1022a0ff4049843f0189045605986e90dae1c6c5b28636820708ac0be85ad132103be07783ff032e02cc213801114b6024c21f845b0a3e2a8436c40ef81661b84317823f0da502d61ff83fd109d02ce11a823d0c5501961ff8706807700ec00380650f221f9441e872f10fe294c48782070755019601d8007155a010c032887905861d72032c0110076001c0218213041a082c07784ab14b608ac551836a8077045401d80650123015c48687e5107a1cbc43f8a5316b9019601d81150022010c048806512fe2a8c13b8391041202cc3fc868b10de047c05a886508560f941d08a3c816b00444bf803b095612ec05a82b6816700ec021801100ca25fc1c882091546024408180b30275040e01d8043002201944bf8391041209dc5518091095602d41d24065802200ec02180910426045454a80650ff221e43ae87a910ae10fc061c19904120c7c51e819f122d019601d8043041a00440488a9500ca04ec52d80b3816609dc23140658076004452d80b500c902461ca840112fe0e42021c2130d9e1b74377863b0086))) (q (q (ReplayFast.packedGroup 6 0x1c9411a8271030a11a4021814a80af083402b83a713e5015e5ad8a3d063e233a025c02f0056010c025404d802227fc004402f8056007413b8011140a01345358191157e04bc0178aad00ae21fc37f8865108e1d7421583231585015e0088009003a00ac502804d14d6034c0c8802f155a2afc13b814908560f1c0b580f7029900be0088009005e0136008802b140a0074552804d10fe1bfc432842b00ae0504206405790ae0c7c1ff8277025e2b0c3ae404d803a00440158aa5140a09dc0268141031e009c58882f500ae016c474835f1155016e58880870306083420f845f00b610ac49a88db116a0b74473405b954a09dc2908015046a109202bc6dd0dde1c5421581b4809b0074097839500222a945028277009a1cbc02b88e90f2210ac547404d803a00440048aa5140a09dc069805b041a0132031c42b105a20ec19883a306dd01360978395154a09dc0328069085614d451e8a1d063e0aaa015c01d04ee004400480d30056019c026887f10f221bc3d48875075a10d421483fd070227fc43283310a32137c2b384e904ce029c097404d80e62afc0268031107a1f9439788ff121a23a44848b29086a0cc41d6851b096d013603980d304ee03c4010c03107b2084c0e0812f057a016c02c83c70a4208341d6804d02d613d422f8961002a27cc51e8281029a295420e8205066a054c056818900c6159401083090372074a039c0d303b5019e008800901a600ac1a5801d04ee06444cb8abf00ce21fc43c86ff0eba100419b843b10f9019e4cb819101a6084c035805b00b208340338073085624a43e681490302230a039c20d025e0f1c29a852102d612d422f814d083a018c204840b03a606bc1f7805480cf0d2c21d8aac8057007413b8009002201cc14b806710f221bc3d4885710ea0eb421a842913fe2194198802a80cf01cc00e829704ee00240088aa500ee01e4033829711a223a448482710101019e018820d002a019c11a880f106e20cc138808a80cf00c400a89f307a20294121880f00ce20da03cc03100f21c9203bcaa507b20a5c13b80d30682099c03b80818546243417f890880ef2a9413b8077041a020c0408235101e20dc419808b863e253c49b4081954a09dc0404083885224a43ee890312ba066448d408193e628f41e8831f0a9a232a03bc7290dde026c3924073803a033c0978395042609dc552807310fe21e43d486ff10ae030c3ae40738022002406980cf003a014c5528277072a04bc035805b00b201a4032842b0a6a06f425a840b00ab015441d4059906e1f8447180590f1501ae3f2872f00ae24343c88887140212c2034c12f072a2a9413b806508560f1c29a81bd02d6138c50e840907da0fbc16d81af03a62b940318331028a0dd2032c81b0f9a1df414c824309a1016e36e86ef0e2a1b3c02cc24308562922029ca05002100760088009000e0074017c0d3069603c421d401d800e0074013c411005a027c1ea401d801203ac008802713fe00bc562801d0672109c21c85270a4a12d44b3837b00a60d8442f87eb0f42216c2738a83075a066413582730312146c11480c70b0e0ccc0ac405390a221340558848805f00bc19c88ad00a608d4190812708620194106847f06c20dda00ec05b003a1e7c3fb807710e500be22284410886016c00e80a90101009e00880cf051a22b4013813f005e03ec029402f815e05440a740278022033c109828d115a067c017805901f6014c21e843f049a1d1418c8827004e1e6202cc3730776014a017c007088a110405780c101ba10c40178243101a101c3a540558fc62ca448540098022002400980fd045a000a00ac81b166a1f32009c22b0082036c08c8559050606ac12f81a6801300440048059105208ac0cf801507b209fc4988055140a2afc035807300e201a410e801280e708ac1ec893104262c9410b406b8e521b7437786ff0e2a1c7c396823503fd015611580150022002402c83d9126209fc414805d154a006c1b1822100f2070c1e5820d169e08d459982a5147a090c4c480730531006e02080db023206ac12f80870036055200ac01100120164414822b0506033c15d8149155a0ea4097842b002a089c15c84d5145613f40c3805500910056004801104560a0c02c80cf029210ac09783a9155a0aec414801509aa13f402ac39d02e60f1a01dc22b00220a0c0014009809e08ac0088009082200b402183d507e60ab415c40098022013c02a822b001209dc02e8abf007600c4041806b034a085c0c38050810700c41ec8abf04ee08ac1b1822103860f2c03c820d136e07dc10a8083017a02ec07380f280f31ca4377870b0e2a08d40334009845600440cf804f00aa002401d83d903d2253430b401d803a02d2004c22b0022013c02a803b0012089c03581a500a2061c0d9812a80d701c40d5800d060201a405f821d03c90026456805b03d200240b1823500cb0d84371405b812a0194391403b8022013c1158951019e00ec0d0803480ab08ac02080db067615640d580ed04be09841a9844b07d9013e0088a05000500ee09881a5057100ae13884de802b0edc39486dd0dde1cb438a871f02961b3c21a83b108560cc403c40118022005401d89e50056010c00383b704fe015c35f805b10fd00ae01d89e5002200ac3f2883d0d7e013c43f402b802a00ac4cb8a6b00760492015c03b002a) (ReplayFast.packedGroup 5 0x2e004801100020e6c00184c501a60d2c574800f02260d3c0228a31029a009405b82d8800b033406a40018022000c069834b0016014c009800506ae00540008019031a07ca00cc0010022000c00580530026001400a835701a60d2c5178a07054e0aa4007806d02b607740ce81ea8003004400180090016014c0098005002a0d5c0698aef01d20d2c55c8019031a003c153821901ea0b3c000826507aa0b9c20b809880330044001800901a62bbc00580e91572014c0098005002a0d5c1a58019042a07c400d82d305960df4086814303c500660ef81e5003201b40f7401b833a2b8c1ea401983f22cac1ea4015800e061404483e7076e00c40308973026608d40a380a4800b004400480030016034c1a580050eee104417583ef00be06ec036815a800b0044001800b002600241ec801501a60d2c57780e9157200341f783ed00be06ec1318005003d005e0c68046802b004c00883d90336021c00b829b056a0ba4159401380a6002c06c83568017004c029800b000e022401882bf025e0edc55b83e7024225cc224801d09a6010c1b6400b8026014c008800301a60d2c00580a106ad002e0038089025e002c0038089156e0054003812f076e0524215836d0a6a148425a84d708be0e7402a803300b1004e00480110006034c57780e90696014c00981cb00622ae4006801907ee00b41ea83df059604340b5801b01120f9c21f83c712e5006e07d8259148e2d0c0f3401984260f640c283570032048c14e82d5008a065200cc0d315d2067c239810b0031004e02980410022002400180d306962bbc0748ab9001a0bc41f6805f019a021414783c0801b1054209809880070024008802f001a00d400d80110026000a00dc01100760f64113822b0036000a006c0110012017411581ab001a011e03d844b00bd01062088777008e0abc03f4035898a0e6c0d1402f802208ac020800900060e6c09480e7069d009e15c82ed0069007655687150efa239c11b8096802b1e44096878e8013004400480d3002a03c400a8011001200bc00e8277038204bc039803100962afc15f84d50a6a133450e82c9004e0db4021875d012e21f2021c12f041a00ac01c80970e7a090c03a403980721f8a015c74d012e20ea013c6dd0dde1bfc36781ed0e590056015802f003a0a5c552804d0086009c00a887f10de215c43a886510fa0c7c16e827105f2138459e4015954a0054151890903a20ed200ac297041a005411a82cd101e206c419831f129e2cf200ac20d00622a9413b8057154a00c413b84d5099a005412b805b00c6203a02dc031002a2ccc1e882430809010e01882770e5e1bbc37f870b0e2a)) (q (ReplayFast.packedGroup 4 0x9240cf800d030e2bcc066803707b208640c6821315da0122006c011000a034c00080090006131417082490736002e574800f020a0a7a002c00900060e6c07c4003802200040048005009e034c577834b0006290c074803d031a003c10c820f021d000e001800b030e00344bc81850062001c556812f076e052412e838909aa2b5401584cd007221f2006c0110012013c0698aef000a000453583c8801700440008009009e034c1a5800504820d5c069834b041e003c0378045051100160088001001200140388227009e034c5048a43007a0634180800f05c20c0c1bc827906290016008804f000600140c3800b140a001c0b68429025e0edc19482550712092a005c01101a60d2c000815d03260044000800907ba0ee4069834b0432003c07a82e105960992002c003000e0edc008804f01a60d2c0008241007e09540a4806b07120082001c0010022002411380030456034c21d4003844e2d040d2802700a206540b0802909ed00060048001098a0e6c4ed800300fa02e2001c0010012131405c800100120044001800501a6033c1ec84c506960bb400b800a800b0024000839b098a001405c8b37064e03fa002c0010012131405c8009002200041cd8003098a034c1a58aef04020bb400283d900161064011817901be003422881fb07dd) (ReplayFast.packedGroup 1 0x4400280d30012000c1cd8001098a0b8416f8249000e002c01b80e3053e01bc0bc83050a6e0caa005c0d30015001e0048001000625fc00384c505c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17322 : (runProg 6 (evenMask 217) (s17322,get4 s17322 0) p17322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h44 h48 h52 h64 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s17322 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5530 u93 93) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1174 71),(R u62 Z2787 62),Z4845⟩,⟨⟨(R u71 Z319 71),Z5653,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1744,Z3415,(R Z4983 u96 96)⟩,⟨⟨Z575,(R Z5854 u120 120),Z575,Z575⟩,(R (R Z1974 u110 110) u118 118),Z3789,(R Z5128 u84 84)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7400,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u62 (R u48 Z2351 48) 62),(R Z4392 u93 93),(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5554 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),(R u57 Z2939 57),(R Z4892 u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z5695 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1765,Z3501,Z5013⟩,⟨⟨Z615,(R Z6495 u28 28),Z615,Z615⟩,Z2046,Z3841,(R Z5179 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z7581,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u48 (R u44 Z2459 44) 48),(R Z4578 u120 120),(R (R Z5433 u91 91) u96 96)⟩⟩,⟨⟨⟨Z162,(R Z5592 u96 96),Z162,Z162⟩,Z1553,(R u62 Z3181 62),Z4925⟩,⟨⟨(R u1 Z389 1),Z5738,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u44 Z1827 44),Z3593,(R (R Z5058 u84 84) u91 91)⟩,⟨⟨Z678,(R Z6804 u52 52),Z678,Z678⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3879,(R Z5224 u93 93)⟩,⟨⟨(R (R Z1075 u81 81) u93 93),(R Z7740 u28 28),(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z4746,(R Z5464 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5613 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1692 65),Z3339,(R Z4960 u91 91)⟩,⟨⟨Z503,(R Z5777 u124 124),Z503,Z503⟩,Z1902,Z3677,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z7126 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u48 (R u44 Z2254 44) 48),(R (R Z4184 u84 84) u124 124),(R Z5256 u124 124)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2726,(R Z4809 u91 91),(R (R Z5501 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5536 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1195,Z2825,Z4850⟩,⟨⟨(R u71 Z324 71),Z5664,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1751,Z3424,(R (R Z4988 u96 96) u120 120)⟩,⟨⟨Z584,(R (R Z5860 u120 120) u124 124),Z584,Z584⟩,(R u7 Z1987 7),Z3805,(R (R Z5145 u84 84) u120 120)⟩,⟨⟨Z868,(R Z7446 u28 28),Z868,Z868⟩,(R u62 (R u48 Z2360 48) 62),(R Z4432 u96 96),(R Z5304 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5562 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1365 u25 25) u28 28),(R u62 (R u57 Z2970 57) 62),(R Z4904 u84 84)⟩,⟨⟨(R u7 Z341 7),(R Z5703 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1797,Z3524,Z5023⟩,⟨⟨Z629,(R Z6525 u52 52),Z629,Z629⟩,(R (R Z2080 u112 112) u120 120),Z3860,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z982,(R (R Z7595 u28 28) u52 52),Z982,Z982⟩,(R u48 Z2469 48),(R Z4702 u124 124),(R (R (R Z5441 u91 91) u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5598 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1558,(R (R u62 Z3194 62) u64 64),Z4931⟩,⟨⟨Z440,(R Z5744 u120 120),Z440,Z440⟩,Z1848,Z3613,(R Z5063 u84 84)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6843 u28 28),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u44 Z2198 44),(R Z4042 u124 124),(R Z5231 u93 93)⟩,⟨⟨Z1079,(R (R Z7752 u28 28) u52 52),Z1079,Z1079⟩,Z2646,(R (R Z4766 u84 84) u124 124),(R Z5469 u91 91)⟩⟩,⟨⟨⟨Z269,(R Z5619 u96 96),Z269,Z269⟩,Z1713,Z3353,(R Z4968 u93 93)⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R (R Z5786 u120 120) u124 124),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,Z1909,Z3739,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨(R u71 Z749 71),Z7216,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u48 (R u44 Z2261 44) 48),(R Z4322 u91 91),Z5263⟩,⟨(R u7 Z1132 7),Z2744,(R Z4817 u93 93),(R (R Z5510 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5542 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1229 u84 84) u96 96),(R u127 Z2862 127),(R Z4857 u124 124)⟩,⟨⟨(R u71 Z328 71),(R Z5669 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1755,Z3445,Z4996⟩,⟨⟨(R Z596 u108 108),Z6041,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u71 Z2007 71),Z3828,(R Z5153 u84 84)⟩,⟨⟨Z909,(R (R Z7451 u28 28) u52 52),Z909,Z909⟩,(R u62 Z2367 62),(R (R Z4464 u96 96) u124 124),(R (R Z5310 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5574 u93 93) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1470 u25 25),(R u57 Z3022 57),(R Z4911 u84 84)⟩,⟨⟨(R u71 Z361 71),Z5713,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1814,Z3531,(R Z5033 u120 120)⟩,⟨⟨Z652,(R (R Z6561 u28 28) u52 52),Z652,Z652⟩,(R u57 Z2089 57),Z3866,(R (R Z5208 u91 91) u93 93)⟩,⟨⟨Z1032,(R Z7688 u28 28),Z1032,Z1032⟩,(R u57 Z2518 57),(R Z4736 u91 91),(R (R Z5451 u91 91) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5603 u96 96),Z194,Z194⟩,(R (R Z1629 u28 28) u64 64),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z4935 u124 124)⟩,⟨⟨(R Z466 u26 26),(R (R Z5750 u120 120) u124 124),(R Z466 u26 26),(R Z466 u26 26)⟩,Z1863,Z3617,(R (R (R Z5089 u84 84) u91 91) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6936 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z2239 u105 105) u108 108) u123 123),Z4084,(R Z5236 u96 96)⟩,⟨⟨Z1098,(R Z7762 u28 28),Z1098,Z1098⟩,(R (R Z2663 u113 113) u123 123),(R Z4782 u124 124),(R Z5475 u91 91)⟩⟩,⟨⟨⟨Z293,(R Z5638 u96 96),Z293,Z293⟩,Z1729,Z3376,(R Z4973 u93 93)⟩,⟨⟨(R u44 Z550 44),(R Z5805 u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1920,Z3776,(R (R Z5116 u84 84) u96 96)⟩,⟨⟨(R u48 Z774 48),(R Z7256 u28 28),(R u48 Z774 48),(R u48 Z774 48)⟩,Z2318,(R Z4340 u91 91),Z5268⟩,⟨(R u71 Z1158 71),(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z4828 u96 96),(R (R Z5515 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5548 u93 93) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 (R u89 Z1316 89) 90),Z2888,Z4864⟩,⟨⟨(R u71 Z333 71),(R Z5678 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1759,Z3456,Z5008⟩,⟨⟨Z602,Z6407,Z602,Z602⟩,(R u71 Z2018 71),Z3833,(R (R Z5163 u84 84) u124 124)⟩,⟨⟨Z926,(R (R Z7529 u28 28) u52 52),Z926,Z926⟩,Z2438,(R Z4506 u124 124),(R (R Z5423 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5581 u93 93) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u62 Z1510 62),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4918 u84 84) u120 120)⟩,⟨⟨(R u71 Z365 71),(R Z5723 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1818,Z3575,(R Z5048 u120 120)⟩,⟨⟨Z657,Z6779,Z657,Z657⟩,(R u44 Z2151 44),Z3875,(R Z5217 u91 91)⟩,⟨⟨Z1046,(R Z7696 u28 28),Z1046,Z1046⟩,Z2602,Z4741,(R Z5456 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5608 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1659,Z3323,(R Z4955 u91 91)⟩,⟨⟨(R u90 Z483 90),(R Z5759 u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,(R Z1870 u108 108),Z3642,(R (R Z5097 u84 84) u91 91)⟩,⟨⟨(R u7 Z722 7),Z7059,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u48 (R u44 Z2248 44) 48),(R Z4116 u124 124),(R Z5243 u96 96)⟩,⟨Z1108,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4803 u91 91),(R Z5494 u91 91)⟩⟩,⟨⟨⟨Z298,(R (R Z5645 u96 96) u124 124),Z298,Z298⟩,Z1739,Z3385,(R Z4979 u96 96)⟩,⟨⟨Z557,(R Z5829 u120 120),Z557,Z557⟩,Z1945,Z3783,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z795,(R Z7353 u28 28),Z795,Z795⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z4372 u93 93) u96 96),Z5273⟩,⟨(R u71 Z1167 71),(R u62 Z2780 62),(R (R Z4836 u96 96) u124 124),(R (R (R Z5519 u93 93) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5532 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,(R u62 Z2789 62),(R Z4846 u120 120)⟩,⟨⟨(R u71 Z320 71),Z5654,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1746,Z3417,(R Z4985 u96 96)⟩,⟨⟨Z577,(R Z5855 u124 124),Z577,Z577⟩,(R (R Z1975 u110 110) u118 118),Z3792,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z7412,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R u62 Z2354 62),(R (R Z4416 u93 93) u124 124),Z5299⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5557 u93 93) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1358,(R u57 Z2942 57),(R Z4896 u124 124)⟩,⟨⟨(R u7 Z338 7),(R Z5696 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1787,Z3512,Z5015⟩,⟨⟨Z618,Z6497,Z618,Z618⟩,(R u48 Z2047 48),Z3854,(R (R Z5180 u84 84) u120 120)⟩,⟨⟨Z971,Z7583,Z971,Z971⟩,(R u48 (R u44 Z2461 44) 48),(R Z4582 u124 124),(R (R Z5437 u91 91) u96 96)⟩⟩,⟨⟨⟨Z163,(R Z5593 u96 96),Z163,Z163⟩,Z1554,(R u62 Z3191 62),Z4926⟩,⟨⟨(R u1 Z392 1),Z5739,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u44 Z1829 44),Z3594,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨Z680,Z6807,Z680,Z680⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3881,(R Z5225 u93 93)⟩,⟨⟨Z1076,(R Z7743 u28 28),Z1076,Z1076⟩,(R Z2635 u52 52),Z4747,(R Z5465 u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z5614 u96 96) u120 120),Z247,Z247⟩,(R u65 Z1698 65),Z3341,(R (R Z4964 u91 91) u124 124)⟩,⟨⟨Z514,(R Z5781 u124 124),Z514,Z514⟩,Z1903,Z3733,(R (R Z5105 u84 84) u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z7128 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u48 (R u44 Z2255 44) 48),Z4214,Z5258⟩,⟨(R (R Z1127 u94 94) u118 118),Z2735,(R (R Z4811 u91 91) u124 124),(R (R Z5504 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5538 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1197,Z2826,Z4851⟩,⟨⟨(R u71 Z325 71),Z5666,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1752,Z3425,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨Z589,(R Z5864 u124 124),Z589,Z589⟩,(R u7 Z1990 7),Z3806,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z877,(R Z7447 u28 28),Z877,Z877⟩,(R u62 (R u48 Z2362 48) 62),(R Z4434 u96 96),(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5563 u93 93) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),(R u62 (R u57 Z2971 57) 62),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u7 Z342 7),(R (R Z5705 u120 120) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1799,Z3527,Z5024⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R Z6527 u52 52),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,(R (R Z2081 u112 112) u120 120),Z3861,(R (R Z5187 u84 84) u120 120)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z7633 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u48 (R u44 Z2472 44) 48),(R (R Z4722 u120 120) u124 124),(R Z5444 u91 91)⟩⟩,⟨⟨⟨Z189,(R Z5599 u96 96),Z189,Z189⟩,(R (R (R Z1600 u91 91) u93 93) u96 96),(R u128 (R u127 Z3245 127) 128),Z4932⟩,⟨⟨(R Z461 u26 26),(R Z5745 u124 124),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1854,Z3614,(R Z5069 u84 84)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z6846 u28 28) u52 52),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2233,(R Z4068 u93 93),(R (R Z5232 u93 93) u120 120)⟩,⟨⟨Z1080,(R Z7753 u28 28),Z1080,Z1080⟩,Z2649,(R Z4771 u96 96),(R (R Z5470 u91 91) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z5623 u96 96) u124 124),Z270,Z270⟩,Z1718,Z3355,(R Z4969 u93 93)⟩,⟨⟨Z546,Z5791,Z546,Z546⟩,Z1911,Z3756,(R (R Z5111 u84 84) u93 93)⟩,⟨⟨Z758,(R Z7238 u28 28),Z758,Z758⟩,Z2295,(R Z4330 u91 91),Z5264⟩,⟨(R u7 Z1137 7),Z2761,(R (R Z4824 u93 93) u124 124),(R (R Z5511 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5543 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R u127 Z2865 127),Z4859⟩,⟨⟨(R u71 Z329 71),(R Z5670 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1756,Z3446,(R Z4999 u120 120)⟩,⟨⟨(R Z597 u108 108),Z6043,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u71 Z2010 71),Z3829,(R (R Z5154 u84 84) u120 120)⟩,⟨⟨(R u90 Z910 90),(R Z7452 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u62 Z2368 62),Z4473,(R (R (R Z5418 u91 91) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5575 u93 93) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1472 u25 25),(R u57 Z3032 57),(R Z4912 u84 84)⟩,⟨⟨(R u71 Z362 71),(R Z5714 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1815,Z3534,(R Z5034 u124 124)⟩,⟨⟨Z653,(R (R Z6563 u28 28) u52 52),Z653,Z653⟩,(R u57 Z2095 57),Z3868,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨Z1038,(R Z7690 u28 28),Z1038,Z1038⟩,(R Z2581 u52 52),(R Z4738 u96 96),(R (R Z5452 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5604 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1630 u64 64),Z3317,(R (R Z4952 u91 91) u93 93)⟩,⟨⟨(R u90 Z478 90),Z5755,(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1865 u108 108),Z3619,(R (R Z5091 u84 84) u91 91)⟩,⟨⟨(R u7 Z713 7),Z6937,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z2241 u105 105) u123 123),Z4092,(R Z5237 u96 96)⟩,⟨⟨Z1100,(R Z7801 u52 52),Z1100,Z1100⟩,(R Z2664 u123 123),(R (R Z4800 u91 91) u96 96),(R Z5476 u91 91)⟩⟩,⟨⟨⟨Z294,(R (R Z5640 u96 96) u120 120),Z294,Z294⟩,Z1731,Z3378,(R Z4975 u93 93)⟩,⟨⟨Z551,(R Z5809 u124 124),Z551,Z551⟩,Z1921,Z3778,(R (R Z5117 u84 84) u96 96)⟩,⟨⟨(R u48 Z777 48),(R Z7297 u28 28),(R u48 Z777 48),(R u48 Z777 48)⟩,Z2319,(R (R Z4361 u91 91) u124 124),Z5269⟩,⟨(R u71 Z1161 71),(R (R Z2771 u113 113) u125 125),(R Z4829 u96 96),(R (R Z5516 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5549 u93 93) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 (R u89 Z1317 89) 90),(R (R Z2899 u52 52) u64 64),(R Z4866 u124 124)⟩,⟨⟨Z334,Z5681,Z334,Z334⟩,Z1760,Z3458,(R Z5009 u120 120)⟩,⟨⟨Z603,(R Z6441 u52 52),Z603,Z603⟩,Z2030,Z3835,(R Z5166 u84 84)⟩,⟨⟨Z940,(R Z7576 u52 52),Z940,Z940⟩,(R u127 Z2439 127),Z4516,(R (R Z5426 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5582 u93 93) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u62 Z1515 62),(R u62 (R u57 Z3129 57) 62),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R u71 Z366 71),Z5727,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u44 Z1820 44),Z3579,(R Z5049 u124 124)⟩,⟨⟨Z663,Z6780,Z663,Z663⟩,(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),Z3876,(R (R Z5219 u91 91) u120 120)⟩,⟨⟨Z1053,(R Z7733 u28 28),Z1053,Z1053⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),Z4742,(R Z5458 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5609 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u1 Z1663 1),Z3328,(R Z4956 u91 91)⟩,⟨⟨(R u90 Z485 90),(R Z5766 u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1871,Z3645,(R (R (R Z5099 u84 84) u91 91) u120 120)⟩,⟨⟨(R u71 Z733 71),(R Z7072 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u48 (R u44 Z2249 44) 48),(R Z4142 u84 84),(R (R Z5244 u96 96) u120 120)⟩,⟨Z1114,(R (R Z2716 u84 84) u124 124),(R Z4804 u91 91),(R (R Z5496 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5647 u96 96) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1740,Z3390,(R Z4980 u96 96)⟩,⟨⟨(R u44 Z564 44),(R Z5830 u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1954,Z3784,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R Z805 u96 96),(R Z7357 u28 28),(R Z805 u96 96),(R Z805 u96 96)⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z4374 u93 93),(R Z5274 u120 120)⟩,⟨(R u71 Z1169 71),(R u62 Z2781 62),Z4838,(R Z5522 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5533 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1191,(R u62 Z2790 62),(R Z4847 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z5661 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1749,Z3420,(R Z4986 u96 96)⟩,⟨⟨Z578,(R Z5857 u120 120),Z578,Z578⟩,(R (R Z1976 u110 110) u118 118),Z3801,(R Z5138 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z7434 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 Z2356 62),(R Z4430 u96 96),(R Z5300 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5560 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1363 u25 25) u28 28),(R u57 (R Z2948 u25 25) 57),(R Z4899 u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z5699 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1793,Z3519,Z5017⟩,⟨⟨Z620,Z6503,Z620,Z620⟩,(R u48 Z2050 48),Z3858,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨Z973,(R Z7586 u52 52),Z973,Z973⟩,(R u48 (R u44 Z2465 44) 48),(R Z4614 u124 124),(R (R Z5438 u91 91) u96 96)⟩⟩,⟨⟨⟨Z182,(R (R Z5595 u96 96) u120 120),Z182,Z182⟩,Z1555,(R u62 Z3192 62),Z4927⟩,⟨⟨(R u1 Z398 1),(R Z5740 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u44 Z1833 44),Z3595,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R Z699 u94 94),(R Z6816 u52 52),(R Z699 u94 94),(R Z699 u94 94)⟩,Z2189,(R Z3918 u93 93),(R Z5227 u93 93)⟩,⟨⟨Z1077,(R Z7747 u28 28),Z1077,Z1077⟩,(R Z2637 u52 52),(R Z4749 u124 124),(R Z5467 u91 91)⟩⟩,⟨⟨⟨Z267,(R (R Z5615 u96 96) u124 124),Z267,Z267⟩,(R (R Z1706 u105 105) u113 113),Z3351,(R (R Z4966 u93 93) u96 96)⟩,⟨⟨Z515,(R Z5783 u120 120),Z515,Z515⟩,Z1905,Z3735,(R (R Z5106 u84 84) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z7132 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u48 (R u44 Z2259 44) 48),(R Z4245 u124 124),Z5260⟩,⟨(R (R Z1128 u94 94) u118 118),Z2740,(R Z4814 u93 93),(R (R (R Z5506 u91 91) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5539 u93 93) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1200,Z2828,Z4853⟩,⟨⟨(R u71 Z326 71),Z5667,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1753,Z3427,Z4993⟩,⟨⟨(R Z594 u108 108),(R (R Z5866 u120 120) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,(R u7 Z1993 7),Z3823,(R Z5148 u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z7448 u28 28),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u62 (R u48 Z2364 48) 62),(R Z4440 u96 96),(R Z5307 u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z5564 u93 93) u124 124),Z87,Z87⟩,Z1461,(R u57 Z3020 57),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u7 Z343 7),Z5709,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1805,Z3528,(R Z5027 u124 124)⟩,⟨⟨(R (R Z650 u73 73) u93 93),(R Z6549 u28 28),(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,(R (R Z2082 u112 112) u120 120),Z3862,(R (R Z5188 u84 84) u124 124)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z7647 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u57 Z2509 57),(R Z4733 u84 84),(R Z5445 u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5600 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1614,(R u128 (R u127 Z3246 127) 128),Z4933⟩,⟨⟨Z462,(R Z5747 u120 120),Z462,Z462⟩,Z1856,Z3615,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6892,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R (R Z2236 u105 105) u108 108) u123 123),(R Z4072 u96 96),(R (R Z5233 u93 93) u124 124)⟩,⟨⟨Z1081,(R Z7754 u28 28),Z1081,Z1081⟩,(R (R Z2660 u113 113) u123 123),Z4773,(R (R Z5471 u91 91) u124 124)⟩⟩,⟨⟨⟨Z290,(R (R Z5629 u96 96) u120 120),Z290,Z290⟩,Z1720,Z3372,(R Z4970 u93 93)⟩,⟨⟨Z547,(R Z5794 u124 124),Z547,Z547⟩,Z1914,Z3763,(R (R (R Z5112 u84 84) u93 93) u120 120)⟩,⟨⟨Z770,(R Z7252 u28 28),Z770,Z770⟩,Z2310,(R Z4332 u91 91),(R Z5265 u120 120)⟩,⟨(R u7 Z1141 7),(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z4826 u96 96),(R (R Z5512 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5545 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R u127 Z2866 127),Z4862⟩,⟨⟨(R u71 Z330 71),Z5674,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1757,Z3447,(R Z5000 u124 124)⟩,⟨⟨(R Z598 u108 108),Z6305,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u71 Z2012 71),Z3830,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R Z7499 u52 52),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,Z2401,Z4475,(R (R Z5421 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5578 u93 93) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u62 Z1504 62),(R u57 Z3033 57),(R Z4913 u84 84)⟩,⟨⟨(R u71 Z363 71),(R Z5715 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1816,Z3572,Z5043⟩,⟨⟨Z654,Z6653,Z654,Z654⟩,Z2145,Z3873,(R Z5211 u91 91)⟩,⟨⟨Z1041,(R Z7692 u28 28),Z1041,Z1041⟩,(R Z2582 u52 52),Z4739,(R Z5454 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5605 u96 96) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1631 u28 28) u64 64),Z3319,(R (R Z4953 u91 91) u96 96)⟩,⟨⟨Z479,Z5756,Z479,Z479⟩,(R Z1868 u108 108),Z3620,(R (R Z5092 u84 84) u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z6992 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u48 (R u44 Z2243 44) 48),Z4108,(R Z5241 u96 96)⟩,⟨⟨Z1102,(R Z7810 u52 52),Z1102,Z1102⟩,(R (R Z2665 u113 113) u123 123),(R Z4801 u91 91),(R (R Z5479 u91 91) u124 124)⟩⟩,⟨⟨⟨Z295,(R (R Z5641 u96 96) u124 124),Z295,Z295⟩,Z1732,Z3382,(R (R Z4976 u93 93) u120 120)⟩,⟨⟨(R u44 Z553 44),(R (R Z5814 u120 120) u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1922,Z3780,(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z779,Z7298,Z779,Z779⟩,Z2320,(R (R Z4362 u91 91) u124 124),Z5271⟩,⟨(R u71 Z1163 71),(R u62 Z2774 62),(R Z4832 u96 96),(R (R Z5517 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5551 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 (R u89 Z1322 89) 90),(R (R Z2900 u52 52) u64 64),(R Z4874 u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z5684 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1763,Z3470,(R Z5010 u124 124)⟩,⟨⟨Z605,(R Z6443 u52 52),Z605,Z605⟩,(R u48 Z2038 48),Z3837,(R (R Z5169 u84 84) u120 120)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z7578 u28 28),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,Z2440,Z4566,(R (R (R Z5429 u91 91) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5584 u93 93) u120 120) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u62 Z1516 62),(R u62 (R u57 Z3130 57) 62),(R Z4923 u93 93)⟩,⟨⟨(R u71 Z368 71),(R Z5729 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u44 Z1823 44),Z3589,(R Z5052 u124 124)⟩,⟨⟨Z675,Z6782,Z675,Z675⟩,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),Z3877,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z7734 u28 28),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),Z4743,(R (R Z5461 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5611 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u1 Z1672 1),Z3333,(R Z4957 u91 91)⟩,⟨⟨(R u90 Z486 90),Z5775,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1879,Z3647,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩,⟨⟨(R u71 Z736 71),Z7073,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u44 Z2250 44),(R Z4150 u84 84),(R (R Z5245 u96 96) u124 124)⟩,⟨(R Z1123 u94 94),(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z4807 u91 91),(R (R Z5497 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5648 u96 96) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1741,Z3412,(R Z4981 u96 96)⟩,⟨⟨Z573,(R Z5833 u124 124),Z573,Z573⟩,Z1957,Z3786,(R (R (R Z5124 u84 84) u96 96) u120 120)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z7361 u28 28),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z4382 u93 93),(R Z5275 u124 124)⟩,⟨(R u71 Z1171 71),(R u62 Z2783 62),Z4839,(R Z5526 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5534 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1193,(R u62 Z2792 62),Z4849⟩,⟨⟨(R u71 Z322 71),Z5663,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1750,Z3422,(R Z4987 u96 96)⟩,⟨⟨Z580,(R Z5858 u124 124),Z580,Z580⟩,(R u7 Z1984 7),Z3803,(R Z5142 u84 84)⟩,⟨⟨Z864,(R Z7444 u28 28),Z864,Z864⟩,(R u62 Z2358 62),(R Z4431 u96 96),(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5561 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1364 u25 25) u28 28),(R u62 (R u57 Z2966 57) 62),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z5700 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1794,Z3521,(R Z5019 u124 124)⟩,⟨⟨Z621,Z6513,Z621,Z621⟩,(R (R Z2077 u112 112) u120 120),Z3859,(R (R Z5184 u84 84) u120 120)⟩,⟨⟨Z976,(R Z7592 u28 28),Z976,Z976⟩,(R u48 (R u44 Z2467 44) 48),(R Z4644 u124 124),(R (R (R Z5440 u91 91) u96 96) u120 120)⟩⟩,⟨⟨⟨Z185,(R (R Z5596 u96 96) u124 124),Z185,Z185⟩,Z1556,(R u62 Z3193 62),Z4929⟩,⟨⟨(R u1 Z402 1),(R Z5741 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1847,Z3596,(R Z5062 u84 84)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6837 u52 52),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u44 Z2193 44),Z4014,(R Z5230 u93 93)⟩,⟨⟨Z1078,(R Z7749 u28 28),Z1078,Z1078⟩,Z2645,(R (R Z4755 u84 84) u96 96),(R Z5468 u91 91)⟩⟩,⟨⟨⟨Z268,(R Z5617 u96 96),Z268,Z268⟩,Z1712,Z3352,(R Z4967 u93 93)⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R Z5784 u124 124),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1908,Z3737,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z7192 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u48 (R u44 Z2260 44) 48),(R (R Z4316 u91 91) u93 93),Z5262⟩,⟨Z1129,Z2741,(R Z4816 u93 93),(R (R Z5509 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z5540 u93 93) u124 124),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,Z1202,Z2832,Z4855⟩,⟨⟨(R u71 Z327 71),Z5668,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1754,Z3441,Z4994⟩,⟨⟨(R Z595 u108 108),(R (R Z5869 u120 120) u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,(R u7 Z1996 7),Z3827,(R Z5149 u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z7450 u28 28),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u62 Z2365 62),(R (R Z4462 u96 96) u124 124),(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5573 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1469 u25 25),(R u57 Z3021 57),(R Z4910 u84 84)⟩,⟨⟨(R u7 Z344 7),Z5711,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1813,Z3530,Z5032⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R Z6551 u28 28),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,(R u57 Z2086 57),Z3864,(R (R (R Z5190 u84 84) u120 120) u124 124)⟩,⟨⟨Z1023,(R Z7651 u28 28),Z1023,Z1023⟩,(R u57 Z2512 57),Z4734,(R Z5448 u91 91)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5602 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R Z1628 u28 28) u64 64),(R u128 (R u127 Z3247 127) 128),(R Z4934 u120 120)⟩,⟨⟨(R Z464 u26 26),(R Z5748 u124 124),(R Z464 u26 26),(R Z464 u26 26)⟩,Z1860,Z3616,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u7 Z707 7),Z6923,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z2238 u105 105) u108 108) u123 123),Z4082,(R Z5235 u96 96)⟩,⟨⟨Z1087,(R (R Z7761 u28 28) u52 52),Z1087,Z1087⟩,(R (R Z2661 u113 113) u123 123),Z4774,(R Z5473 u91 91)⟩⟩,⟨⟨⟨Z291,(R (R Z5630 u96 96) u124 124),Z291,Z291⟩,Z1724,Z3375,(R Z4971 u93 93)⟩,⟨⟨Z548,Z5802,Z548,Z548⟩,Z1919,Z3775,(R (R (R Z5113 u84 84) u93 93) u124 124)⟩,⟨⟨(R u48 Z771 48),(R (R Z7255 u28 28) u52 52),(R u48 Z771 48),(R u48 Z771 48)⟩,Z2316,(R Z4334 u91 91),(R Z5266 u124 124)⟩,⟨(R u7 Z1143 7),(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z4827 u96 96),(R (R Z5513 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5547 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R u127 Z2869 127),Z4863⟩,⟨⟨(R u71 Z332 71),(R Z5677 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1758,Z3451,Z5002⟩,⟨⟨Z599,Z6405,Z599,Z599⟩,(R u71 Z2016 71),Z3832,(R Z5159 u84 84)⟩,⟨⟨Z917,(R Z7520 u52 52),Z917,Z917⟩,(R u48 Z2402 48),(R Z4502 u120 120),(R (R Z5422 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5579 u93 93) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u62 Z1509 62),(R u57 Z3034 57),(R Z4915 u84 84)⟩,⟨⟨(R u71 Z364 71),Z5719,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1817,Z3574,(R Z5045 u124 124)⟩,⟨⟨Z656,(R Z6754 u28 28),Z656,Z656⟩,(R u44 Z2147 44),Z3874,(R Z5212 u91 91)⟩,⟨⟨Z1044,(R (R Z7695 u28 28) u52 52),Z1044,Z1044⟩,(R Z2586 u52 52),Z4740,(R Z5455 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5606 u96 96) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1632 u28 28) u64 64),Z3321,(R Z4954 u91 91)⟩,⟨⟨(R u90 Z482 90),(R Z5758 u120 120),(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1869 u108 108),Z3641,(R (R Z5096 u84 84) u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z6996 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u48 (R u44 Z2247 44) 48),(R Z4114 u124 124),(R Z5242 u96 96)⟩,⟨⟨Z1103,(R Z7825 u52 52),Z1103,Z1103⟩,Z2695,(R Z4802 u91 91),(R (R Z5486 u91 91) u124 124)⟩⟩,⟨⟨⟨Z296,(R (R Z5644 u96 96) u120 120),Z296,Z296⟩,Z1734,Z3384,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u44 Z555 44),(R Z5826 u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,Z1924,Z3782,(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z785,(R Z7343 u28 28),Z785,Z785⟩,Z2336,(R (R Z4364 u91 91) u124 124),Z5272⟩,⟨(R u71 Z1165 71),(R u62 Z2777 62),(R Z4834 u96 96),(R (R (R Z5518 u93 93) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5553 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z1328 90),(R (R Z2904 u52 52) u64 64),Z4890⟩,⟨⟨(R u7 Z336 7),(R Z5685 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1764,Z3471,Z5012⟩,⟨⟨Z609,(R Z6493 u28 28),Z609,Z609⟩,(R u48 Z2044 48),Z3840,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),Z7580,(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,(R Z2449 u112 112),Z4570,(R (R Z5432 u91 91) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5588 u96 96),Z141,Z141⟩,(R u62 Z1520 62),(R u62 (R u57 Z3131 57) 62),(R Z4924 u96 96)⟩,⟨⟨(R u71 Z370 71),(R Z5730 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1825,Z3591,(R (R Z5054 u120 120) u124 124)⟩,⟨⟨Z676,(R Z6783 u28 28),Z676,Z676⟩,(R (R (R Z2186 u105 105) u108 108) u122 122),Z3878,(R (R Z5222 u93 93) u96 96)⟩,⟨⟨(R (R Z1074 u81 81) u93 93),(R Z7736 u28 28),(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,(R (R Z2610 u113 113) u122 122),Z4745,(R (R Z5462 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5612 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1689 65),Z3335,(R Z4958 u91 91)⟩,⟨⟨Z493,(R Z5776 u120 120),Z493,Z493⟩,Z1899,Z3651,(R (R (R Z5102 u84 84) u93 93) u96 96)⟩,⟨⟨(R u71 Z739 71),Z7096,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u48 (R u44 Z2253 44) 48),(R (R Z4182 u84 84) u124 124),Z5248⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z4808 u91 91),(R (R Z5500 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1743,Z3413,(R Z4982 u96 96)⟩,⟨⟨Z574,(R (R Z5835 u120 120) u124 124),Z574,Z574⟩,(R (R Z1971 u110 110) u118 118),Z3787,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z7398,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R (R Z2347 u105 105) u125 125),(R Z4384 u93 93),(R Z5283 u124 124)⟩,⟨(R u71 Z1172 71),(R u62 Z2786 62),Z4843,(R (R Z5529 u93 93) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17322 ok17322)
