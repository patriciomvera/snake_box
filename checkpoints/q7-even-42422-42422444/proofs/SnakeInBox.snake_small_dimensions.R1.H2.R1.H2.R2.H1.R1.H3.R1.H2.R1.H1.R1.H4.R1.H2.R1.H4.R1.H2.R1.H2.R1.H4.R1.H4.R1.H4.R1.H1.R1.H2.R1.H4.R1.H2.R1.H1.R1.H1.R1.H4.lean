import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 9150566931048665137180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 1130491476527284232) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175145189) (lf 8560262109091584475156) (lf 16175145189) (lf 16175145189))) (node (node (lf 112160656171140) (lf 954846689523597323) (lf 112160656171140) (lf 112160656171140)) (node (lf 1062946280693907596) (lf 136350985551916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 1130500273559961622) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464106941382832) (lf 8560289168072744091736) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159251) (lf 16107044875) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115739) (lf 9150539925943575281722) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368537) (lf 1130507971483648042) (lf 14564368537) (lf 14564368537)) (lf 25502367804)) (node (node (lf 88521223348365) (lf 8634085116382599184408) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 126458065109076) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 8560009900915381501960) (lf 15504023779) (lf 15504023779)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 6863008545114027376684) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301387) (lf 1130488178260787212) (lf 121510062301387) (lf 121510062301387)) (node (lf 130307900137643) (lf 8560289131788860375062) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 981879282806915083) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 112162400469046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406036) (lf 1130507970409906202) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007219)) (node (node (lf 1677893641) (lf 8412490000317058220056) (lf 1677893641) (lf 1677893641)) (node (lf 4094124061) (lf 126456320278586) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 1130511271360757822) (lf 122610245001371) (lf 122610245001371)) (lf 2105569)) (node (node (lf 999903581619568790) (lf 136349643374616) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12027736546106338197510) (lf 8486529212276024311894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603338648727093284) (lf 7305577262904345001996) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3457387) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 9150422824656682041388) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 1103503963892465676) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 7969876233336327274528) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 954875276826345483) (lf 14161240211) (lf 14161240211)) (node (lf 499763) (lf 8265123229802647207990) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 1130511269347491872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147495)) (node (node (lf 1269787) (lf 7822257240352062128152) (lf 1269787) (lf 1269787)) (node (lf 17248428193) (lf 8855464088253328293964) (lf 17248428193) (lf 17248428193)) (node (lf 1826911) (lf 1130522267282505802) (lf 1826911) (lf 1826911)) (lf 3260681)) (node (node (lf 2886000675) (lf 8043600157037493141532) (lf 2886000675) (lf 2886000675)) (node (lf 15638143175) (lf 126458467762266) (lf 15638143175) (lf 15638143175)) (node (lf 135805726957799) (lf 7453232280287582666764) (lf 135805726957799) (lf 135805726957799)) (lf 3309887))) (node (node (node (lf 1253513) (lf 3424633) (lf 1253513) (lf 1253513)) (node (lf 26941055082509) (lf 8634058105779951190060) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 1103490770289606676) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 8560199070791429079082) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822122132367603810436) (lf 1053962166686400523) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 8634112154473037873206) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 936838890701586468) (lf 66526963769369) (lf 66526963769369)) (lf 8121032793)) (node (node (lf 14698111123) (lf 8634031073187070640152) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 9150548947436481200212) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 5903624711100845686792) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293463)) (node (node (lf 6778298403) (lf 7822338307344378200092) (lf 6778298403) (lf 6778298403)) (node (lf 1044953874094915720) (lf 9150639028225121796196) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 66528037642341) (lf 7674566191972782178324) (lf 66528037642341) (lf 66528037642341)) (lf 3440973)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 8634103132980131954716) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053962173263995074) (lf 1130507969201946632) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16712081641) (lf 6493974572352735019030) (lf 16712081641) (lf 16712081641))) (node (node (lf 139275) (lf 1080947480969019403) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8486340043499488362550) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1130514567211335702) (lf 46734814781461) (lf 46734814781461)) (lf 974931)) (node (node (lf 963870386017198226) (lf 7895909108658213191704) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665754) (lf 9150548933142830039098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 1130517867088445482) (lf 16711884953) (lf 16711884953)) (lf 2105589)) (node (node (lf 990878240020267148) (lf 8486529178191163850776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369609413) (lf 131955623329876) (lf 15369609413) (lf 15369609413)) (node (lf 15772475619) (lf 8560262102494514708488) (lf 15772475619) (lf 15772475619)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (node (lf 127555161342088) (lf 8264961094718503436332) (lf 127555161342088) (lf 127555161342088)) (node (lf 112713566560397) (lf 747674512212148236) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234498218) (lf 7969714100451206758426) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5436219409) (lf 1080958476085461003) (lf 5436219409) (lf 5436219409)) (node (lf 1450157) (lf 8486457137089800208438) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 1130514567479771162) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 5972959257) (lf 9150359763266782461976) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130522266477199422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3219847)) (node (node (lf 10625756950164750401552) (lf 8043555121041219354652) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14430036163) (lf 9150621006130030886998) (lf 14430036163) (lf 14430036163)) (node (lf 9003074085041039229124) (lf 8191020978444014092300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473717))) (node (node (node (lf 73735) (lf 3211631) (lf 73735) (lf 73735)) (node (lf 102266125508770) (lf 9150503889449974857772) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989323) (lf 1130485979774369812) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 8191102056431446442020) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1946361877) (lf 1117004865827602443) (lf 1946361877) (lf 1946361877)) (node (lf 499733) (lf 119858981978166) (lf 499733) (lf 499733)) (node (lf 9076798002144061472918) (lf 1130522264463933472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798647)) (node (node (lf 50031738707987) (lf 8633913979596758794264) (lf 50031738707987) (lf 50031738707987)) (node (lf 140750240481440) (lf 8855473095452583051340) (lf 140750240481440) (lf 140750240481440)) (node (lf 1576312652513886286) (lf 1130525566220091472) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3244301)) (node (node (lf 11208532131) (lf 8633895967397272535068) (lf 11208532131) (lf 11208532131)) (node (lf 15638077637) (lf 136354072559706) (lf 15638077637) (lf 15638077637)) (node (lf 135805726941351) (lf 7453277316283856453644) (lf 135805726941351) (lf 135805726941351)) (lf 3195205))) (node (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 11068316686594672459788) (lf 9150593961442522431532) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839167571) (lf 1103500665894404116) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138960) (lf 8191291214212866113584) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954848893111279748) (lf 1117015860944044043) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1107989974220161190) (lf 9150639002936354357302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043093) (lf 1130534359360454692) (lf 136903762043093) (lf 136903762043093)) (lf 1153058410315284712)) (node (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 119860995244116) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 8781316786604770230280) (lf 123710025113761) (lf 123710025113761)) (lf 3195163)) (node (node (lf 125905692565667) (lf 8265096193911231774748) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 128658296356966) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098148) (lf 7969741118750436147220) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 15637733541) (lf 8855473069064303984668) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921869) (lf 1130522262853320712) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 8191093041535610290198) (lf 1925227) (lf 1925227))) (node (node (lf 647179) (lf 954848888546885643) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 7822338321638029361206) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 1130531059885998102) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 811091)) (node (node (lf 18143619768329) (lf 8855139800492854706200) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 9150566947541339553850) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 1130534359763107882) (lf 52232909840411) (lf 52232909840411)) (lf 2007261)) (node (node (lf 1564833) (lf 125354526933016) (lf 1564833) (lf 1564833)) (node (lf 15369543813) (lf 9150566962934502342742) (lf 15369543813) (lf 15369543813)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 9150404810258172526636) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323533) (lf 1130500272888872972) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177963) (lf 7453250302382673575962) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812127763) (lf 11543085067) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 1130525562596212762) (lf 52232641470535) (lf 52232641470535)) (lf 1859795)) (node (node (lf 119307280507029) (lf 7896026202248525037592) (lf 119307280507029) (lf 119307280507029)) (node (lf 174826577117230) (lf 8634040108973627719756) (lf 174826577117230) (lf 174826577117230)) (node (lf 14832853197) (lf 1130525565414785092) (lf 14832853197) (lf 14832853197)) (lf 3293443)) (node (node (lf 1319065) (lf 8633850931400998748188) (lf 1319065) (lf 1319065)) (node (lf 126458200121538) (lf 9150666042126304673878) (lf 126458200121538) (lf 126458200121538)) (node (lf 9003074085041038983332) (lf 6493929530858903093260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309881))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 128655344099490) (lf 9150539918246993887276) (lf 128655344099490) (lf 128655344099490)) (node (lf 7449862223) (lf 1130493676355878932) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 8781695104366632828964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 86321931657363) (lf 1026937269984591883) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 8855446061760190873654) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1130534359092019232) (lf 66526426882133) (lf 66526426882133)) (lf 16712130743)) (node (node (lf 10404369013426299748362) (lf 8412634115505134338072) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033730115) (lf 128656551526476) (lf 5033730115) (lf 5033730115)) (node (lf 15101321431) (lf 1130534362850115672) (lf 15101321431) (lf 15101321431)) (lf 3211535)) (node (node (lf 11476983971) (lf 7527109337371195686940) (lf 11476983971) (lf 11476983971)) (node (lf 15637979273) (lf 9150621011627589025888) (lf 15637979273) (lf 15637979273)) (node (lf 8781695141208057757862) (lf 8560199054298754662412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227975))) (node (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8634112148975479734316) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1130525562193559572) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 8191291225207982391364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10256777027746147745798) (lf 1117018059967332363) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653868811560468630) (lf 136351656640566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1130511269750145062) (lf 123709622509721) (lf 123709622509721)) (lf 2056315)) (node (node (lf 18143888187405) (lf 8855401009271242670104) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 9150593983432754987092) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 7674521149379438624776) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440925)) (node (node (lf 125905692565637) (lf 8855392004271011168284) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 131957099724906) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257893) (lf 8560081965106489327636) (lf 15638257893) (lf 15638257893)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 128653330300956) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104460) (lf 1130534357481406472) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13355992209000575549482) (lf 8191246163922941165590) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 2214731789) (lf 918828887084204043) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8486421108292781178934) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1130494776270176282) (lf 117112149942421) (lf 117112149942421)) (lf 2023669)) (node (node (lf 48929945346057) (lf 6862963498122637312024) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126002723126591642) (lf 9150611983537613340730) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765696388194831515674) (lf 1130517867491098672) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249018081)) (node (node (lf 1826971) (lf 8855491081263790243864) (lf 1826971) (lf 1826971)) (node (lf 125908377182341) (lf 8634085150467459645526) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789)) (lf 3506477))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8264979109117012951084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 909804098797781004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 8560262112390119358490) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 12214255623) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 8634040096878999814198) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907479) (lf 1130494776672829472) (lf 65427317907479) (lf 65427317907479)) (lf 2040053)) (node (node (lf 972865490711134356) (lf 8633895965198249279512) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564855) (lf 119860458373196) (lf 1564855) (lf 1564855)) (node (lf 15101304989) (lf 1130525565549002822) (lf 15101304989) (lf 15101304989)) (lf 3514795)) (node (node (lf 15100813465) (lf 6863008536317934354460) (lf 15100813465) (lf 15100813465)) (node (lf 13356277897) (lf 123159932829786) (lf 13356277897) (lf 13356277897)) (node (lf 57731273252903) (lf 7453178237092054122508) (lf 57731273252903) (lf 57731273252903)) (lf 3162431))) (node (node (node (lf 1188963496369373188) (lf 3424627) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055131661) (lf 8412679162496524402732) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 1130500273425743892) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16108085482) (lf 8781650069469870669862) (lf 16108085482) (lf 16108085482))) (node (node (lf 117108525703317) (lf 1053959967663112203) (lf 117108525703317) (lf 117108525703317)) (node (lf 7986405399) (lf 8634103147273783115830) (lf 7986405399) (lf 7986405399)) (node (lf 66526426882073) (lf 1130507971080994852) (lf 66526426882073) (lf 66526426882073)) (lf 1117028512710705334)) (node (node (lf 102814874558611) (lf 7896161310237346398232) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 8412679184486756958292) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 5903588682303826657288) (lf 53332690018385) (lf 53332690018385)) (lf 3326223)) (node (node (lf 15235113123) (lf 8633913981795782049820) (lf 15235113123) (lf 15235113123)) (node (lf 15638143113) (lf 131956428636256) (lf 15638143113) (lf 15638143113)) (node (lf 1908841) (lf 8781650055176219508748) (lf 1908841) (lf 1908841)) (lf 3162443))) (node (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 9150638997438796218412) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1130491477466808342) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014928) (lf 8560289158177139441734) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118207768879251) (lf 1080992560946429963) (lf 118207768879251) (lf 118207768879251)) (node (lf 991257) (lf 112162668904506) (lf 991257) (lf 991257)) (node (lf 15101272277) (lf 1130525563401519142) (lf 15101272277) (lf 15101272277)) (lf 2056427)) (node (node (lf 10478020867438799912972) (lf 9150566928849641881624) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11953940565911115702276) (lf 9150611997831264501844) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6913040483) (lf 8191047997842755108872) (lf 6913040483) (lf 6913040483)) (lf 3211553)) (node (node (lf 10846928735012479320070) (lf 8486466129995403804700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 630578722877046792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 7674755343157132083220) (lf 16712016103) (lf 16712016103)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 12282290339) (lf 119857237147676) (lf 12282290339) (lf 12282290339)) (node (lf 119860459299010) (lf 1130493675550572552) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712016101) (lf 8781623037976501747732) (lf 16712016101) (lf 16712016101))) (node (node (lf 112161729912964) (lf 1008889885857349643) (lf 112161729912964) (lf 112161729912964)) (node (lf 1062944631225090188) (lf 7527109351664846848054) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 9445818463007429755056) (lf 8781695136252470034526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429642899) (lf 6346382606463792283672) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026649) (lf 1130511270018580522) (lf 136903762026649) (lf 136903762026649)) (lf 2105595)) (node (node (lf 720662262378037388) (lf 8855446045267516456984) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 9150639019429028773972) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 7453250292487068925960) (lf 15772459235) (lf 15772459235)) (lf 3227943))) (node (node (node (lf 106663500726404) (lf 3391845) (lf 106663500726404) (lf 106663500726404)) (node (lf 127555161342116) (lf 7527091331768779194412) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912724082829) (lf 1130491476795719692) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 6125039693076896153626) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 1008900880973791243) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 7896161326730020814902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 1130511268944838682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056439)) (node (node (lf 5972893717) (lf 8486276976612030644248) (lf 5972893717) (lf 5972893717)) (node (lf 499757) (lf 9150639005135377612858) (lf 499757) (lf 499757)) (node (lf 120410684874907) (lf 1130512370872401982) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 1318945) (lf 6715389547731715719196) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 8634103164865969160278) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497681061) (lf 7453151215494289850380) (lf 130307497681061) (lf 130307497681061)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3506539) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 102266124582956) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 1130525561656688652) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 8191237162221244547104) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 963882476215304203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417829) (lf 8486484158687564480566) (lf 417829) (lf 417829)) (node (lf 8191327264458147414166) (lf 1130512368859136032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147479)) (node (node (lf 32437539397651) (lf 7896044216647034552344) (lf 32437539397651) (lf 32437539397651)) (node (lf 12752126112) (lf 9150611993433217990732) (lf 12752126112) (lf 12752126112)) (node (lf 53332690034775) (lf 1130525565817438282) (lf 53332690034775) (lf 53332690034775)) (lf 3293449)) (node (node (lf 3422871587) (lf 8264961085922410414108) (lf 3422871587) (lf 3422871587)) (node (lf 14564253833) (lf 9150639022727563657306) (lf 14564253833) (lf 14564253833)) (node (lf 131407277777095) (lf 7231889365801174908940) (lf 131407277777095) (lf 131407277777095)) (lf 3350935))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 11068316686594672508964) (lf 8855419034664868462636) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16175079633) (lf 1130512368053829652) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 8560262121186212380714) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954848893111279762) (lf 1080983764853276683) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802505322647) (lf 8855473083357955145782) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987498008) (lf 1130525563267301412) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1693419988264484952)) (node (node (lf 14698373275) (lf 8855392002071987912728) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 117661971955796) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 7674512142180183867400) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326231)) (node (node (lf 6778363941) (lf 9150503880653881835548) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766020744) (lf 128658162139236) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1621357445551800420) (lf 7969714097152671875092) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 8855464061865049227292) (lf 126456052375714) (lf 126456052375714)) (node (lf 128657491845314) (lf 1130512367248523272) (lf 128657491845314) (lf 128657491845314)) (node (lf 16712081641) (lf 7969714098252183502870) (lf 16712081641) (lf 16712081641))) (node (node (lf 385041) (lf 10200743943) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8633913996089433210934) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130517865746268182) (lf 48933972254741) (lf 48933972254741)) (lf 1007715)) (node (node (lf 1253401) (lf 8264843990133075312664) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 117660227125306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9150593986187843240088) (lf 1130522265135022122) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2105581)) (node (node (lf 990879889489035404) (lf 8634103130781108699160) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13758931077) (lf 136353669906516) (lf 13758931077) (lf 13758931077)) (node (lf 15504007363) (lf 8560289124092278980616) (lf 15504007363) (lf 15504007363)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 127555161325704) (lf 8412535047308448284716) (lf 127555161325704) (lf 127555161325704)) (node (lf 121509793849485) (lf 1130494775330652172) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023324234301610) (lf 8191075029336124031002) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 1116987273641295879) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 8634031089679745056822) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 1130517866014703642) (lf 52232775721031) (lf 52232775721031)) (lf 2056419)) (node (node (lf 5972893705) (lf 94568200896536) (lf 5972893705) (lf 5972893705)) (node (lf 34638576148527) (lf 136351925076026) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224362949183415074970) (lf 1130525565012131902) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227907)) (node (node (lf 1297089471455625232) (lf 8264916049926136627228) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15503777987) (lf 126458199326806) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229092) (lf 8559955859918876213260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506485))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 128654404575394) (lf 112161729380396) (lf 128654404575394) (lf 128654404575394)) (node (lf 7449731147) (lf 1130488178797658132) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 7453250307880231714852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46731190542357) (lf 13690830859) (lf 46731190542357) (lf 46731190542357)) (node (lf 303125) (lf 8412724203990356328502) (lf 303125) (lf 303125)) (node (lf 9076798001593970114710) (lf 1103503965234642976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986667575)) (node (node (lf 10404224881745549475850) (lf 8855274908481676066840) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17181311136) (lf 9150621000632472748108) (lf 17181311136) (lf 17181311136)) (node (lf 1576312652513853518) (lf 1130531063778312272) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3260685)) (node (node (lf 11476967587) (lf 8855256896282189807644) (lf 11476967587) (lf 11476967587)) (node (lf 14027366537) (lf 8486529217773582450784) (lf 14027366537) (lf 14027366537)) (node (lf 131407143297191) (lf 7453340366678639755276) (lf 131407143297191) (lf 131407143297191)) (lf 3227973))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 972858891627593748) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662138928) (lf 8781623053369664536624) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1237015) (lf 15033171979) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 128655075131446) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441764505) (lf 1130496976098770982) (lf 119311441764505) (lf 119311441764505)) (lf 1153058410315284696)) (node (node (lf 18143888236565) (lf 8412679151501408124952) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191888) (lf 5682272789415183171592) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244315)) (node (node (lf 11611185285) (lf 8412670146501176623132) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 131956831289446) (lf 50032947060803) (lf 50032947060803)) (node (lf 132506789404901) (lf 7453250299084138692628) (lf 132506789404901) (lf 132506789404901)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 9150620974244193681436) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 1103503963624030216) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 8560036930209727168534) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647215) (lf 1080949679992307723) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8043699250522946633782) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 1130534358420930582) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 811059)) (node (node (lf 2214797335) (lf 9150287705672744402968) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 119859250413626) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765696389844703002698) (lf 1130507971886301232) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1941725)) (node (node (lf 1826977) (lf 8855473066865280729112) (lf 1826977) (lf 1826977)) (node (lf 125908377247941) (lf 119861129461846) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 5903624713299868942348) (lf 1876069) (lf 1876069)) (lf 3375405))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 58826892337187) (lf 100067101294636) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854109071898132676) (lf 1130507969470382092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726117) (lf 8191147086930162090010) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570256915) (lf 954863182198259719) (lf 5570256915) (lf 5570256915)) (node (lf 450611) (lf 8265105215404137693238) (lf 450611) (lf 450611)) (node (lf 52232641470487) (lf 1130531060154433562) (lf 52232641470487) (lf 52232641470487)) (lf 1859763)) (node (node (lf 88520954912905) (lf 8264961083723387158552) (lf 88520954912905) (lf 88520954912905)) (node (lf 1432179320012849198) (lf 9150548943038434689100) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14832853149) (lf 1130534361507938372) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 1843361) (lf 8855211860285916020764) (lf 1843361) (lf 1843361)) (node (lf 14027382981) (lf 131955757547606) (lf 14027382981) (lf 14027382981)) (node (lf 1892455) (lf 7453160222693544607756) (lf 1892455) (lf 1892455)) (lf 3359035))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 8191246172719034187814) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108257235091) (lf 1053958868151468043) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309031) (lf 9150593966940080570422) (lf 4228309031) (lf 4228309031)) (node (lf 48934106603545) (lf 1130494776941264932) (lf 48934106603545) (lf 48934106603545)) (lf 16577781975)) (node (node (lf 10537361555) (lf 8633995044390051610648) (lf 10537361555) (lf 10537361555)) (node (lf 5570601027) (lf 9150666036628746534988) (lf 5570601027) (lf 5570601027)) (node (lf 14967070935) (lf 1130534363252768862) (lf 14967070935) (lf 14967070935)) (lf 3244303)) (node (node (lf 12013854883) (lf 7822257242551085383708) (lf 12013854883) (lf 12013854883)) (node (lf 15638143185) (lf 126458870415456) (lf 15638143185) (lf 15638143185)) (node (lf 9076843046387410583718) (lf 8781559983183671934988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260743))) (node (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 9150620983040286703660) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 1044916485665652756) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 8191327254005001420868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777044238889312262) (lf 15301640199) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 450585) (lf 8043699252721969889338) (lf 450585) (lf 450585)) (node (lf 16711885015) (lf 1130512369261789222) (lf 16711885015) (lf 16711885015)) (lf 1007723)) (node (node (lf 10478020867438799962132) (lf 9150548914451132366872) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 46734412128261) (lf 123159530176596) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397715736690848) (lf 7969669054559328321544) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3490077)) (node (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 136355146301546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 7969849205141493235732) (lf 136905372803303) (lf 136905372803303)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 15637815461) (lf 9150666010240467468316) (lf 15637815461) (lf 15637815461)) (node (lf 1495237412451287052) (lf 1103463281961631756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13355992209000575352874) (lf 8191264178321450680342) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 3288473613) (lf 954857684640038923) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8633995060882726027318) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 765696607303057434) (lf 119311307415701) (lf 119311307415701)) (lf 2056437)) (node (node (lf 5972893719) (lf 7822194189957278826520) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 125356808634426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 1130525564072607792) (lf 121510733439179) (lf 121510733439179)) (lf 2105593)) (node (node (lf 1564823) (lf 128653061865496) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 6493920523659648335884) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522861))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8486340038001930223660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 1130514566540247052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 8560289133987883630618) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 12214255627) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8855401025763917086774) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1130496975696117792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007269)) (node (node (lf 972861642219094152) (lf 8855256894083166552088) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 9150593979034708475980) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1130531063107223622) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 125358956118106) (lf 14564335815) (lf 14564335815)) (node (lf 61029808136231) (lf 6272631652368769122316) (lf 61029808136231) (lf 61029808136231)) (lf 3211583))) (node (node (node (lf 1188963496839159814) (lf 3506547) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33538124898341) (lf 9150548925446248644652) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078771728) (lf 1103486372243030036) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16108085478) (lf 7453277332776530870314) (lf 16108085478) (lf 16108085478))) (node (node (lf 117108257235077) (lf 14362001415) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 8855464076158700388406) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1130512369127571492) (lf 66526963769429) (lf 66526963769429)) (lf 2039929)) (node (node (lf 120407060603027) (lf 8265096191712208519192) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 8486466160781729382484) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 7453115184498247565320) (lf 53332690018337) (lf 53332690018337)) (lf 3162391)) (node (node (lf 8338730055520019054755) (lf 8855274910680699322396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874766020804) (lf 136354475212896) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 62129454243941) (lf 5903633724897170210836) (lf 62129454243941) (lf 62129454243941)) (lf 3195211))) (node (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 128654404042796) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698602707) (lf 1130493676490096662) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014896) (lf 8781650087062056714310) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282175639) (lf 1117021358502264843) (lf 12282175639) (lf 12282175639)) (node (lf 171531867439128) (lf 7896161328929044070458) (lf 171531867439128) (lf 171531867439128)) (node (lf 136904298930389) (lf 1130531060959739942) (lf 136904298930389) (lf 136904298930389)) (lf 2056411)) (node (node (lf 88521223397525) (lf 119856968712216) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931139) (lf 125358553464916) (lf 13758931139) (lf 13758931139)) (node (lf 7181475939) (lf 8559982879317617229832) (lf 7181475939) (lf 7181475939)) (lf 3244321)) (node (node (lf 10847144907794593103878) (lf 9150548916650155622428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 1130480481410842632) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908967) (lf 7969930269934786052116) (lf 1908967) (lf 1908967)) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 123155772080156) (lf 15503515811) (lf 15503515811)) (node (lf 128656552321218) (lf 1130494775062216712) (lf 128656552321218) (lf 128656552321218)) (node (lf 16712016101) (lf 8781695095570539806740) (lf 16712016101) (lf 16712016101))) (node (node (lf 112161730035853) (lf 1026904284635267083) (lf 112161730035853) (lf 112161730035853)) (node (lf 1062946280693858444) (lf 8043618185729653817398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1130511268676403222) (lf 1744981) (lf 1744981)) (lf 1007735)) (node (node (lf 118209782145171) (lf 6715317487938654404632) (lf 118209782145171) (lf 118209782145171)) (node (lf 32439015923739) (lf 8043744288718243676218) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 1130512369530224682) (lf 16711950553) (lf 16711950553)) (lf 2056429)) (node (node (lf 990879889489084564) (lf 9150593950447406153752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 128657088397396) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 8191264170624869285896) (lf 15369789635) (lf 15369789635)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 1044931881714614408) (lf 7822239236948668891180) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 121509793849541) (lf 738667312957390860) (lf 121509793849541) (lf 121509793849541)) (node (lf 129207851638955) (lf 6493974574551758274586) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 1026915279751708683) (lf 3288604689) (lf 3288604689)) (node (lf 1369155862660497424) (lf 8265096208204882935862) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002017000365523092) (lf 1130512368456482842) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023651)) (node (node (lf 2214797321) (lf 8633850929201975492632) (lf 2214797321) (lf 2214797321)) (node (lf 499741) (lf 128655343566906) (lf 499741) (lf 499741)) (node (lf 9224371956933029675210) (lf 1130514569895690302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3187075)) (node (node (lf 53328528777241) (lf 7527046286976412385308) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 125358687682646) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108474179749) (lf 7674512144379207122956) (lf 128108474179749) (lf 128108474179749)) (lf 3326257))) (node (node (node (lf 13221798021) (lf 3539307) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 8486421102795223040044) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 1044912087619141644) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 8191327234213792120864) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 1053954470104891403) (lf 1220629) (lf 1220629)) (node (lf 417813) (lf 8634058111277509328950) (lf 417813) (lf 417813)) (node (lf 9076798002144061571222) (lf 1130514567882424352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147447)) (node (node (lf 50029725442067) (lf 8264979098121896673304) (lf 50029725442067) (lf 50029725442067)) (node (lf 17181425840) (lf 125358016593996) (lf 17181425840) (lf 17181425840)) (node (lf 53332690034767) (lf 1130531063375659082) (lf 53332690034767) (lf 53332690034767)) (lf 3326217)) (node (node (lf 6644097059) (lf 8412535038512355262492) (lf 6644097059) (lf 6644097059)) (node (lf 15637995657) (lf 128657491050586) (lf 15637995657) (lf 15637995657)) (node (lf 131407277777063) (lf 7453250294686092181516) (lf 131407277777063) (lf 131407277777063)) (lf 3547567))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 11068316686594672508940) (lf 9150566939844758159404) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131956429430988) (lf 1130514567077117972) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 8781695107665167712298) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954846693886673028) (lf 1026943867054456843) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 126456051843126) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1044925281758674980) (lf 123709622509781) (lf 123709622509781)) (lf 141303956185305)) (node (node (lf 120409073868947) (lf 9150539907251877609496) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 8634058127770183745620) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 7969660047360073564168) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490073)) (node (node (lf 11611185315) (lf 112160655638556) (lf 11611185315) (lf 11611185315)) (node (lf 1044953874766004360) (lf 131956697071716) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1621361843598311524) (lf 8191075026037589147668) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 11879637157) (lf 9150611967044938924060) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 1974505) (lf 8191075027137100775446) (lf 1974505) (lf 1974505))) (node (node (lf 647185) (lf 10200743947) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 9150422830154240180278) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 1130522263792844822) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1007699)) (node (node (lf 13745439023113) (lf 8412417942723020161048) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 8265123232001670463546) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 1130525563669954602) (lf 1794139) (lf 1794139)) (lf 2105565)) (node (node (lf 1319067) (lf 8855464059666025971736) (lf 1319067) (lf 1319067)) (node (lf 15369674949) (lf 8486484176279750525014) (lf 15369674949) (lf 15369674949)) (node (lf 15504007331) (lf 8781650052977196253192) (lf 15504007331) (lf 15504007331)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8633895976193365557292) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 765688910721662988) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224435015574619766954) (lf 8560009910810986151962) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 8855392018564662329398) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 1130522264061280282) (lf 52232775720983) (lf 52232775720983)) (lf 2056403)) (node (node (lf 84628054144109948558278664) (lf 7527091320773662916632) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1432179320012849198) (lf 8634031101774372962380) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101305051) (lf 1130531062570352702) (lf 15101305051) (lf 15101305051)) (lf 3252619)) (node (node (lf 10805813401) (lf 8412490002516081475612) (lf 10805813401) (lf 10805813401)) (node (lf 15503909063) (lf 9150639020528540401750) (lf 15503909063) (lf 15503909063)) (node (lf 9003056068993060733092) (lf 8781316788803793485836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 128655344107691) (lf 7896161321232462676012) (lf 128655344107691) (lf 128655344107691)) (node (lf 6375989319) (lf 1130491477332590612) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 8191120070829955956772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704458261) (lf 981901273039798283) (lf 5704458261) (lf 5704458261)) (node (lf 4093943829) (lf 8486511180285328752694) (lf 4093943829) (lf 4093943829)) (node (lf 1777753) (lf 1130525562998865952) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 10404368996933625331722) (lf 9150422813661565763608) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 126457528238156) (lf 1597507) (lf 1597507)) (node (lf 1576312102422495310) (lf 1130534362313244752) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3293453)) (node (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 15638143173) (lf 8634103170363527299168) (lf 15638143173) (lf 15638143173)) (node (lf 9076870068535266394310) (lf 7969903243938975268876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162439))) (node (node (node (lf 42333143932933) (lf 3375485) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 1130522263658627092) (lf 5704933443) (lf 5704933443)) (node (lf 1657386792661942320) (lf 8560289146082511536176) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447000599) (lf 1053967664244621323) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 9150666024534118629430) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272279) (lf 1130500274633703462) (lf 15101272279) (lf 15101272279)) (lf 1121531563521933528)) (node (node (lf 18143888236557) (lf 8486466127796380549144) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 5903633718300100444168) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277083)) (node (node (lf 15369347237) (lf 8486457122796149047324) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 136354877866086) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 7969759133148945661972) (lf 136904835916005) (lf 136904835916005)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 126454307012636) (lf 15637815463) (lf 15637815463)) (node (lf 44535388872717) (lf 1130525561388253192) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 8560081966206000955414) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9961593105863934033926) (lf 10469212171) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228243495) (lf 8265060179407863906358) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 1130491477735243802) (lf 119311307530437) (lf 119311307530437)) (lf 679987)) (node (node (lf 48930482233367) (lf 85772107743256) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998078618) (lf 9150593969139103825978) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765696389844703002650) (lf 1130512369932877872) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1153058959936815324)) (node (node (lf 1269911) (lf 9150620972045170425880) (lf 1269911) (lf 1269911)) (node (lf 117111747289221) (lf 8412724221582542372950) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264549) (lf 6051198665889813790732) (lf 57731139264549) (lf 57731139264549)) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 7896044227642150830124) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1130511268005314572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 7969885237237047148570) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 1080963973643681799) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 8412679167994082541622) (lf 483379) (lf 483379)) (node (lf 65427317907527) (lf 1130534358689366042) (lf 65427317907527) (lf 65427317907527)) (lf 1728691)) (node (node (lf 720660063086346376) (lf 8412535036313332006936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325111) (lf 117661435084876) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 1130514570432561222) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 10805813401) (lf 9150359765465805717532) (lf 10805813401) (lf 10805813401)) (node (lf 14564253893) (lf 136353804124246) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616135) (lf 5903651734897633214476) (lf 61029942616135) (lf 61029942616135)) (lf 3473723))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 8043744281021662281772) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1130494775867523092) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268774) (lf 8560262118987189125158) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108525670547) (lf 1080980466318344203) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309015) (lf 123157516910646) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769431) (lf 1130496975964553252) (lf 66526963769431) (lf 66526963769431)) (lf 16577781943)) (node (node (lf 12550643867) (lf 9150503878454858579992) (lf 12550643867) (lf 12550643867)) (node (lf 6644342851) (lf 136353133035596) (lf 6644342851) (lf 6644342851)) (node (lf 123160269373654) (lf 1130534363923857512) (lf 123160269373654) (lf 123160269373654)) (lf 3260687)) (node (node (lf 15235080355) (lf 8264979100320919928860) (lf 15235080355) (lf 15235080355)) (node (lf 14564335753) (lf 128657893703776) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266164902) (lf 7969930265536739541004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511))) (node (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 126455380754476) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 1130534358286712852) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074417) (lf 8781650085962545086532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777044238822162438) (lf 15301640203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 991287) (lf 8633995063081749282874) (lf 991287) (lf 991287)) (node (lf 14564384921) (lf 1130514568285077542) (lf 14564384921) (lf 14564384921)) (lf 1007707)) (node (node (lf 10478020867438799962124) (lf 117657945423896) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953868503918561476612) (lf 8486529211176512684116) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746396616225063072) (lf 8191029983444245594120) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3522845)) (node (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 7969885233938512265236) (lf 16175145191) (lf 16175145191)) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 15637717129) (lf 131951865233436) (lf 15637717129) (lf 15637717129)) (node (lf 1495239061920055308) (lf 1130484879725854732) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13355992207350703931434) (lf 8191327228716233981974) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 5435957261) (lf 963864884028997643) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842879504) (lf 8855355989767643299894) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330671253) (lf 1130496975293464602) (lf 121510330671253) (lf 121510330671253)) (lf 2007267)) (node (node (lf 18143619751945) (lf 7895981166252251250712) (lf 18143619751945) (lf 18143619751945)) (node (lf 499771) (lf 8634112156672061128762) (lf 499771) (lf 499771)) (node (lf 121510733373595) (lf 1130531061630828592) (lf 121510733373595) (lf 121510733373595)) (lf 17248952545)) (node (node (lf 1826967) (lf 9150666008041444212760) (lf 1826967) (lf 1826967)) (node (lf 56630687883331) (lf 9150593984532266614870) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603338648727339044) (lf 7010429357724455305228) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3391851) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 8633913990591875072044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898083468) (lf 936825696562053132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 7453250305681208459296) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 1080966172666970123) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9150548930943806783542) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 1130500274231050272) (lf 122609976631495) (lf 122609976631495)) (lf 2007253)) (node (node (lf 972865490711134344) (lf 9150404799263056248856) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819243169) (lf 123158993305676) (lf 12819243169) (lf 12819243169)) (node (lf 14832803997) (lf 1130534361642156102) (lf 14832803997) (lf 14832803997)) (lf 3211529)) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 15638077639) (lf 8634112174264247173210) (lf 15638077639) (lf 15638077639)) (node (lf 108203214782563847118798886) (lf 7453223273088327909388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244351))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 117659287601196) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 1130507970007253012) (lf 15101206733) (lf 15101206733)) (node (lf 16040935654) (lf 7969903260431649685546) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108525670533) (lf 1008926169741606923) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 9150611981338590085174) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 909817292937314340) (lf 53332287332377) (lf 53332287332377)) (lf 8121147497)) (node (node (lf 120409073885339) (lf 8412670144302153367576) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 8634040113371674230868) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 8190984947447971807240) (lf 53332689952801) (lf 53332689952801)) (lf 3227927)) (node (node (lf 1351717) (lf 9150422815860589019164) (lf 1351717) (lf 1351717)) (node (lf 972891882010476680) (lf 9150621013826612281444) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66527500755045) (lf 7969669061156398088212) (lf 66527500755045) (lf 66527500755045)) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 774702701744422923) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 9150666019036560490540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1130494776001740822) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 8781623070961850581072) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429659287) (lf 15704342539) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (node (lf 123709622493337) (lf 1130534359494672422) (lf 123709622493337) (lf 123709622493337)) (lf 2056379)) (node (node (lf 88521223397517) (lf 8412724187497681911832) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295802051) (lf 8634112170965712289876) (lf 14295802051) (lf 14295802051)) (node (lf 7181492323) (lf 7969714090555602108424) (lf 7181492323) (lf 7181492323)) (lf 3277089)) (node (node (lf 10847144912192639614982) (lf 117658213859356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206375243971) (lf 1130485978969063432) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803301) (lf 8191291198819703324692) (lf 136905372803301) (lf 136905372803301)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 8486529180390187106332) (lf 15503646887) (lf 15503646887)) (node (lf 128657491853515) (lf 1130496974085505032) (lf 128657491853515) (lf 128657491853515)) (node (lf 1908965) (lf 7969687076654419230742) (lf 1908965) (lf 1908965))) (node (node (lf 918828892453707908) (lf 1053925882802143243) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 8264979114614571089974) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 1130512368188047382) (lf 48933972369477) (lf 48933972369477)) (lf 974947)) (node (node (lf 14429905047) (lf 6862891440528599253016) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 8265105217603160948794) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272217) (lf 1130514568553513002) (lf 15101272217) (lf 15101272217)) (lf 2056413)) (node (node (lf 990879889489084556) (lf 123155503644696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295867589) (lf 9150666041026793046100) (lf 14295867589) (lf 14295867589)) (node (lf 15369789603) (lf 8191327221019652587528) (lf 15369789603) (lf 15369789603)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 127554490237064) (lf 7896026213243641315372) (lf 127554490237064) (lf 127554490237064)) (node (lf 130305886871749) (lf 1130493675819008012) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234498250) (lf 7453205266386399789082) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5436088337) (lf 1053936877918584843) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660481040) (lf 8412670160794827784246) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834291348) (lf 909811795379175450) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023635)) (node (node (lf 48930482233353) (lf 8855211858086892765208) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094009373) (lf 9150666026733141884986) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675162) (lf 1130517868430622782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195139)) (node (node (lf 1297054836503805968) (lf 7822194192156302082076) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 98531217821735768159698950) (lf 8634112172065223917654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 7969660049559096819724) (lf 130307497435301) (lf 130307497435301)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167022243) (lf 8855355984270085161004) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1130534357749841932) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 8560262115688654241824) (lf 1957999) (lf 1957999))) (node (node (lf 5704425491) (lf 1080976068271767563) (lf 5704425491) (lf 5704425491)) (node (lf 499749) (lf 9150566945342316298294) (lf 499749) (lf 499749)) (node (lf 9076770979996205891734) (lf 1130517866417356832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986798679)) (node (node (lf 50031738724379) (lf 8486340027006813945880) (lf 50031738724379) (lf 50031738724379)) (node (lf 17181425824) (lf 8634112166567665778764) (lf 17181425824) (lf 17181425824)) (node (lf 12913153249393756520526) (lf 1130534361910591562) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178765)) (node (node (lf 87650737709102135901454371) (lf 8486322014807327686684) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14564335813) (lf 131956025983066) (lf 14564335813) (lf 14564335813)) (node (lf 128108608413863) (lf 8560054939110678544396) (lf 128108608413863) (lf 128108608413863)) (lf 3178821))) (node (node (node (lf 352267) (lf 3506553) (lf 352267) (lf 352267)) (node (lf 11068316684945203691532) (lf 119858310889516) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 1130517865612050452) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 7969930285327948841008) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 1053965465221333003) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855784546461073558) (lf 8855491097756464660534) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 1130531060825522212) (lf 14564384981) (lf 14564384981)) (lf 9445854497302812360920)) (node (node (lf 981886983818403986) (lf 116558433779736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161633475) (lf 9150566961834990714964) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 8559955857719852957704) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162395)) (node (node (lf 15369281699) (lf 7896161312436369653788) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 136354743648356) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098150) (lf 8560027921910960783380) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3539277)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 125354795368476) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040041) (lf 8560009908611962896406) (lf 2040041) (lf 2040041))) (node (node (lf 385035) (lf 774704900767711243) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 1130525562327777302) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1007667)) (node (node (lf 1677910037) (lf 8486204919017992585240) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 8634058113476532584506) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1130531061228175402) (lf 52232909905947) (lf 52232909905947)) (lf 2007277)) (node (node (lf 1319063) (lf 9150611964845915668504) (lf 1319063) (lf 1319063)) (node (lf 14295801989) (lf 8634058128869695373398) (lf 14295801989) (lf 14295801989)) (node (lf 15772442819) (lf 5534689831825006821388) (lf 15772442819) (lf 15772442819)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 8855256905078282829868) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 1130496974353940492) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444022773874507946) (lf 6272631660065350516762) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1812111379) (lf 11543085063) (lf 1812111379) (lf 1812111379)) (node (lf 1974449) (lf 9150539923744552026166) (lf 1974449) (lf 1974449)) (node (lf 48934106488855) (lf 1103503964831989786) (lf 48934106488855) (lf 48934106488855)) (lf 2056371)) (node (node (lf 88520954929301) (lf 7822239225953552613400) (lf 88520954929301) (lf 88520954929301)) (node (lf 174826577149998) (lf 116561923440716) (lf 174826577149998) (lf 174826577149998)) (node (lf 14832853205) (lf 1130534361105285182) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 1319069) (lf 8486276978811053899804) (lf 1319069) (lf 1319069)) (node (lf 127008023044291) (lf 128657222615126) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 5903633720499123699724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277113))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 1053944578930204834) (lf 8265096202707324796972) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 738671711003901972) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143398363182) (lf 8560262117887677497380) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5704491029) (lf 1008922871206674443) (lf 5704491029) (lf 5704491029)) (node (lf 1387141673934684180) (lf 8634085132875273601078) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 53332287348821) (lf 1130531060557086752) (lf 53332287348821) (lf 53332287348821)) (lf 16712130775)) (node (node (lf 10404369013426366930954) (lf 102264782405656) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4765294659) (lf 9150639015030982262860) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 1130525566756962392) (lf 123710025195735) (lf 123710025195735)) (lf 3162383)) (node (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (node (lf 14564237449) (lf 125359358771296) (lf 14564237449) (lf 14564237449)) (node (lf 9076870068535266394278) (lf 8191264172823892541452) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 125355869110316) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 1103503964429336596) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792259289136) (lf 8560289153779092930622) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10256632912558071889926) (lf 1080989262411497483) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107989974220062870) (lf 131953610063926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 1130507971215212582) (lf 136904298930391) (lf 136904298930391)) (lf 1153058410180968664)) (node (node (lf 15944730714125) (lf 8634040080386325397528) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 8855446078252865290324) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746397716005191840) (lf 7305586267904576503816) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391773)) (node (node (lf 15369281669) (lf 8634031075386093895708) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 9150666053121420951658) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257893) (lf 7969786154746709934100) (lf 15638257893) (lf 15638257893)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 9150638988642703196188) (lf 15637733513) (lf 15637733513)) (node (lf 1495239061920104516) (lf 1130531058946473992) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13355992209000575549514) (lf 7453376400973216923670) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1140957193) (lf 837764092583575563) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 8412634131997808754742) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 1130493676758532122) (lf 119311307530389) (lf 119311307530389)) (lf 13651140118577370775602)) (node (node (lf 1677910025) (lf 6715389545532692463640) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998013082) (lf 123157785346106) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12765696389844702937114) (lf 1130514568956166192) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17249018097)) (node (node (lf 1564827) (lf 126454038577176) (lf 1564827) (lf 1564827)) (node (lf 125907840311429) (lf 8486511197877514797142) (lf 125907840311429) (lf 125907840311429)) (node (lf 55531981545509) (lf 6124985642184786214924) (lf 55531981545509) (lf 55531981545509)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 8043618180232095678508) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707800064226900869260) (lf 1130512367516958732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 8191327230915257237530) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 1080963973643681803) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8486466144289054965814) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1130493677161185312) (lf 52232641372183) (lf 52232641372183)) (lf 9224480056518695862450)) (node (node (lf 7969714099905612644488) (lf 8486322012608304431128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564859) (lf 9150566957436944203852) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 15100813469) (lf 94568469331996) (lf 15100813469) (lf 15100813469)) (node (lf 15637995717) (lf 8634085152666482901082) (lf 15637995717) (lf 15637995717)) (node (lf 61029942616103) (lf 6272586616372495335436) (lf 61029942616103) (lf 61029942616103)) (lf 3506491))) (node (node (node (lf 1188959098322862084) (lf 3359091) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538393350187) (lf 8265105209906579554348) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396644407632502292496) (lf 1130496974890811412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 131957436268774) (lf 8560289140584953397286) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 86321931657349) (lf 14227767307) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691307031) (lf 8486529194683838267446) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348761) (lf 1130500274499485732) (lf 53332287348761) (lf 53332287348761)) (lf 16577650871)) (node (node (lf 14698127515) (lf 112160387203096) (lf 14698127515) (lf 14698127515)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 12013887651) (lf 8412553052910864777244) (lf 12013887651) (lf 12013887651)) (node (lf 15638077577) (lf 9150666047623862812768) (lf 15638077577) (lf 15638077577)) (node (lf 9076870067985174806694) (lf 8560262104693537964044) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8855491092258906521644) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1130488178931875862) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 8560262136579375169606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834835) (lf 15435874315) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623129) (lf 9150503897146556252218) (lf 8120623129) (lf 8120623129)) (node (lf 136903762043033) (lf 1130517866820010022) (lf 136903762043033) (lf 136903762043033)) (lf 1007675)) (node (node (lf 10478020865789331144716) (lf 8634058094784834912280) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940561512599404548) (lf 8634103163766457532500) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 7969687068957837836296) (lf 1859683) (lf 1859683)) (lf 3178785)) (node (node (lf 56628540203047) (lf 8265105201110486532124) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 134700107522068) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175145191) (lf 8781541973183208931348) (lf 16175145191) (lf 16175145191)) (lf 3473749)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 15637815433) (lf 136349911810076) (lf 15637815433) (lf 15637815433)) (node (lf 114912724082885) (lf 1130485979237498892) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245291) (lf 8560262110191096102934) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 2214731785) (lf 981879282806915079) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660497452) (lf 9150503894947532996662) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002018649834406084) (lf 1130500273828397082) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007251)) (node (node (lf 2214797333) (lf 8264916047727113371672) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 9150620990736868098106) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 1130534360165761072) (lf 122610245066955) (lf 122610245066955)) (lf 2105585)) (node (node (lf 1827007) (lf 131951596797976) (lf 1827007) (lf 1827007)) (node (lf 12027664488512300269574) (lf 123159664394326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603336999258325028) (lf 7231790286609372577804) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3441003) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8855274919476792344620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1130517865075179532) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 7674728328156437577760) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 12482723851) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 117659958689846) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1130507970812559392) (lf 135804653068487) (lf 135804653068487)) (lf 2023543)) (node (node (lf 972865490711117960) (lf 100065759117336) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17248542881) (lf 8486529206778466173004) (lf 17248542881) (lf 17248542881)) (node (lf 14832738461) (lf 1130517869235929162) (lf 14832738461) (lf 14832738461)) (lf 3227913)) (node (node (lf 2885984291) (lf 7896026204447548293148) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 9150621008329054142554) (lf 14027382921) (lf 14027382921)) (node (lf 108203214755541699262988326) (lf 8560027917512914272268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277119))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 8486484153190006341676) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174948557) (lf 1130511268542185492) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 8191264189316566958122) (lf 1974385) (lf 1974385))) (node (node (lf 702645114753925252) (lf 1026940568519524363) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 100617327796375) (lf 125356540198966) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 1130514568150859812) (lf 66526426865689) (lf 66526426865689)) (lf 8121147481)) (node (node (lf 12550627475) (lf 8486457120597125791768) (lf 12550627475) (lf 12550627475)) (node (lf 15235326147) (lf 8855401042256591503444) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 5534689829625983565832) (lf 53332287299617) (lf 53332287299617)) (lf 3277079)) (node (node (lf 3020202019) (lf 102265050841116) (lf 3020202019) (lf 3020202019)) (node (lf 1044949476048404616) (lf 126459138850916) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 66528037642343) (lf 8559964871516177481748) (lf 66528037642343) (lf 66528037642343)) (lf 3391821))) (node (node (node (lf 94568470126724) (lf 918817891967762443) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062946280693907620) (lf 131952938975276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 1130496975025029142) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 8560289163674697580624) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782161559) (lf 1117024657037197323) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638710399003) (lf 8634031091878768312378) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885013) (lf 1130500274902138922) (lf 16711885013) (lf 16711885013)) (lf 1007677)) (node (node (lf 86322065875085) (lf 8486511163792654336024) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543875) (lf 9150621005030519259220) (lf 15369543875) (lf 15369543875)) (node (lf 7181459491) (lf 8191075019440519381000) (lf 7181459491) (lf 7181459491)) (lf 3424547)) (node (node (lf 10847144912193109417990) (lf 8486484144393913319452) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314784459) (lf 1130488177992351752) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145189) (lf 8191327227616722354196) (lf 16175145189) (lf 16175145189)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p34831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d27b7c87b0f6534ee2db85bb1a753db616b8ae09ed71bec37c8ebf080e30dc2118d369ed312b45c74f678df22baa7b2ccf50b7634d27b1c6fb0df2326465485bb1d7e329274dc6970e023a6c42b4f618c1a19ea7afc03d00fd3cb679687829ebb06dc1a54f5b809a3d127acc16d012a01cc7abc74f10d21d1a7aac03300fd3d4e019803503113c9e225844f1a691cd63eb8733812a1cd43ac47258f021e1c39287330e761f547934f518ea60252396c0950e9e1d4c392872d0e761f44793cf2700ad3d3e42e87d09e9b1e1c40987d49e9701340278cf29e9307ec7a3c1bb04a13d160e081fa9e0f1bec37c8f069e870d5c25b83a69e8316ec1d04f3f8df61be4225844f1a2e3afc68a4f3d8c2a0d5c28883f89e773afc69c4f398162065c64e4f37994a3afc6544f3581623caa799c053000603ba151c2a301293cae79580949e6321743ae4f2f8eba3cb642e87529e571d5475c80ee9e5312dc5c742a38eae0a8c3d1c7330f453c9e00383a09e4b18546444f2380ca019c64e4f218302298a78fc8690eb53c760b4816b00fe00ec6284b9b80962e6a78dc04b0052027c78cc1111353014c04a89a90e753c560c88f0c8edb212c3b64f1183220d2a394c6fd0df23c5a117c7050dfa1be411787291e223c5413f8f1783a2094278ac2a9045d34ce0df8067085e108c6998d4700620d4400a4f138b660e9a788c22f1e220aa468f4f1199fa08bc1298197196a01947898f11014a06446684f1394be067c6a94f118512013453047298e5208bc1388d1100ce09dc68f8287033e354c52f819b1926012c0c88cd1014a02543a787250f3a094c14e4305860a1e0263aca6114be31d2787c8690f013c36381834a8fbb21ac3b44729845e0aa438286fd0df20a0414283f383960942117c191045d0b6643487cc8463110402780950e9e1d4c392872d0fd21f4422b8543073d08be16c8f091a22019c668819f0336065c6a98c93196a297c0898a71016208bc04c809f014e311c60c8d4d0066020c2068423085e351c699851106a205341f9876d10961f72117c04b00ce1bf437c8729012a08bc1188b248e5302c402587289dbb02940d3809513521dda5cdc0b1012a1ca63a787510ea61c94394872d0eee1da43ae81a9029a150c0784a558e5a1cfc02d489f8ebe214e42587848e5f03bc029850f8eb60c16434873a85b30b6437d889f1e12344437c86ad0d46067c0cd81970322354c6498cb501621cbc6a38ebf1a7a132c25b8a5485b3214c53786f914f615ec37e8a431e123444378819f0336065c19c8d53192632d451985110a1e0c1416c861717363b7441f4f0b814a2982784c6fd0df20932783c423080d3c163998786907b21c441e4d518f0e0254399875698eb064c6a94a77838207e2530c29d012a28de3ce89a990d21d3a397ccb519a229c452f80650e0e1bf437d86f90a22298451b8237135205340c381850ed21db401d80830e521cbc20687510fba0fcc04a8351014e34cc2178d4c94e305a40b5816d18ea311c531c03b00fd297e37d86f9089a1124523cd3d1d7e351a522c7030d461a6c374485390a61c0c351869b0dd2180c429c60714891cde39b8852948b354438287030d561a6c2d48f07148a291c1e38678948b355434d87050d5616a435185df148a0ed42e64a478df61be453b8a6307120dfc7828a46948b1bec37c8a7114be0e241bf8f0514893c1e355869b0e0a16a437d8a650df229e41c4837f1e0d35466a88f090c062a02784c7050e061bec37c86ab0d461a6c2d486e707120dfc53c8a651e0f2924782c40907da351a780c7070d5a1a6c7804f0388a610ca780c38d093d35466a886e10c0e355277fc65d0cf51bae35e83870a76127a0eac6bd09d21baa0e9c1d303aa1ada77ec6b909fe17e437347398e72219a77dc1a50ac53be607f82ec9de3051c0b945658e021594778886e9def1b447754ee38d721c5c7714ef5839e008a779c7f31de321c440c4eb38d7a11cc275853d01b212823d3c7011d661e9a777c469091d3bb636784f31dd71c6c774c6b90dd5216642c86968feb218c3fa47658e721d92773c6b90be61b343744ee58fe2201e43d88069dc717cc3734ee1836e15d276fc69710163b7643188589db71fc43fec87b0ff93b6637e8315062e0af41254ed790c61e9a76ac6cb09ae03b425d4ed38d561a747514ed18a7618fc1c9843290372184431881a9d9f1aec2d48713093d3b360e681cb06313b2e18c8ec98396092a763c70d1d8b06441a24ec38172037a760c36108053afe1b0840a969304bc05a80de967f2cfc5a0cb410bb617845a54b4196a617745a44b3f96862d042ef8b3e9d7b1e04434879c86331bf418c4ebb90d21ee275cc84b0ebd3ade2d08eb58e022094759c86310e5073e0e681cf0d6d1bbe38d86ee9d6314dc21e4eaf8a0a1bba756c6b90ddd3aae37c86fd1649132643487e88987132435384c2982b30342888c149d530ecc2614ea786b6107c2014ea58d5a1a7c751c53f0e293a8637a83ed1d3f144c74ec701100e3a6e43d886c8c3f187c1264e9983a2092274bc85f104721c44114e9584c63a4e380879710aa21d2748c6ad0d3e190c747c5370e293a3637a83ed0a313a2e2e58e8697371bcc2bd869696bf2d7c5b784d117352d7e26a84db16bd3a2623b847900453a1e0e8820a9d0b1bd42a184710a25) (ReplayFast.packedGroup 6 0x3dcc7fec78310ba1ef41984c119f2a3044650874b0eb603ac35786a305e23ffc7fe8ff49e130a2437c865d0cb216cc32f81fb1d7b3af41524c118e963ffc7fa875b0df2064480a8289051e0a5c65e8cbb19a2304478450159f2a325416b8852a007094465d4fff8326067c65f4ffd85ae3aac05880490df61be47fe81f90f0e204c3b080f5096e348c75f8d250a222b227fec6f90dfa0a2414782971a263404697824d18230aac32c4853809202c44298cc50892019407580511e8e1e1c40987570ec202547db80f50146304425b8cc70776330a429c6fb0df21bf475f840b1986008425b825101ea32ec3af828f10a629da7facd2b032233327f9c25304713dde65881931929315637e8a8e8eb71d2c65c819319f203ac0c88cef0d5e1a8c1788f9519321bec37c86fd0d5a1d6c6758303151e2c4c0d88511129e33d40768ebf09962c2a3adc74b1972064c67c80eb032233bc35786a305e23e5464c86fb0df21bf41288021081633d428882d515911d2e7ca809f02221d2c0cf875b19323ddc67c8f0d1fe633f41548c4b0df21bf41268ceb05262e6c0b4816b02da31545318c2a9fe71be415786589e1b068c7864faf84a6298a3adc2d70222027c7ca8fff0eb63ff464f8c97191a400c64e475b9ffe044404f804900ca02c47db8faf0eb61d7c0b6886910961cec3aa8785201e3fcc7fa500f809240027f9c111013e3fcc6138c8d185e400e147872e8e97044404f8f950092400c3a58fff201e328468980b11f6e3ebc3ad816902da21a4619873b00aa3d7c0148cd8a01f400c3a58111013e0a54397474ba006068c0758f950342044404f8049193233bc0588fb70e963ebc3ae8c2b02d205ac42e8c550f7a298c8078ceb20270a44808c3030659400e16b9002a01f094c0248fbb04e233b4669828b00520a74029900d9ef21e7a3a5cf9519320194088809f00921be437e816d034e402c3be8303109633ac3a5824d04a60094038500b816201943bc814a8e473e5465080b100ca068c07581a10222027c02487070df61c0c37c80550e7621a4391875b002a03c41a684a908161554692857506a20d5c69083b51a453aae37c86fd037607047555009885e02023bcc6fb0ed61da442e886b0eba1de407890078352401625485570aa9400e16a8ceea00300a40294ff9804a3fe27fec111013e3e5402486f9037a1cbc7998297102632d43c38ffc9fff044404f82890e5d3ff60fe8ffb8b6619727fcc16d00e13fde6888c8d19d13fd637c83f303820a3c04a82011e7e16cc32e8d1e9fe7044404f80490df21cbc0298289051e0a5c002802907e607f47dd85b30cba34427f8c04900a93fbe7ee8d349fdb0a441438d129fd71be4223844b1a72354c7f4c5cb0cb93f9e6a986151a853f963bc81a69fc701247f0c02b00a9312e37d86f918953f7e14c8d109fbb117c2034fdb80921bec37c8cdf1d7e102c66d834d096e0e7a789c6fb0df2349475f840b1a4600841a684b71e26082a7ecc4b716153f5e16a8d009fab0b546974fd38aba116a7e8c6f90b8a19727a3c6f90dfa29dc0fc8f4719751cbe0248f3310261e1c0fc800f000a1cba7e7cf471a193cce02487430ec23cca7e6c45114bd3cb679681fe999f333c33a8cd09f97331475f8cc29f9302541988fc78eaa3f1642587be9f8732ec6468cb69f833eec60f4cd78df61be4224844d19123afc64343f38df21bf466b83f319fd3efe7df8cb4991b072c6464fbf860634423e5c85d0f953ef63ac83a50faf1f0c3eb4fbb8df21bf4136824c9f7319d432c4f579eae0252264c09508b613243a74f7b99fe0c0c6894c8d8df21bf4135824e98b33dec0d34c11991a3042628c3030295009e012802718a230747af8c589f6f02c40774fb588e2150c28a4fb38a862f3a7d8c06704713ebe024809f034e03bc798cf310ef53eb63af884b0fa60e927d5c85d0fa20e827afc2771ebd1cce39987ee8f231e4400a88130e613326380885f10e221ba646cc8d18f2049c5fe4c8d823204546004c11991a33240888c1082671c0c09983469f531c0c09783469f4f19dc32c4fa58c8e175a39cc7390ff12026438880890c3218c4304fa38eae02527d0cca1032a320a3f9c8710fe53e7e38183469f33102c6924eab84a234023d9c7b31d563e6a7b9c04d0df21bf453b81f91e8e3272755c7b3032e3dcc64f47b38f663aaa7c6c20705d13aae37c82a914f51ece7558f8d0f6621ec436831f0de21c027cbcd25089634ba7cac1971f253e367c683291f2a3e4c12986f90dfa093464e4f959f2a3e5c7cc4f9d8056015a7cdc70306893e6619486f915d63e6464b8255193e1a6c35786ab0d461c1437c82e9042a16ac0f18be29f330ca435786a30e060ba410683449f2f3e547cb83290e060d1410682d319313e5e34d86ab0e0a1be464b81e317c616ac30282f517e53e561948f938e063e460c683469f1f0be449c4f8d863e1bc415a83089f1706541754f89885e020a7c3cc9d0c2a32a260acc1517fd3e162fd85d29f07001402b4f7385363c52625c44d08923dca0b8cf8302e230740b58c2082e305c40b68c4a9f07313464a816f18451e2e434878a9f031bec37c8d071d7e34127bfc6fb0df2101c7b5840d004a01ca7bec85d0f053dee3bd8f7990ba1cfa7bbc065032e32627bac111034d3dce67a8ebf19e53dc602580951e5e)) (q (ReplayFast.packedGroup 6 0x21a433b879d054a345a1f9c09f00ca320437c82310cba16cc32c804907e606f46a884430b861d3433b8d4a87e7027c03283f319021be411886590cbe1ef40c7874b00922c342e18673012a28dc15245c38df2197437e8449089a170c78481bb038209447c045c39a3a170c68a46739f2a08c465980650f7a063c32386f90cb2333c64080490e6619ca659cc9f0e9a32ca667cccf197919ce37c82310cb2197c3de818f0e962c3468e86731fa63462586c6f90cb2197438386fb0d561a8c38186fd0e9a19dc2e98ce70ae2352c75f8c8d0aba3514687851106062c321f9cc810df208c432e85b30f7a063c0cd874b07e601247d08cbf1d5634ac032809f1aa233b637d86f9089211346928ebf1a45320637c82310cb21ef40cd86fd19020a54144828f1a020aac6894c818df208c432c87bd03361bf46778291051633ac67682ab85560932118c7bd033608c4429c853052e0a64677485399fa0a54697423199021ef40c7819b0e963e5402486f90dfa214c67e8cb519a234bc6a98a5f00ca02543a788690e7608c46888251039633a4092900e84633e5465a80650092297c04a875110d61e343b486fb0df20c0c0e0823904a629c40a5814f0022000c2888d471d7e101c69e840d1eb2311c78382311a99214e64087bd03361d2c7ca86fb0df2214c67c8d2b19623d1c68683031e82112c2278f3b9e76350a7a0cf471a1a07047ca8cb100ca012437d86f9012a1d443a9886b10ba1e343e8823f0c2a350c75f840b1a720d347a04f479f2a32c403280490df61be437e82510042072c2058ce31a8600a42258cf090a71ef40c7819b0e06214c1a44cd78a22345a429c45119023e5402486fb0df2335c3d98f471e4632747c380950c2a3afc20587531ec6214c6524f479f2a01247dd8c2100c60094678c0950e9e21a439d805699af114464087bd031e012437c86fd00ca02543a787530eaa21a442e884b0e761f443c1881119ae33c47a48cb9198a32ec7e1851104a2403c2a6801d1e8e042c25482d102113d262288c810092019404a875310ba1f4466b8cf10eaa212c408874f10d21cec3a386f90dfa3d247e085111a0e09347dd82531ff230ea7e0cc810f7a063c2a4855b0aba3f046828fc99a160eec6844fc19f2a1c1c37d8fbb191a061c50181a502da403c6134f4988a232040248065012a1d4c42e87d119ae33c43aa884b10221d4443587db0f7a066c37d86ab0d461bc437e839b0bae3d246778cf50a220d5c1fc8b130a9a2f042be84b186020bfc25a84b11d353d26228804900ca02543a9885d0f061be437e85bb1e923dfe37d8d070a222f02678c0490df61be437e83e7081600841a6825119d63d047c04cd788a232040248065012a1d5442587bf0ea621743e8874f10d21d1c3de818f03361bec37c8cd71d7e101c205840d069a3f041ad84531e0e3f246788ffd186e05b47bf4cf180ca33c4615802b02da01ca7fec0491e813f260248fc89f831bec37c87bd0336063c228804900ca02543aa884b0f7e335c205834d1d7e1d4c42e87d11f823f2665c8f4119853f063de86f90df6066c228804900ca02543aa884b0f7e335c203840d0e9e21a43f4875b1a4e157422b4cd78df61be43ad8fab1a49304637d86f90dfa304465f4c918c2a2c3a640c7bd031e066c3a58f950df61be437e809f0142025c0518c95197e33346688cbd1846331c7dd8f071976304666283030c2a144458747bd8e960fcc7ca80490df21bf463b8c7d191e01943de8cd7182231fc12880211f92324c14b8c911aa2028404b8fc11901324635186ad0b6616ec2db8c8719220ec41e084c49f930fcc7ca8c770e96323c37c86fd182231fc63e824d19ae1ef403280490cba19642d98fb91aa20a241558c809aa335440fd4c1187e61d2c6478cd718fa1ef47ca8c7700ca012437c828f1822324c32e86590b6607ec3c388130eae02547dcc0a10146320433b8c8a98230fcc63e828f0e96323c66b8f9518ee1bec37c8c1119123eae2888f738c2a2f12608c7bd00921bec37c8ebf0816321c1a685bb07421f54409878703f5214e1a68faa8e9b1be47dc474b87e6067463e87bd1f2a31dc032819f19060a540c98c79013e012437d86f90e9a07ec2d988530cba320464985bb190e3afc644844b012a1d3c3a8886910d61d1c3c6874b18fe0c0c30a823e90a71c0c14d83488f7b1be437e81bb0382094463f474d833e064c3818349033a0fcc7ca8c7718fa067c64182950f0e204c3c1885d0f7a1d343a58c7f0eb70c0c197474b9f2a067463b8065032631e404f86f90dfa09347dd82531ff2307a1f9c0490d5e1a8c075874b0eb63044194829505b60bc47b988531d7a025c1f981931f923d1c61187831f76217465d8c558f7a40421f9c32901d63e540d082db052a012437c86fd18aa0c0c7fe81f9037606f412883f319aa30bc80ac1af1ebd3af616d8295022e1cba530c6fb0df2112c2278fca90a71d2c3ad8c1105b603ac35786a306520bc47b9829500920a6c0508ebd10a63f245308d529f930ca438181930691298603282950dfa29846868c7586062a3a530c6fb0df21bf4128824d0042094c2058a610896350a429c049052a0b6c0508ebd1ee601947ca885318aa31d42288fc89f8f3f1c04a4c758df21bf463a8fbf04a6093275ec6f90cba19642d9865f1d7a07fa7b9c2951f2a) (ReplayFast.packedGroup 6 0x1cd614884c91f2a08c43948f2300921cd46428c1f18ee1f360158f588e6b3e5411887291e4613240248291012a1d4c42e875d0e9e21a439d81110e6a3f8465144c9846e0e6c11887291f2a0124227844d08821ef465a8d11045e354c6a68f071a5e064c0ce8c4706063344649816d0657044480542378736096411880510df61be432c8fd10cee08dc22384411a7e102c1ad83de846f08dc12c86f90cb219dc32f865d0b663e5411887291e46012437d84c90f9a298419583a5074212dc1a68357081632240c78cc486573c8c37d86f90dfa1f443e9885d10961d4c3af8095052232ec64e8d09031e116463f840d016212dc20380f51a0e0cac2888b1294c3012411887291f2a3c8c37c865d0b6608dc26482590cb219dc32f8b07032634345308d48960f1f3402482310e523e5479186f90cba16cc11b84c904b2196433b865f1976331c530c29108b602542ab87590fae29823e6c04904621ca47ca8f230df219742d982370992196432f86fb160e1f3422d855714c21f443e9885d10961d4c3af809505223274686819d0aaa31fc2548111016203c2530c0490df60e941d084a906ae155453047cd846e096437c86590cee19742d98f9504621ca479187cc960f012411887291f2a3c8c37c865d0b6608dc26482590cb219dc32f8fd30f9b3424148872c89931bec37c87ed0fde21743e187d10eb20e8404a834d06ae0a442058d0687e71574264423784b21be432c86770cba16cc118839b1f2a1ca479187070d461c0c37e86ad07e61ecc6508c9d195606440cd819f192a15c42658c771962157425b872d046e2c1a1f9c6f90cba16cc02483f30e461f3465f818f190602c425b83a50fa6212c3af8ccf822e03c23e6c0490322066c63c8117016212dc02d850f01e11c8e7ff8ff487e7096437c86590cee197c32e85b300921bec1f98541033e1e04693811101621c8c1d087cd0fa621a442587e90ebe116c80280f08e47001c009872287e71be432e85b300920fcc092805b0e7621a43e683a106ae29821f9c2590df2196433b865f0cba16cc0248ce70336333c05883f299cf1bec37c8d270aba116c3f6885d0fa20e841a683571f31333e12c86f90cb219dc32f804919161574092845b00b63de43f643f380920444667425984b20fcc78a8d12999f12dc7d680f087e708c412c86fb0e061c1437c83f31e7e347c32c8fd119021a0c68a84471fba345a659c6151649320637c8fe887e30a441818011002605441f8823e87e73e5411887291e46096467f8291009202543aa884b0f7e3e5412c8c9f07e608c252fc1110e6b02c416a80ee87e71ca467f832f85221d6a12ccf9504621ca479187030e0a1be4197865d0cb23f442d985cb0cbe1a0c22983f305161cd40c7819314be1cb47ca82310e523c8c1458049012a1d444358769194a34e46828c87060602c40a882a30a2209647b58d3494bf1c0c38286830df61be452f8d3908923fba52fc7030e0a1a0c37d86f9089a111c7ee8d428e6b0fcc14587030df20cbc32c870504623f44341865d0b9616cc7868f950e523c8c37d8cc30e5a111c7ee8cc48e5b012439643f3865e08c437c865d0b9616cc7868f950e523c8c0248fff07e632ec65f8cc3199a0a1c0cd844d18f2025425b8fbc87e73c347ff832f04621be432e85cb0b663e543948f230092063c0c88c8307e6348c69584b7089a1cd41d2432f9e1a3e5411887291e46012437d86f91e2a0fcc1978fff197e32846978d011a56063c64180b11f5628da197c2310e523c541f98f0d0e06297c25c832f069112e622584b8865f3e5411887291e463c541f98049012a1d5442587bf031e0cbc6408c7f060631da640cf9504621ca47918f1507e6012404a875510961efc16a833094bf3e5411887291e4601246688fbf031e064c6498d5314be02543aa884b0f7e3f541964c4b84aa0a72530c0490df61be46a18ebf081634e41a683a089731bec37c8a6108a2312a259c0b10a22184c0a8854d060212e42598e9a9897113c0c98f3a961b3afc6a14a3799da02543a9885d0fa21bec37c8d251e263afc1688d23096e3dc211dc2310e5234047ca8f2300921bec37c8029037e005411d834d0c2a3e623decf271a7a111c6a347819a560674641474d8e9e02523a5cf071a49170e024805a87e73fb41458d0084631c0c3de819b031e0d243de818f07e632e404f8f951932019464080490e9633e462580950e9e21a43f486f90462196432f86771fa633da1f9cc810df208c432e85b30f7a063c3a58f9500921bf41f98cb1199a019404f87810e9a346c78481bb0382170a3a6c6f90cb2197437d86ab0d461d3433b85d31a923afc21f8d428f0302543a9885d0f061be437e8d511e8a3f3a2e1c2511a190fce64086f9046219742d987bd031e3e5402486fb0dfa0fcc64a809f0b861ccc12880210376102c6a8806919511cce7918c9d038235422e1c6fb0df211242268f3687e7320437c82310cba16cc32c87bd031e012437d806507e6170c3398d51089211347e546738142028c65e8677198d170e37c86fd0376070480143f380ca320437c82310cba16cc32c80490df61aac35186fd013e0fcc2ec85d307363afc2e181bb001e00140e082511f02112428880950e9e1d443aa886910d6212c39d87691022014c0a681a50a91170e32f8d5103f6110c22487811a7e))) (q (q (ReplayFast.packedGroup 6 0x3e5411887291e46132402482370e6a02543aa884b10221d3c4348777004e04346848cbb01661f34686855d0a9104360138f9504621ca479184c9009208dc39a80950ea221ac3c68769060604340a540b3804e01cc7ca82310e523c8c2648049046e1cd404a874f10d21fa43bb86fb0df2342465d87cd1a1a14442ae8d0708ae103420340279f2a08c43948f230992012411b8735012a1d44435878d0ed205a401380b302e20c04181848502a2003c057823918be094c01f807e860332ec0b58c568167009c7ca82310e523c8c2648049046e1cd404a875110d61e343b480b306060544086c00f0472094c53040b382d201cc7ca82310e523c8c2648049046e1cd404a874f10d21fa439d82591a1232ec0b68c2f1ebe00ec0408cd5081a00a422b81a500a9009e0b48f9504621ca479184c9009208dc39a80950ea221ac3c682590536051c0598613021a0014014802719aa309c7d78238821b01cc7ca82310e523c8c2648049046e1cd404a874f10d21cec3838703060215c40ce8d1319da31e4626810d00a933b60b58ced1891344e03987030e0e0c042b8819d0aae08c43948f951e4608dc39a84c9009202543a8886b0f1a051c12c80b30c2605a43a788690fd212c46818ced198e308c040840d08ad33b67ca82310e523c8c2648049046e1cd478c430184621ca47ca8f23046e1cd42648049012a1d44435878d028e09643a9885d0166184c0a281690eba1bec180819d0aaa12a46768d1318f2313408680f09a2705ac3e38c4899db3e5411887291e46340c3e38c23197633b465b4d0398fe307c63d8ced94c6319e0df8ff28f8f012408880f08c2705b465d8cb7037e097411c4301846e13247ca82310e523c8c0248735012a01cc0a3814502d21d44435878d0e4e0ca4383869b0df61c1437c86ad03420c040b5816d0f8e02d42588613096a319c24f83810816008c21c81bb14c6005412983570472341a633c0b501cd1f1e37e8c6718e2157458b4613816a04c425880de896b1bec37c8407010230ec2888c42896308c439482370e6a13247ca8f23008600ec2428c34860308c439482370e6a0ca42648f951e461bec37c8cd1197633342428c1119820bfe1ad840a8167083411840739f2a08c43948f230992012411b8735012a1d5442588110ea221ac3ed87690e9e21a43bb86fb0de21bf40398cb10962344468383570e8e32ec3e38ced0f9a343428883f9162605342a6861306020bfc05984b51d3533b63a788690e7609641188729009205a47af8cd50052015a258c23700e632c47ca82310e523c8c26480490e6a02543a8886b0f1a0c0c676823904a612c2676c2371f2a08c43948f230992012439a80950e9e21a439d8f82896312c411b807319620c0c530cf9504621ca479184c9009208dc39a80950ea221ac3b4874f10d21cec12c820d00ae000c0128029029632dc78e8c26890b012424244b1846e01cc65883031f2a08c43948f230992012439a80950ea221ac3ed878d0ed2063c0c984b119ce34c46478d531a860d440588615029608f41fa816904a610340378085188512c60c9818f046e01cc65883031f2a08c43948f230992012439a80950ea221ac3b484b1008600fc6738a5f991e31c462180b102de052a258c193031e08dc0398cb106063e5411887291e4613240248735012a1d44435878d096206ec11f8fe70606339a258c193031e08dc0398cb10606339c11b807319620c0c7ca82310e523c8c26480490e6a02543a8886b0ed212c401180ab029605a4804875310ba1d743ed878d19da350c62183571a0512c611b807319623e5411887291e4613240248735012a1d4c42e875d0ea221ac3ed878d0ed20e6c35586f90dfa1ab400d834d06d612c41818a6119da297c0c98d1294bf0c0c37c86fd14be0674689ccb31a85297e18186f90dfa297c6598c8894bf0c0c7ca82310e523c8c02480950ea621743ae875110d61f6c3c687690162052c0b4900914be308c6628d038c2a08f403783f494bf012452f4ced8092354c0c9819d19a2297c6494a61860629840c78ce78d5a1504351839b09961bec37e8b131616144425b8c88996308c43948f950f671ecc7c38cb494c30ca45308169201232c40b68c1119a132c661d8c470a222c1e30a83f894c30c0c38386fd0296003c11c825313be3e240c344b18d560e6c03986ad06d6006c7ca82310e523c8c2648049046e1cd404a8755109620443a788690eee1bec37886f90dfa344464e8d070e8e32ec3e3842f010205a43e68d0d0a222f142a68b130c2612c23e6c2310e521f323e3c2310e5232ec7ca8c9d0e0e30bc0c3816d0f8e34343e6c19d1eea31fa3e3c6fb0a22280a3a3c18f032631fc68684b70a22153239ac2911fbd01ce26482371f2a08c43948f2300921bec37c84070816107c783840d00e634446818299090b0dd404a4073869a006c00f84c91f2a08c43948f2300920a4404a807306ea328c61a8303004a12147ac818f198112162a0839b0d461bf435684cb1fb232121bac74f10d21cec0248f9c80e73e5411887291e4613240248291012a1d3c434873b00e6064c7ce8d3080e73e5411887291e4613240248291012a1d3c43487c70e761d1c38381870e6a3304611802b06ea01cc02a848502e2042c0704735852213247ca82310e523c8c0248735033a32c469887cd1885) (ReplayFast.packedGroup 6 0x5b40a2844508963dac6448c65187604447af8a6319be094c01481bf04721e3c42e873f00a905160b68093028a051c37c86fd046e29c4623843f07de0fa412982771a9a2bd411e8ce91a661e3c52ac85d0e55291e7c0844b1a211d7e01382591f2a08c43948f23009232046618c871a0a04443a38a550f1d1326197819d033e08c439484c9148e1cd43af4a47865e067c0ce84c9028e05a401382591f2a08c43948f2300921bec37c80950e9e1d443a9886910d621743bb87690f1a1f6c3ae854d0e8e3afc5238cd11ffe33141f8861507ea08f4206806f04a602146114a47828a051c0b4819d04b23e5411887291e461bec0b5816d148e04443e384a90aaa155c0d54a479892307c7af8d028e8f05a4661816b02da318c61b8f5f14c6319c66d454d9f2a08c43948f23009202543a9885d0eba32ec63f81111fae3eda264c169004e09647ca82310e523c8c6408cc3190e3414691816d05220d3661b8f5f1e36336a197c02704b23e5411887291e4601240598375065e068425a822f052602543a788690eee0d342648c8f1eea3332264c34d04621ca401380b31f2a0cbc0d084b5045e0a4c12c83751e461bec37c85110a9a3afc66284c9191115360138f9504621ca47918cc3190e13260888b9a869b3e5411887291e4609640138375009202cc19781a1096a08bc14980950ea221ac3c686fb0df205a40a384c9069a34e2264c14702d23e5411887291e4609640138375009202cc19781a1096a08bc14980950ea621743ae87d10ea221ac3c686fb0df214442648ebf198a32240b5816d18ca30ec7af8a6304a62982264c511028a051c38387030dfa330c6438d350f8e05b47b5854308a615c458b44b584b208c40138375009232040a18cc3190e1fb40888a54865f08c412c802706ea1ca419743758df61be41ba8fcd1a723fac58643758df2196464086771a72110c69b432f8166066c08682911f2a3c8c02480950eaa212c3df832e869b333475f816b02da350c6388c430c2a298c129823c865f0cbc08642378df61be45234143804e096411886f90cb2320432f86771a72330c7e98d36821b1bec37c8d231a563afc2888d2481673e042888d0c804f3e5411887291e46012411b84c9004e32d464e80b305260252039c6151a49009e37d84b502861bf458984b502861d1c013804900e604340cf8fff0656320a086c4b50e8e132411b8f9504621ca47918049034208bc086809505260d3417fc0b118fd043603984b5021a02c41ba4073896a1d1c2648237028a01cc0cf834d05fd12d63a38027046e0e6c11887290df61a8c37c86ad034606440c987231a0234bc2a68c83099612dc69286150a222e3a0a1c1430e8e009c26482371f2a08c43948f23009230d46268095184e0e6c37d86a30d5a132c0d084b5045d31363a38f9504621ca479180490e9e1d44434886b0e761da40a68003016231e40928054986b050c3a38027099208dc7ca82310e523c8c0248149021a02541a68c27833e1d7e68082931a5d0d3611887291f2a012437d86f9034208bc1498cbb18fe343425b85110f8e341c3af840b10960d343e9839e821b009c37d874f0ea621a442e87770eba04342a0819f1ffe28de3c08111200e1f1a086c75310ba1d743a788690eee1d1c013810d1eea0dd63a386fb0df2323c2888c8908160dd41ad8c848e8f009c26482371f2a08c43948f23009203ac0cd87811a0234bc14980950ea221ac3ed854d1e7a34922a6cf9504621ca479184c90092009c11b8d2f1a020a4c04a86fb0df2102c1ba835b1a41050e013823707363e5411887291e46012437d86a30df21ab40a381430a9a068c0c7819103261c8c64184cb1a0234bc25b8293171e185451b454d80e6067c11b8073045e066c1cd82310e521bec35186ad09960bfc25ac293096331fc68684b717250bfe039819b04b208c40b4802709923e543948f23009202543a7875310d2217439d875d021a05b411d87c7096e310c7af8f1b19c508ee0248c1f024a3d7c8008c7a821b01243918c79096e333a039c169004e132411b82591f2a08c43948f23009234046978cbf052605ac0b6809518ba30cc3a88f5f14c621ac66c82530e4e1e3411d4027899208dc12c8f9504621ca479180490e6a02543a887530eaa21ac42e884b0ed21e343e888110166009c0c7819305fe01cc258814b021a003c05780b104723124129820d1e4231ec12e8c1e8963064c0c782310e52012437d86f906061d1c63f8d0d1a0e12dc205834d073d0bfe37d86fd16260c0c63f8d0d096e1532039c1691f2a08c43948f230992012411b8735012a02cc0138193031e01cc3a9885d0fa21d44435878d0ed209640a3810d05fe12c410684b514be094c11c8a61037e31ea52fc7070df61c1437c807f010a006c01f8613881610ca25ac6ad0d460e6c26586fd14be3f6460f44b18d5a1a8c1cd84cb0dfa01ac0b78a5f1fb2312217fc2311f2a1ca47918259099208dc39a8049012a02cc013818f0326043424280730ea621743e8875110d61e3438386fb0e0a1be410686130962340c25a8a6104a6298c61a82ff087129867ca82310e523c8c11c823d037e33a467186151fb5184e0128f9504621ca479184c9009208dc39a8cf0821b1ab4351839b09961bf463f8fd91a1902ce11b8f950df61be4658840b06ea0d6c651402780e6)) (q (ReplayFast.packedGroup 6 0x5140a48729016606440868303031e08ec37c86fd0a22185469c814d1a9e04640d88948829b009c0518193077635220a2c6f90cb2320411c8d3680e7050c0c98191031e009c051809704621ca437d86fd029a05140a784b50d5a1a8c1cd84cb0df61be46958c831a5e349c61984b71e0e01cc5c7414f8d5a1a8c1cd84cb0df612c20a2c6ad0286064c351818f0736132c0c880270146025c05082310e52053c11d825906060c0417f8511028a346a180c30118863c1c6a443018dfa3f6217fcce71a8505161188729004e025c05181430326053c0c882590606063c11d80b1029a022c7ca8f2306ae14446a98c430c2a051480a8ce284b334ac6938c330a221d2a11dc237183e3c1c645414f9a1a30bc68485111e0e341a0a6c6ad0286064c351818f0736132c0c880270146028411887290df61be437e86591f7205340a782590cee3dec11d8d1a84b31bec37e8d271a920c0c11dc4b71609053e01380a10df219640a18193012e053c11cc6771862346c7838cd6829f050c01386f904623f440c9839b0146025c02886fb1a9230fc2888d3f080e10a41ef414d99fe19dc6844143804e028c04b809f04621ca402886fb0df232ec6118cc71e0e33140a18cd10c2a053c661814d0652066c3918c790a22045c4bb83bb02790536013809f012e308c0518cc71e0e331411887291976050c66886150df61be437e8cbf029a0c0c1a88b0f19820fac2178af4829f009c04f80971846028c6638f07198a08c43948cbb0286334430a86fb0d461be4356839b06ae0534194819b033e1c8c63c84cb0a223ca20a6c027013e025c61180a3198e3c1c66282310e5232ec0a18cd10c2a028465e808b1f2a3c8c65f8c11060633340ce8c79016205141068cb6828b012401481bf0f2208fa0a1c027013e1be43398658804f08c47ca86fb0df2009c0a18ca51d7e32046584143804e09647ca82310e523c8c02481450286063c0c8819309920dd404a87510eaa21ac42587690f1a1f6c408823b190208e40a6814f05fd08e637c86fb04763afc180823907e202c40a883031ee6349211ccc93047234ba180c6fb0de21be46808f8118fe343468880b102a22f1419084b28477321c6828d23047302c41818150828705140138f9504621ca479180490df61be437e8143033e0674264823b04720fa475f8301029e1da4435875107ee02520a7c14d029e02c41818c82860308c4013819f09923e543948f230092291c25c8094847308ec0a1819f028a009c37d86f90dfa0c0411c834d1d7e0fde25a8f96869b34f466187bd088a05b47b54239860208ec11880270286067c264819d028a09647ca87291e46012437d86f9012a1d3c3a8886910d61cec3b4878d0fb608e41a68ebf07e202c40a88303197e34940888759160d0fc66418c8907e22c1a1a6cd2306061d1a180c23b0462009c0a1819f099206743948a470a9908ee11880270286067c264819d0e52320468283e91a460c0c3af4143828a009c7ca82310e523c8c0a1823b0992066c1178293197631fc79c811106020534197c76910d63f92180c2310e5208ec0a18027099208bc1498cbb033631fc08882591f020dd40a28f951e46012437d8169060205b46178f5f0076298c66a808100521034029873b10d21f641fb864b055a2f1a11dc143046209640138375028a3e543948f2300921bec37c80950ea221ac3b487db065e066c117823b029a00440588c8718fe3afc5838c8884771be437d834d1d7e09642a48f9504621ca47918049012a1d4443587db0e9e21a439d8145047631e466281170eb62c1a11dc6f90df63afc0b48f9504621ca47918049012a1d4443587db0e9e21a439d814504b205b411d81110eb62c1c61d8f5f1e36337a3adc0490eb3001c02a434d82d2009c12c8f9504621ca47918cc3190e05b41a6454982d23e5411887291e4632ec63f816d185e3d7c78d8cd4865f1d5442588110ea221ac3ed878d0ed23c8c37d86f903420cbc0a7814d002215241818d231a5e3afc5838d248a931d5442588111a0a32ec68685490aba156c7e4473f8776342a197c6fb0df205a419782390e6a348c65f8ebf02d605b46928c5d1866185401d83f7081a020239ac6fb0dfa12d61818b12847333446978a710606094c0a8800f04710cbe37d8cbb060234342a481a51f5225ea0a1c23104b2009c1ba8f950e523c8c0248143096a1fbc0cd87c309920cae3ac8094828b009c12c8f9504621ca47918049028a06440c9810d099202cc1ba80950eaa212c3df875a847b0c0c37c86fd196508de6478511191105266a98511046d051601382310df61be4197819f033a051426481490e6a0fa475f8c811f2e0c0c39f832b04791cfe649844b19110cae024832a87d306740cf80271f2a08c43948f230092330c64383e9016204443bc47358e5234146408a468993132414882931a46320469744c98e5234046828c810e6905260a2832f033a067c0138f9504621ca479180490df61be404a875110d61da43c683e91d7e320425c81490296003c058823f1e4a324a0a4c32f028a12e43a9885d0eba1d3c4348777033e150437d8149060628dc65f44b98e9e21a43bb82310e521f3465d43e9990e341469180b118a10516197819d028e1324049875f028a08f625c8cd0828b08c43948027148e024c0a3816904b23e54791804902d6) (q (ReplayFast.packedGroup 6 0x13416d8548846f141c2ba40758e0e1c1437e8439030e08dc1818073047a0b6c67b8cb900ea30aa11ec6fd18f2322c03a8c1e846f342465d8ceb185e31fc208816d05b626ea059c6af0d462c1c17884b900e20e6c0d0814d016508be4a48072829b1be432c84b9035e0ab452f40b38e0e1c1411b843901660c0c16a807281671bec6848ceb185e02cc20882db152501d60b6841113a101ce37d86f90dfa2a2c54283ed150501c60328f4b04761ef442980711a4a33bc0a28d231d560d5c2dd8073190602c403a86151a020fa46468cd9005a0054393886b0ea21f3c04a8f4301321c8a03ac07319061abc35182f119de08ec0a28d230b761aac2eb86f91ed901ce677823b028a348c2dd86a30d56175c38386fb01d6063c3c08cbf0a221d1c30a8d0107d23eec0b6818713fd01c6351823b0d56175c357807119ea351c7b282590476351c7b286a30d56175c38386fb031e01cc5e08303028e341c50a8fbb030d01c603a823b10a61a8c35585d70f7a3d2c03287070d5e1be437e8b0705e208f40c9854d029a08b46468fbb049a09440c38253037608bc17f8cf318fa32e41f58cd306ae02c40b6802d013200543a4807085ff0b6c6438c79183e16ec04c8d50845f009c17f822f19e630142da83d719f508be17f822f07ae34ea17fc6fb0dfa2a245618147138d08be0138c0b17f630042dd816d138d053635186ab0bae1be437e830105fe0f5c0a68cf319d633ec1818615045d153635186ab0bae009c38386fb0dfa306467e8c931a7a0f5c16d8d550b722a245618fbf028e3eec0c389c6847b08ec37c86fd0fa215343a740758d4608ec35585d70d5e01d467a8d471eca08f412cc2f10ea508f669f87070e06063c0ce8cc50ae2350c2ae8bd280eb08ec42986a30d56175c3578b0705e201d40c9825900d63eec51b82ff029a08f41f5414d85b605341818c7e85ff1be437e875906060bfa180c027180e0c0c1804a378d461aac2eb80270e0e1bec38286f90dfa306467e8c931a7a3efc16d8a8b150a2a241f68a3684b31a8c35585d70f7a3d2c38387050872061c12c8a5519ee30ac65c841102da279252ac7050e0e10e45828a7714a9096637e8cfd19263534623825905b610441818a8280eb1abc3518b0705e208ec35585d71e961c1c38286f90dfa1f443a78fbb049a094421c823704a606ec03a82d514e12c1e381875d831e0d1a3a7c74f1a1909660328d4d04b23fdc6688411013a00b47ac46f18e061c1433c8707087208dc5838b0d0eba0b6c3788cf70cc233ea586ca551ece19245774b0799fa0b6c37d8d4d04b205242088a9294c3009c60c844b180a01345304b058e0a1c1c21c82db1916307c64384110b762d32538cfbb045a295453b83eb14e233da52ac6fb0df229545614a778b7634dc61b8a7188222a8252acae107da2a6203ac0651926353412c8ff71a7a02c41ab802d0822027403a80150e9329543a442378e0a1c1c21c86fb046e322c60f8411167129860138c05181e300c5fd8295005a104404e8a479eae01d23ecc02718120e6c08687d88e6b1cd43aec511046e0b6c67c414d8df21bf416d8c8719261d740a64a37950616e421983d11aa90c0601386f90dfa30145fe8301183125261dc84328fb71bec0598ac88eb31aac3518d050bae1d6457247d9877e34ac65f87070df61c0c37c85711a4e15745db47d186061be437e8cb31aa6144439a47cd9a7e029c66247bf9a4e029c65f478f804e30040538c0e8ef31984571474f8d561a8c68285d70eb23dfa148c74f05220a3c677474f8e9e34023afc04913511d76649861518fd1d4e3a98c888eb334442dd8cea8ea70b6c572474f852a33aa3a5c2d90e751d1e67781450df61aac35186f90bae348c2dd8bbc8e7f199415246f18df62f1a325c5410c9519ce79881aa8c97114c3838703034615742b886fb17711536154824c8a933cb404a44c9851e29da25cc6f91f4d12d616d8ac889671f3c258c86b0fb50fde37d86f9088610fc79d43f1809202543a788690e76015c0028d5087d733ac7dd8c2a87d330cc7dd8d0080ab025479780f0800f02543a7875310d2217439d87d100aa001c1cf437589da15d21a6c6fb0df2102a180c2db05ff185454542599a223eec623423b8d561a8c37c823a84630194118423b8cb2197433a85d284730b6c397423181620b6c7b8422f8b6a2c720a6c5bb163905161178d2e82871be450e8a190c922852039cd470d561a8c37e85d71eca2c82013c6f91f2a009c0508097014601cc64f8c2119563c1c7d38cb080e7009c0518097014208c437d86f90dfa050c0c8819300e63dac0a2814d047208ec6958d431aa60c0c648423b828a1bec37e8b13047208c401380a1014601cc0a68145012e3dac0a181930322063c37d86a30df21ab41818c831a5e349430a823b098a3da4694423b8286064401380a300e608e41818d270776348a11cc231004e028c03981450286064c0c787290df6341463f8d0d1a1208e45c984ad0e7d08e61188027014601cc39481430326063c6848d050d461ab40a7c3bb0989053637c86591902345433b8d36828b009c04b80a300e63dac0a181930322063c11887290d461bf4356810d016608ec18181451a8605342628d41095a2c2a0a6c073004e025c0518f6b028a34fc1dd8d34828b01cc0a181930462009c05080970146) (ReplayFast.packedGroup 6 0x1876379861c8c331bcc30c46178de6185a28bc6f50a2d144e37a8512829701940a541f9809a07e20a8c06502a10e8e02783a28743013c1d043f580d20fd21cfc04f073d0e9e02783a6874b013c1d241fd809a07f2100c04d040107ee02681fa83ff01340ff40f5809603d2078c04b01e103ce02580f28f03115420b423f80ce08fa1fcc06907f10c1e37b83068a331bd428c45158dea1452185c6f706150c2637b830882e31ae40b8477f90c621620e3c863038d1df6431882e8ef3218c400477590c62092316c8710c591dce43887de8edf21c43b745b190ba16c23b4c85d10691d36434874c8ecf21a442347598f8a1eb23abc7c50f351d563e287748ea7207c40e4751903e203a3a7c81f10051d2640f87f88e8f207c3f24735903e1dca399c85510811cc642a87e28e5f215441345d790f6175a395c87b10751ca643d882c8e4f1f0c41c47238f862052380c7c310091bc63e187ee8ddf204c42646ed902620da374c8130f611b9e42588108d5b212c3d7469b90961df234bc86b0f91192e43c87008c5f21dc380462d90de1c02315c86d0e0118a643a87008c4f21cc380461590b61a5a2ebc8570d2d071e3bf81c6802b1cc400a45b18e560052029c09f0092014a264c04d099116be05880ef809603ba2d6c6f51f6916ae3668efc83ab1b3c0ea45a980823b0a2a6c6b90ddd152635d85aa8a571be431443158dfa0c52294c6b90dcd128635e84a08a4f1bec29345258df218b225cc6fb0a5112d637d852a894f1bec29244a58d7616a2251c6bb0b61127e35d85ac88971aec2d744398d7a129a1fbc6bd09450fbe35e849e87d71af425243e98df218aa18dc6f90c5d0c5e37c862686271ae437443018d721bb217fc6fd06350bc637e831685571bf418942918d9a3b8a013c027182d014e62c805282d721a43dc8330815f0194057816b029509662c78022847b21543cb423b8e423a3a117c64304fd05c627986cf0dcd05361458149814a0a72038c06506060a540e082db00e1051632184328287013416d8fb680b7028402d41339f8e0cca038c23f0f1a21ac038410d90261f02070c70d068902ce16b872e813b117c219409590d21d9a016cf931f360254016802704262ffa04ac095005a3e6c0138213181102567cd802d013a02541098303004e1be437e8c0d1966306204ec02d004e02741098c0c813b00b47cf809504260c0c0a680270972303c38386fb0e0a1bf45fd843908222bcc0c98c14812b00b439480270426301a03ac3ad098d01ce3aa8094805b00b47cd40718f764042016c0270d5e1a8c37c86fd0d5a01c46508ca917fe3264034804d052a01cc3d98cb5191a3eec126844b192e3084129802d00ea291c04e809919563ddc64a8541031e0f541788c77195a131416d84ad157d01d60138bff0826104465183cb195501ce64c8295009a32a403486f90dfa12e432e8cab0b6610fc0398fbb04a230840dd80b280e732a425c8cab087e1be432e85b3047632640138bff0d5e1aac3568073013a029c6108c95006604340c7813280e70a54026873280e3009c032807100e63024677804d1d5601d442981451f2e03841f483c51a5a0efc2db80b31a4d03860398075028a33bc6928027181201c435786ab0d461be430a80e105e2320c1e285cf1a5a16dc7b640e1831e06743ec40758df21bf432c82ab00e6349425c8d27087e1be432e85b319de3aac0268065052201d40c987bf1aa101d6148807300ea1be432e85b30972349c6778d25004e302403886af0d561ab40d080e1186600cc08681338302086406183ab03b6008a086c03309721c1c382825881c310fc755804d00ca02ce04e8d5080eb01cc25c8d2700e20e6c075818f033a1e0465f810d0c9501ce03880270d5e1aac351807300ea303467a8d47160e0bc464482db01c20f142e78d45077e16dc05987791a7d038637e8c7480eb01cc42980710e0e1abc3518b0705e201d40c98149191a3eec0c380e1077e019401386fb0df230145fe8c191802300c5fd804d05b6112c016816d013227247ac83ed1381038637e86f90292094400e8019049a094c383807503263eec64686a300e601c4032869b0d561c0c38286ad14c210e41e286790b9e16ac1e183b90dce127c1178707030e050c0b8813301c108be38187050cf235346238d5508222cfa0a4c0750d5e1a8c58382f100e6214c0388301077e0c0437c86fd078a05241818cb30e0a1c1c67e8c9305b608ba0a4cd1119d608f42db8d0e80eb1abc3518b0705e201cc038839b0df21bf403a822d191a3eec126825302920efc01386fb180a2ff460a84b482930e6c03286ab0d4629841e285cf0de101d60a483030e6a01d20a4cceb18fe0b6c3ed40758df61be437e8a8b150a18540a4407380e2019437c84b90cba19642d9865f00e633d4026829500ea322416d80b3038208043c1885d18a902ce37c86fd0556341a03acd3f0736063c0ce8cc50f9a350c1fb83f280e71be432c86fd05561abc3518b0705e21be432e85b3097201c403280270e0e1c1414880b3032601d411e830300e631f46028cf71972012c0588033087e029c04a875110d61da40a5816904b32524040407383260b4c0e0804d0df219742d984b90e0e1bec38286fd00e62a2c542820108660fbc3c388130eae02541dc878e847b064c0328d09197633ac63f843f014e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c7d1467d8cfa1c2c3404f19873201042254f1386d21012786c6290e66185a784c733101925764ae890d019a27aa4aec0c9019e257277ec91700de2412775c9370bba24d2771c6fd0e293b8636086e29d8711cc36b86b69d5f0ec41f04eab89fe1baa747c57b0b35390e29c85709c831a44244859e9aa30c9c6a84d598e2635560c381850076020a69dc5811a75354e3a388289aa301bc31487310839353e36b84c08f031eb43c04d4d8c9215f430b4d4b86fe0e440114d49807e021a6a3c6cd1a8b1c6c1894d438e36140c7744d418d1a123a182c30500ad34fe030822a9a7b06e41a34d3b8bde129269cc6c90afa3a6a69bc0c5091d34d630483129a6715e474d4d318d9a0c4a697c3d107dd34b622a87ae9a4f1c6c6934d2b994a158a694cc55190d349e30783129a4b13cc6284d238a0a3ba2277c4ef18a134860dc81389a3f06e41a54d1d88ba15d268dc3710b3534663a4848c8c2b1d2430a4d178c721c5268ac3ed1d09344e15786829a2314042504d0f80c217ec27a83ad07c13436329867a9a171bdc3174d0980c204f2683c72f0f51341606281889a07192c3aa81769a0315ec2ce4cff87da144a67ec4dd19f711ac2474cf988d2134c24747fb8eb21fea67bc5410a2933d631487370cd133ce11a830b0c321ccc3da4cef85520382676c6290e5e166a675c7330c3133a652a861885c71bdc18f82e299cf06e46084ce389b6335266fc1b5068d1ce639c848e99b70aa41a54cd989b6335e2358cd5950a189a669cc5509193346371885f199f208c316868b0b3913de36784f71dd5143e7f1850f01dd12ce01f808285c708d417143f983ae076435b4357888e0d5c1d384b307f133362dd83a480ab02c402a4cc7880a102c29880e8998b0a547a84cc3813602946ac4cc1807632f22a5c5590a9532fe65f85590abe390a65fce730aba390265ec26d010532ee0e5824899730ea40114cb788f62c1265ac57b0b3d32ce7438224882310442078d9e907720ec1cf4cb19b4e04646c74cad863618d42014cab80820392654c5cb041532963a9862e994702b40588d9080ab012c02a4ca1808a008a0dfc1bf04ba3ec264fc58b0daa1ada64ec44f0b6a0e8264cc30f0491325e13c8082992b0cd415b82aa992714fc03e818a9923141c2b74c8f8a121532646c3231485322e0dc853518c532262bc859c990f11a4267848e990b14d442e4c838a6a0fba074c47b0a4d038e074801701c532061c484a498ff1dbc40c4c7d871a129263dc3ef18f31ac42524c7788ea1baa63ac47507dd31c622e8ee098cf1c6c38a4c658c621c52631c56f033e0d1a62fc775107d317638b871498b318e43414c578c521cdc3374c558e9218ba628c6cf1dd131362978475094131260dc87210ae9311e29d8c43870e0faa61fc7f31046166c348848c987711d41f54c378bfe129261ac58303da1522619c39307d5186e315872b0c3530c62c1865c985f03fc615c6d70995309e3238c2098471b5c1754c218e3e0abc33d4c1f871a306623983f6982f0e3421c4c15832615aa608c061027d303e31487330c39303623984a098171cac3c94c098c760abc3de4c0789f20fba602c3930895300e19a8c018dae03fc1754bff848a0c625fec4cd0ad52fee38e8714976f160c18b4b9b8e4206dc1a34b8f8a620ffc2534b0f8a662c12586c8190ac12c1e36b80ff09d61312582c15d0a4d2bce1c68ece9587161c0114a9389ea2a2603083e4950b1fd42474a838e3e0abc1a54a778eaa192a538c71f0e29298606e83ea94bf161c2c2802294ab1cac3154a4789b6123c24680c506da062c21e81a308a6159a51bc475094d27fe34c871493a3033c0bb49c18fce25263ab826690f713e42b54879855a0d2a43bc5830a9121d631582b51ede0c2a439ccc90dc521c615a830a90d301a4031886890df01a4033886290db218441f486b85520d12434c4550831218e2bd861c90bb1c8438a485b88d6146242cc04d0faa3d3c7828f51001607ea42bc5310969215601f808090a7101c205835b1d6121361d0874b00ad212e2c48316908f14e40c5484180560e8441dc74b1fe120e60198080906f19dc32b457385aa03ba2b6c5730e1a15b241ac2db01dd20be23d852d0a9e129a416c4ad01e909662c88258904f14f438a436386ca0d8c35b4305860a07ea0a1c2db0286227c0fc48258052016240fc77f1016144a40ec30503f12056352831290271e9c167481186821c52407c6350a4920162c184a4900715e42cf4801812e00947f847f98a1a05423f7c2a901051f9627384730dd51f8e2af84568fb30d3c1cf416d8e76170a029c02502da014a171c7d9060d0b7617182dd0d6d1f7e16b85ae8fb70ad4183427b84f61c523eccf6f0c551f4625b80f48f9f1c2c1a547cd8f460a923e4c35907611f160e781f28f8716e41a783a08f8318dc13f47bf88c61a0a3dec45f0d051eee31a87148f733ad42cf477b871218fc76984a48993132444f85ae834f069c3bd8f790b851ece31b828086bf143c7f8435d86be0d7435b47b19fe2143c2d7433f867e1c523d7c62f0ea615823d6c7470c5d0bbe08885ae85cf0b9c35482ee8f3707fc7a683a08f2f1b8417d405b8092016a3c7c04d1aa11c9602787248f1b0a2c1524231852a08c23c3c71f1dcd1e0e35c8eae80af012402b40598092016230dc6f30c35) (ReplayFast.packedGroup 6 0x1eb42a088850f2a1034034806300ce1bcc4448895117e371446481dd007a021c325894910f9232603380691c96018c6e2879511121034466808700762322466c06900ce019471880631b8a05fc464c2cb1bd522fe3d68541110a222444a88bf00c601a403281991b7122fe3ca88ad881a229e04188998032092a44ac7ad0f2a15044428889081a01940318067080a101c010801b0a42092c0418db6912318a4447c06900c6019c11e87310e66099c20d861d03ba0db42bb857d093e17c447b48898de6190431e88ef14aa21ba442c325064621fc43e88930c7a223a43ec7950e2601940348063110a22a431c88a510de210c3a387510836145c1b683711142226c23a83eb01b20fbc43e84ff05f222b2442c7950e26019403480630c8218f4477886f10861d1c3a8841b0a2e0db41b888e311aa11d41f580d907de222427f82f911fd21fe47c863d114d1eb63d6887e910311542b0487f90fe23f23d6c8950f2a01a403180670c6e18cc44087ad0dea226445088df1122078c1b88267110a106a44cc89511021eb446486f70c6e1e54206806900c6148445f80851871224644086330c6e018c03388a111be23340f189c1119d22163ab87e6910318dc19188b08f5b1eb4319889510fe1e54389870b00d2018c434841b0832220c22988cf110206dc2ba888511ad220638587130f2a2254319806300d2106c43f88691106106422988cf11a218dc20680e3010a22644ae83711122032444048d1837208da467c06900c61e5420c845310fe21a444187130e1613e40c98574917f057445f48c980ca01a40338ca70c42326a442c3711109231e03488d91d0a238244ac87f112a220c43f879510d21f9c3ab88c711620c8c46448cb8dee0c743144897863a0c8c44b48c991fa18cc03180671162227447a48c78c6e23f2460c3250646223a44ac7130e1622540d9856e91470c8c44ec1e304cd2266034806300ce36643108da2912b21fc27c88951132221431985050a0e221a442c5050a0e23c417c8884913313343ca806900c60dc420d87e10e621dd43fa8493091a1a3472082cd0c5122563ca87130e160194034806300ce234c31b86331136234419181e304ce1e6439a87470832114c2b881a3036e05d4448488791f60be444348838f2a1c4c034806300ce239c31b86331146239419181e304ce1e4c3cc88070e8e106c1b68371119e22541f788990a0223a417c8882912b0194034846708ea146446e487f8f2a21fc4588641112a21bc47a48958f2a21fc44e832500d2018c421874710d2106c20c845311d61c4c38588c1112a0dc40db88d709f215d2462c1b71c85230e0ae8fa0913b1e5443f889d10de2306458864111e922763798a5491331414472837109fe233a43fc6f300d2019c191861b00d2018c0338e9304ca1994422c6290e6210623cac7950c7e232a3cac8f500c6019c3ca887f113218ec31a88f9115221bc0f183231292211244cc87f00c6019c46388990c62078c19188c504ce302c437487f8c7a190c46347958e161e5444e86370c862314379886f0af620fc39987750fea21fc7e188c890ff183c0b888c31cf613fc28488c119f221fa3cac06300ce078c19182670eae3f04033806303c60c8c13387930e5621bc3ca87750e1616742ec85db0bc223dc69888fb0c6a232244ec70b113218d445386f310de15ec41f88430e661dd43fa8751113a22b47e1c5e11f853f1e15b82e8913b3f1c44d860f02e2227467c887d0a123ab267cc0cd19f13f1e03280691d56119c23a851911413f0e31482c70b393f06345864a9f7f139c1f74fbd8bb20c4a7ddc4f50985001e0038001001a20ea7dcc6b30ba53ede2c186330a9132b6656852a9f6b04447ab4fb1869e0e8a426c6230cad1c9642687249f5f01040734fad86e232d27d5c5350941357e36386c317d9048e0918d5e9f532dfc1b88b4a83f306f414a81f89f4f26944d68371134d3e8623a85269f3f16340114f9d927e3e6e17a89a08cff1c7c33f4f998c46331a7cbc1d104953e56092809f1fe10dde018859906ed3e4e31a858f07fa0c5a7c4c1c904153e1e122827e9f07359408b8ddc9f03134c26b84d916e13dfe29f818a9ef714ec1f54f7782fa02027bac46b0919329665285669b83018c0348dc09ee712dc0784f6d851201ca7b5c4a51ed31ac41f5432b80c60a2404d832a9ecf16042524f5b837a07e20e2c28f1eb5070e0e281c30bad3d962c085489ec71ac435284c69eb315e42cd4f57852a08e22eac71f1dc517462ea86a50ba130ce239853b18653d361ff83169e97190c03e843c9e93078c2d0484d802600144264f4780563fc41bb86970e793d1639d82d9073d3d0e32087149e831b3c6a24f3f88d21232420c34f108139ee307854c9adb046c6b64e598226357a6b0cd6d021e35826edc1250242045c6ed40f58402227c07a4e578cee08a2729ce7b1cae394c2da8e589cf73cfc73c85b71cf53cfe2dc85bb1d053cf63688d449e733ce476a4f3b8b02174a79cc7fd102d3b6e2348f371db63b5279bc0cd190d3cc60de87d51e0a1bb40fe82f50bc91d6e3a087d30eb60e7a312c6230c4a1732059c11701651c9639281fa9e5f094415b83149e5b14cc0c54f29837a0a5c0fd4f2781ca037c29e83ee9e4b006c0108e8907ed3c8e2148f1d86b6100a199c29906653c6e05880f48d03)) (q (ReplayFast.packedGroup 6 0x22b600388c10a62149c34f80e90a621bec42e88e5115921f643e8250915b2ebc50c8bd5019e22b46858b2491df1334774487d839621f2476c88517cd23ae4428b7a91d3221444388e711d2033c50748e98de634a2473c8851749235e022843c918314c445ec52711531ad4450c3370629001e0038721118121d643a8afe912716042f78548911f0ab433f4007828208b40038163029e21d458b4887910a2f3a43ec3890895053e18e832513a9001e43e8141045a23040b18893110e058c45488a1032e065446b841f0a4605041fd845f1a76213438d814f0762238411688e71e2e223c22980cf117a001a473c4db099e27ec584832510e922f60d188bc800f001c251826b0685001e1eb83d31aca380c6d38de91be637746ff8de31bea012404b82950222114425b8006829f053c35284a5077a0f4c26148df8de6303a443c16307ce05041168893045a221c46f88e1863a0c944ef48df8de60504116888511be033c38d88750c4e18a458c87f50e66136c470848e910f221c472c31d064a2762443c141110d237662f859c91af235c46e48e390be1b8a470c6910c39237e43a89d691bb09440e588d985520a1246bc24102ca14c421e83fb0716008a46ac5fb0ba1234617a89c491870ab41a248c1832e3e4245ec56718fe05ca0a7c14f099522b63a48c869153006412848a585ea2aaa450c0b701cd226e17a89ca912f13544ac48939126225618e832513a5224e43a8b02910b1bcc44248919bc637ec2ae8dfe911f21d44ef4889863a21d2443c875164922162bd8c0e90eb1bdc43a4883864a033c681487f8bea1972422c4cd108a15642af8cbf09163792422c8451ce2156c71f487d84da065c0c6834290f31bcc30d486f88d234e2422c48b1bfa156c6f0475b81461d6a3dfc31f19e51cfe054873e8f7b0134662454b8886152a0a1c29502851eb61908ef08f3318dc7c3432b809a0caa3cac6bd1d851e4e2278ccc8f1b1c743df47838c761ef2310c0a50f19187e29a8c068a4314bc46144ef8a7e3d2a199c71f10f109d60508cc284e7176c644426f8a6632da0d4c7190f0505d60cb802c823b18cc5db40918e3213ba044c06900c6019c3d680890c6218dc31988a911de0c8c0f182670eae05d40488c390c9502460ba80890c621eb431988ef0f2a018c03480670c6e22a419181e304ce1e643a3841b06e223543c98f6f111222f44038611081a019408e8e311c96024401e8541010e145c0ae88e2823b05d404486310f5a18cc477806300d2019c31b88a90646078c13387931ede222445e8757048e047466e864a82eb022431887ad0c6623bc03180670c6e22a419181e304ce1d5c3108175185a192a0bac0890c4218c43d6863311de1e54031806900ce18dc454832303c6099c3cc874708360dc446a87931ede222445e88070c22019404885410a2e238c2908e2f1d9a047601e81f2812301a4031879500ce22a419182670f321d1c20c84530f263dbc44488bd0e6a1d5c20688851106024446688e30dea192a048c06500c6019c449808702ea00f42ae8e4c81131eb43ca840d00d2018c43e887f0de6047413a8dcf066606a4031806700d237143ca80890002024404782530c8209cc13788ef1b7a372443782a110861e7c3d287471ef21bc420d84190b32374402b845b1ab615641ec8dcc8667047413a806300d218f40338dc506663b246de433380c6019c0348dc50c7a3e5c6e080651b72187c6e9860d1ba216dc794824d032a065c3c282fd1b66372c7e282db066519c62fb85d08c3f18f4032806300d236e40338dc50e1619c430f87b5861e06341a442758f5a21f443f86f30f2a10344438275035109e61ad83ea84eb0474033806300ca1c4c3ca840d10fa1eb4443827504f236dc0ab840684f3101c202802106ce2c1412742758f5a221c46087ad10fa21fc379879500d2018c13a827908a6211213cc795081a233c08e87ad110e1e54206806300ce01946db86390e26101c20285230042007c1ad836103e6370c6dd88950c1a01846e380df0b3236641f5895c84eb1eb44438795081a092c0108404823b1eb443e88d1023906a64548645064622420bec6910a31047643f82750f2a1034389806500d212cc04280830076047445486450646223c3da880d111222f413c88e30a32216c23383eb11a904763ca840d010600ec04284b30e2601940348639023a0c8c44b88a504f221bc45088430ea2146442d846707d6226a08ec40d010600ec019808502d21bcc044800100ca01a40318067115a397c7188d831bd605f471e811d1fe21d0434d81a90aba2112469c60d0cf909e60ae84b884eb1e54389870f0e161c1404480010122023c034806300ce094c320863d04f609e413a88ef1cbe392c72d886f10860a843a3879f0f4a106c20c8f790de2166402b845b1cc2360c2ac83d91cb923463d68795081a221c04188cf80361012466c71311930574463c527117f1ad418c48958c1a0f7a443c63d120121fe3ca871300d2018c03388f910fe18e419188ed03c6099c3c98799100e1d1c20d841906da0dc422988d3110a220c44383ef08e611d4463488980ca019c43848858e261c2c43d487d8f5a1e54389806500d2018c0338541110a21f447c887f0c7223b40f182670f261e6440387470a2e106c470836d06e2234c23a83ef110f140427f888690fb) (q (ReplayFast.packedGroup 6 0x21f415683e7045a1c7c4ac8de517e6282617a8aea92b322144318325107e210c3ba87471bc2278c6f2851b85ea26ea279c2ad0e3e21fc6e3887d0dfa37ac5bb8a09019e379456c82f517c223043c3852d0a363a1c5e689590f561d24279461d8d9e18724acc2b314120c9416781dd050a20e4305895889e7321c2798ba29bd708b443e8deb1beb0c945074deb855a1c7c1f388790c8e3d826f2c335068937861b88fad08360774035828492931eac3ac87490c961a3424845f38be625226eec6091d592f2e5e584cf1741374e29684630ad5373e62a84929b9b0dc479f4dcb89ea13026e4c6d30b99327e37e82b7193d371e1b0840490fb1bf4299887c9b8b0da41ad8c36800f001c13d442b89a227da13dc6fd0e3e0ab413f8281085609ec3508dc3863237060cb82aa90ff001c43f4dbd8de615ec447ceb50b3921fe38f82ad0502108c447887f0d0536ee379857b1e1936de29d841f07de11dc23a840a9b6703540114d8383ba0b3a436cd4d10da330a6b2c50107dd356e36186c5157d342e17c899084f3008c06f827899bb158c40dc81b0dc5326e29d839514c1324e136834298ff0bd456d4b0d907e1dd474748fd8a76221c05b8c42910f14ec1c386eb07d6140406f423b8d9e3afc260847d0815001e003823b110d23be0da899a90eb2024586461d8e3623ba11dc23b000e23f466e887500fa08b41f3861d13be01f41168b8916f615ec2f08863107e1dd4685461d80fa31fc4ef83e70c3a326c4318bcf09b60be46498a47836a264230ec07d178e14fc5dd8bb90af6178426d861d107e210c43087f50ea61b8c3448a4699bb337437e853f11822e2a694c4690efd337643a807d045a277c66e4c9388d601f429f8c93030e03140a0848f1dca216a66ec6fd0a7e23041f38cdd193618742bd8be699bb1bf429f88c1179121d666e8b8500fa277c03e8c7f178a21d417c807d0a7e26040da88f090eb11ac26d887517e22f8c66185e117d21b8c35f86c515d60adc19a8f8c9a1716740ee88d89a071ae438c871499e71ac42e64cdd8dfa14fc66bc8c117e53336249848d05963902662c97d099a13445ca80fd098532fe0a0885a993701f429f83e710861d4442d81410816007c00d8a8498ff14fc0db88f0950b06240c381ad01c923c60aa818690eb14fc42f88670fe61d4c52347b78a7e0554478423b84762384003823b045a0f9c3db8875150a239e30388e695ff1b4c2604a85910a1bcc542817d028e2c6a43ac22d07ce21d465b8afe90eb22145dd47b7847631fc50c822d07ce1eda438c6cf09811ede592814710e21edc3a8885b10e931fe0038bc498bb0bd45624c0f892229c63a4882882fb18ac46f880702f9240674e885a91cf09440ec81cb0a91221e1288021081508ee003822d07ce23f4480888711ce30b435d86fd181e326c63f823b064a280c538846b18ba32dc50a4c5d98ba353263fc325143130e661c880a981f0c9450e48e7800e2404120822d07ce239c5c58b850de618ac46f8b69100e1a4428c814105ea31fc55848ed88fe008a473c8fd000e240444386590d761bf411683e711ce32fc47686f30c5a189c46f885f0fea15dc3438691181e08ec538c4db196e29c2476c6fd0d763afc1f388ed04762f52476ca19019e2f1423584db091e1fc43a4880710ce3a145d78cc311da2fa2661c5df1dc132fe32c86fd1d7e1aec1f38bc7143a033c65f823b17b132fe23584db091e1fc43a4880710ce3a145d98cbf17d623b62c086d311d932fe77085d90712301a473c22d07ce2fcc379862711be287c76b87f50aee1a4434980cf11cd32de1c48d3a981f1b8c24685d917fb0db425248ed8be21732475c695091d239e167849103ba0db422548879202001c75f822d07ce221c390822d110e14dc37e8e910e2a2ff4475869911da239c6078a0308d614dc507857b0c3a117441f856b0fea141c653c8ff091d303e29b8c0e950b221450748e78de60c9406788e711be2a1431348ed91da326e1928a1e98ff0cd479748e7899a134426088e697fb2e1450c8325019e2f1437a846b0a6e189c3fa845d17fa123a607c4cd08ba15aa443cc0f110e23ae4758c2d864a27d2443cc2d110e319e1928a04985b30b450f84db140611ac507857b110a187462ec83f18731fd4164848e985b1bcc19280cf11da237c31384db150b1a445424c0f970a2f5450c8325019e2fcc26d8bc50dea335a605c5790bb633b2603c1ed09452ede2f68f66960b31542484a7197a629c45024aff94062f04538c32514ab15f446f49df855207b414249d58bda351a4e9c5431db5240638d89009383180c25244f38d9e13cc2604959845209ac11349498d9a1732480c2a9066e0d1247fc0cf019a245247ec0070b8123ee23f86b6912311ac42d8ee509192116422889091f31c5c30588f708421a0a40bc807102d23de35c8c5c90a7118442947b58e3a15c22e0c6fd0e3e0ab4205836706d21ed44788711084219fc34188c3061a1adc2e0865c91871c7c46148f18dfa29c419b86a10629001e00381af11e123d618e887091e301f42988157030d230635c8c66915b0acc69c487d82ba149c34f8a70800f14c400385270d622304456889510f923a63248b8090fb08b41f3887d11d62e12456c007118214c429386b10d3e03a437d83e7115a21f4116885d11c223a2472c1cb0895) (ReplayFast.packedGroup 6 0x27d233ec23d0e621ccc13484190c2e0a6c22986470cf9218e25b8da88e1f0c94379813300da18e41f38b7b0e1e078c431863b165d218e03786291b7636f411e87310c8e17644e8483f8eea3222387c63d14a51476379883e837f08b4431406d826618ec31e83e7119a01b450c863b0c7218f45f18a7b16a20c94067851c80db0f9c379806d064606fc41f81330c7218f431d88cd141e06fc03681330c761c4c38747918dda1f52387c06f0de6220c0a0852706ce10120dfc1330c7a18ec46681bf0c7627920dfc06d026618ec31c863d0e1606fa236c695059d06fe5a280cf06461bcc4f5862f0c4e1d2476b884280db04cc31e863b119a11b403681330c7a1c2c0df8ee7136919c66fd8828837f04cc31e870f0e2625642918b428113133457f406d94460f9c09987130f220dc4338806d064a033c31e808905fa22bc1b886f31b7618a4442862f05261cbc3a481be944704cc31e863b119a11b4389870f0e1625642918a2305ea3b9c5244791826618f431d88cd08da1c4c31c870f0e1625642918a2b05ea3b9c536446d8c7a3bfc7868f4b136d06fe7d6849103c206fc236846f0f213d2e31e8f4b14e91b4615b8c95066a1b447b0cf9705d13d2e19280cf06e215ec37986290c5e1cbc3a4859b092617742668e7b15013c3631d863d14953bfe31c863d14dd3bc62e88f9702c6231a64fc5091cf5148e36a86fd18a63254291889907f2327c01148cd8e2617cc4664ee99f2e3252698c2b30d92175a40ac81509492b0e698865c872f128c2a4839715853b9619a8edb8e3e0abc1a24ec38c021a0a748c53102ba149c35886b51d960c5422584290322061a738c6b31d95398636a82ec9cbf11ec6a74e5d8da20c4a717c2f5139d37f664a833518bd374e47582ce8cff0abc33f4d3582c6314a099c1330a62175434f81630a4d31be3688d3498bf3e5c7e34c51845a3252613c45f184d30b622f8678984f17d433c469d8836354c2cf451d80de1a72279ced7059d04ce09987e70a3a27d428e8b85185a13ca4f7c2f5156113ce28e84f313dd2dd63ba859d0bb23512542c03d010d27be1f389ee8c37078c6dd861b1b79274620c826908a627424f7c6f3064a18bc3a3864b0eae2cbc5298b7b00de078c6dd84191b7a09a432384530bb2274614d867c8a3b04cc3f3851d13a22862148c4cd0521274661684f302661f9c28e86f307ce26dc19189e5107e283a46fc1b90add23263548d44907f0dc43178627110a1d1c3ba841b04ba3eb23f3c5331191147661684f30a3a033c19283e714f62d440378be30d3b078c1b8894908360b3c398868f0c511476616813309e61472338c0cf064a106c3f087e70fea1d5424889d108ce0504293451d819e0c941f3869d107e237c386851d13d60c6433886a91a6a2f9a46fc83f0de60c94067871f11be27ae379864b0eb22d545a28c5103c61b447de8dbc907f0c9438f83e7149619c4537469d8de60c9431787490c961d6406783e705ea20fc386851d06320adc34e884315bd20fe37983250c961d6406782f50c5e1d241f3883f1086325454b88df918e01bc717487989a2136c5ca484383c636f416786950dc2123a41fc32505ea1c7c64a869d9456288c338c3710af61bcc31786271b761d1c3ba8647082e37f42cd461b8bb2309a2f9ce5d1132229c338413389e639746168899114e04cc2f9861b13de14cc338c15d1509186e11683e70e3e31bc4d389eb064622122f9c13309e630b45c28f97045a371c1f386f3064a221452a861b16ea191c338413389e630b41168dc707ce1c7c0998c6f0d3a286438f8c6f18be1c7c2f98863110a20fc42183230eea1d1c4d28fa71cbd17ce4d6832311be21e452a85770c8e17cc5034c5f93c6283462f89b4998b1dd47d6469d8e3e31bc09984f3185a3e5c6e3869d143131be299815d1dc61a7c293469d845a0f9c34e851d0a66314c468888518c30c8c5a1c2f513451a76771869f0d321a74293815d168622144318323107e3e9c3ba8e8f0bb217742e989ae968726b41918a5510f23e94503413389e639746168899114e3e5c6e3816901ce04cc5a180cf064a1bf45f98be3118214746298b5106e225245eeca7b17ba2baa5a1c22d07ce2d0a628ca4b15422f760f18bcb85660b3a5a1c6f3019e0c9438f88850c5e237c43c87490aee1a442be8647091e13345a1852d17ba17cc6288bca97bb19c45ee4b438dfa23047718a6d168601bc60d41338e3e371c1f38cc5019e229c7cb8dc70266147462dc2f515d6314e15b8bf7866a0c520b9c6d51f8d04ce19282fd1dc61a7c5fb8c6118a631bc60d85270c96013c226806302820c3c3aa817318b60bd404c8295026533160678325045a1bcc38f88850c5e237c3a48691091e133426f84db1ba6331272fce8f082e17642298d1298bf15ec1b8886303c6317c2cf4e5d803a092a72dc5ff0a91393668382ce9c6320a441587590e9221fe71882ce90fb177477044f390fe21f427982ad1c9709fc1408e3f807a020271ec1ed04fd38c634a84909c5f05044414dfd88a6176433c4dfb8e92124a6f5c22b1bc320e414244f389e621fc616cdc508092f362c085eb0a912dde6a584a492b3120c0b2852689e71c7c1568b7712b213cc156871f179a2e0c6f288a4979b08b443e83e7185a22124acc2ad0e3e25645bbc7870c123bfa4acc4f310fe)))) (q (q (ReplayFast.packedGroup 6 0xbe44bb8be314f6266c0f18cd109d61b0c5d749778bc214044c5495985f214044cc4899871a04c4290852f12b214bc23a83eb05ea0be46b280df1272226464a4871866a0d1a098c41b0dfa0f9c75f81311dfe25dc20483670c8a2f545f988711de20c9419188c10a7a26c24bbc13117aa25dc5624eab834a34aa562ceab17e525de1f386a71ece2f0c3688d43158a0bcc4bb4f6788e63d847694eff9dfe0e4c7a5c35b08113bfe75f83e717aa3bfc2048367178a3d2c7b0c32314f53d2e37a8f4a9dff2f545e2853b1dfe0fbc7b383231ec13d9e27f8a789ec31bd475f83e71e9718ac4038e8517e621c45d74f0d8ef2202a77fc477081504c6098835b070e10223b8c14118a504c609883e705f21dc4203853b07d63bfc1928323136203644924eff9dfe2f123b8c2f50ee13bfe37a862f0ea23a143f28bae8ee31a9c35a84731dfe0c8c3b88a2c9dff0f9c778ced317893b9e3628aea9da71bd431787511d0a2eba752c60709492e460f38e8886d30da42054131880e14ec1c3840b06ce0fac1f782f505f22b3c4c08c95066a04c447ecf9705cd1dc664a83351ec1106e20d8b908a47036421c441b800e148c47e86bd0a5e175431e852108361a7619283231361106e2908a190a5e11d429381410d7a14bc2ea86390c7a11d41f38b5102ef29ec5f1806f03c605dc06283eb06da106c34e87310d1618a20bbc1770ee21d5476b864b0d1e0b3a33ec6fd0cf93776238851290a70c8c0f188528a47001c291871709fe3772438c4e910e137ee76b8dcb8d260b3a6e2c3231501346619189b49a270acc5784cf38daa163435b45238a462e462038883000d27461258318935b0bd417c8934919f0c9419189ac91071af431d853b0ba919f615b87948a47148c00384750a5e1af42ea86390c7a148437983e70cfa26d4506832303c615ec31388850f6a08b41598c95139919f629180070a5e1af42ea863b0c7218f44ac85210cf9214e31387b59dae1dd416787b50b3d19f6297847507ce2a045aa8be703c601bc2bd869d06da0fbc1f58501119e037a291c0070a4614bc35e85d50c76371c31c863d0a4226dc1918a0f07ce27446dd85d90bba191c7788a148a47001c19284750a5e149c35e85d50c7618e431e814112b21bcc1f3888310a6148c1f3867d19b1214e35e85d50c7618e431e832510a608b464a8b910cfb212419286f30c5215ec466806f03c6176433e4b91969a2e445254883968a220c5374ce385f2241266cc2f5154132fe2c381e70a9123f600384750a5e148447e85268bd718e42c085eb094930b63608b4c984f1b4c35b48838c5e01bc39a8747110523f631d838711fa117c1f5803b0879220e20d81770f6b0db406283ea8cff14bc23a827b808a01b602083ea800f001c5c2888300da1bf431d867e82672dec4668a5280db01b413d8639026517063da824a84f7001c4418b8b00da18ec13d8007081600842e08421144a1a842ea45c18c76092c64a85c10e3e344a2e0c5d90b8128961258dc28b830bd4512427b8c76170413d47b78c761eda5c8c5dd1199289655388cd14492c1667984c095873a3c523cd191051288e23588ad88d22e4238ec1e31491001e003806d0c76101a33cc3230c5d147655088ad16991186191884885230bd456f400780da147400382910e2e1ae450c870f080d001e148851d000e1c7403684610cf12396066848e8cf3231450c40078a3a0a4403680070cf21aec6e284090e3e1c3c50c47b58b0e239233ccebf07ce19e438f8bc514f62fcc5ea8a190dea11ac19184db1d4a1c3c31786990e921d442478e85019a2ebc6e5899a8cf32f145f18a7b17e62f545a886f508d60c8c26d837119a5182e06282ce8a3b147403686b9080e182c21085d48c171c5c3058ac30cf11c3e37e8ea28a3b01b428e8461000e101c29b87b5036e1c3a4e8ca0f119a26da2b6c1a30ad9147603681330a3921f60a0822d06310b163178e9b0e920b14247480d88d6334a28ec29100da001c28e461b85ea28a22a2c371187d05ce19a820702e5147638f83e70c3615145f38a810646233428e8dbb0bb2191c61645458e3e3afc1f38407144615145028a6b1da614fc19188cd0baa36ec2ec85dd0d32191c2e68bd28a8b15ec38f865f05fa136c2a28323148e202c40688610e6621f430b89d114e9291e42d814118a6212617a8a328a8b136c23586f31b762214313862b052621843fa880710fa123c289885b018e1514327814b0fba2122511c46b0de6283c5378bcf0a7e0c8c26d86270c561fd4403848f10b603140668141148e0612466c3231199186e5dd8a670646186a4e8c647184d23e61628e9a8a3b2f9c540851d16a9210e03083e2852301b40998007052201b4067832510861b443d3cbc517c62f7437a87a690870c940678169178a210c5f986f508d61c3c6718bd488c31184203400780da001c2034843978a2f8c5a886f508d6033c1b88b048cff0abc47c429180da220c003884302660c9406786f307ce189c31587f50e56117c33f86471b76185c5f386910afa123c1488bde908705a4387813307ce0c9406786f313a2189c3158ed70fea201c17a884315be2eec4f5ccbf18a527463798a6719b229aa466c1e31b79220e036840690a7221452a8bde8e1f102c00d807f10a504ce6e2840a80db01b45c281330c7a18ec466806d0e1e) (ReplayFast.packedGroup 6 0x27440c4801901053bfe14d83429de311941ef4ed3992e0d2a5c8c1ef17213b460ca81349ce3335c18a4d4d9252135c52d4d0594ca16b452d4cd7857a0afc0114c338dea1bcc5e149eb881610ea4eac1ef093d270636186c5156523ae3798ac1152a18ac4038e8c81130224290c52102ba13da406c35b080917b617a852289d311cc29e8fbe8477140c75640898bda0e34406808909d22f2411d897b0da20bcc564423b8a7a08ea274c53d09d213341f7843908e6036406e88eb13820c8c52e84d71255270626683ef08e61ac423386f50c56201c4ac89eb176a3a3474481411d9a180c24f49598a86135c750895691d72ebc26b899a89d314f447589c1064629ec5408a7f149613a422a83ed12b229724e0c8eb0dea14f4314862f0e661d4c4e08bb713d60fb461984e9176635344ea8baa98672fd45da8d4d1d662fb44d08977185f0bcc5784bb78dea18ac40386270ef214f42a18e8508e216b469583ed0282068c62981851542036476a895693d72d542748b3493832fcc5f88b5109d211545d785430ac123ae37a853d0dfa18e461789c116aa2fcc31583ed100e3a145da88bd88e63efa044c80d011214f437e863f087622f447589c18646230454048eb8dea18fc29e843b00f21bf4325862f0eb21d4c5db854311822ed44f585c11866301457880c503ba2f2a45ec0790c7e27045e4480d871a335c682880d11d622f41918a7f14ce292c22a83ed12b229747598d4185f224aa4acc54310ea3a1245ecd050de6189c43088bd178e330c5e089770fcd22f668286f31a8239c41f689590c521cc436d853d117a11546528419034601ac0c580d91d230be47ce4e71966a3acc6dbc2f912ad3506379862b100e150c2d684711d42050417a8c53154123ae31f88eb0646170442448eb8c7e022429e843b101a335c37986270c5e21843a98bb711d6150c6a048eb80f218fc68286db13d6170425288bd0bb2330c43986c511d535062e087e69a0b14f426684d509c20fbc21c847301b225d266bc38d136232de17c899a98bf012c79a49c193d627025eec4ff1cf52ede29e863f1da210ec2298561099a0fbc21c86b10d6a05fc7658c04936314f406c850108711b9636a82070b0217c42e745ed871a2f5453583230de62ee4044853d0dfa2f745ed8c2f17b21b9459e862907da1ccc6a68bd30bda1b345db870b06251b9637e853d185e2f645ea86f30c7e0da4768843b176e1b942298bd302fe19244d84c2f8c7223da5eecbd514d60c8c3798bb9101a2f645ee8b3d0c520fb43998d4d17a60bd40b98ad497bb18fc2e0861c95730cd47e349eb8a7a1ac42c385851b660faa4d8c6290e6e19a42ec84a51ce2128a372c43907d61b9463c495998a632540a0822d02f923be23383ee89d311cc27483ee901b14f43d3c6bb0c72175234ec38d0bd50226044819909ef067c76c441b8c7e32da1b4c6bb0c7e1c3a044c52106d202242908a8109ee2122044c52101120da6203853d0d761bf431f839306d21c5425286e51b6e0fbc21c843d02fe2562044c0890d3a1e9c19185210de60f9c314864b0c561ccc3ac880708363a14406441b8a42106c1f388bd1a9a101c31f839306d2112c25281dd11d60acc16782f5018a30cc5da48eb8be22b9245ecaef17ea2ecc17b8eb3133d20365e487e785ea2b223d3c52109ed1a76535841b0a42022427b86f307ce0c8c31487330d3a27545ec8d4d17a51a765ed861d85ea2b52291c2f9126513de20383930c7e170211dc5030a4502260448a7a82630cd464a86d718bd022620d813109ee08ec5c28bd50d3a18745f88be303c60224313868b0d1e286406782cf0f521eac397874904e616746438be90bb217845d786d31a8a2fca044c69d1dae1dd43fa82730f4e286406782cf190e1a541598ab9091e2b8423d83ad01111e9e3fa8ed70d3a1b4450c80cf17e60b3c26d88ea8c3b04c427b823b170a1a741f38a190812033c3158bc50f4e201c4f544098dea2f12133c6270c523b5c11e82cf04ce01ac682423b82622f545c2861d08120d9c5878f6109ee08ec5f1837116a118767b0853f0c3a057445e461d87ce04c427b8b8517c62f1437a86270c563b5c403885b0282314c5ee80c5019a23bc0c245f98bf2351a11dcbc507ce17cc76984cd09b608ec5f944f789ee0d6c202838909ed17ce37a880c8813102429985f30fcd13de617869d0262106c1f38bd509ee2e145f889b114f628645f98b51019e329c3f087310fea18a4643868d175e18742474ca788aa01bc20c49b18d3a0f9c26d8a7b14322d44067845500de10643f087310fea350431444f789ee14c431f86fd1362335a562cf5507bd26c631f82f515d617062e08c9489ef30bc0988bd50d3a26c45c28bf3178a0f9c37a846b0c4e3b4c3fa823b09ee133465349b19d7e1a741f389b1158930be0988c2f1acb14cc3f385f30c7e3a42617cc2f080e1aec37e863f0a7e1c5438d8bf2985f2f544d883e71ec23afc562c2f505f22f14575899b185e3b4a4d8c3670815256635886b506ce3b2c204863f089522660378c2482ef078c75b4131913204c4290869d0a5e11d4293814107ce25640bb49778daa37f244cc38d026214bc23a889907de13fc5f94959826211d45628899883604c4290869d0a5e11d4293814107ce22644ac838702ef2d440bb8a1892b31a741f784cd12b2)) (q (ReplayFast.packedGroup 6 0x78c1598b750d4e1ed211ec6d105fa10240b4862b0c4e201c3fa823d178a2ebc5c285ad0a863cdc057423d8c5208f431588070c5a1ffc313871b02d215ec6378b69198a042c0da834b053633f42358fcf1d4205040578a5d166a078c29f8c36815f189c3fa862d1032133c6438d2b0ac202bc053832e99fb2d8c5588ceb88e21dfa662c7f5198a11ac0be8975127e1dfe15986cb0efd33165b18ab11f0e259a637c57b0c4e1fd46628b690a86297463788cc96d32e4c5648b6905661b2c6944cc5998a150c4ba817d16c533165c98b691e6e25ea30ac15d11410b060a08184838f3bb402e81c7064629ba0e3c6d1038e0b0437f8f610af60c8c52e8a4b146611c41f682b30d963b7c74242c19ec214fc0e382c10c2a30e66a186a718711856368832314660bcc49542c18af61b4437f832305920b0452e8a531466321c23886cb0c29071e45481c6991f133c6e648f78a7e23da637c5d9191d22a60ae88a91805237638b8c6e84bf115465242578af619ac12b825f11ba1862640cbc70b5a2eca62dce9d0b5930e606c8503094130de134806b030d23de31d88f68c3315ec30c4c0382ba13dc5874b658de63ad47474b398eae20aa598c0d700f20622596c42d030d2b0e314857b19d52aae1c389b094ab006400e80e493a73c3425d48c99e12185a20bc3ed082d22466628626837f0fb41b88f7511221fdc0a08733037e0c62453c68304320f7a437c36307611ff61b88ac28b8306140c3803b01c9159679c85608a3b0f9c781436988fa0ea41b543138a163aba0b8ce9d1f9d0226403851480bb022402e85650e360da40b8815d0a6623244e88f350032007464780e482e30c4c191808900ba1c6c2b285c102e2323c5298f3d14ce297451989d312550c4e044805d0aca170428e886f0626102431387f50c5a206431587fd0e360da479e8bc5114e1532437c141081218ac403871b02e22f142d68bae8a3b102428e808900ba15942e0862b0c4e201c3fa886f1f7a351473d86a91d96274418c849f03a20f3c113486f8e3605c41b4814114aa21bc5b44a558e3605c40ca814116ca2e4c67c8c87018a25ec28481b502711476044805d0aca1c6c1b48b510e360da46a384091e7a14741918a4a8a3b2cbc59c846b0a39254e01f8188914f13340b88509114e254c235848f019a25bc4cc85431101254e5558b5d12c222fe23885431da9229e5968a9b1662274c4a9486f8b5a2cd45b28b628ed70e4424f45c180ba02243688b7317aa29ac56a86f306460acc3028d450d9e1b345cf886f17a51596301805c862718e438b85fd1f8e1aa41894461871210ca02ecc81011201743b585c10a8211845ed8dc510b605742998b8b0c5e1d1c5fa8b5508aa229c2b284cf03462ed40c3847b00d612d41f3841888c3022402e815d0b8215046298c81117e11840ae8c530a6602244f784db14aa1bcc69581a31aa929560ae8c5a918f0bd457348bf80ba0574629861c914f18b440c815d0a6632942b081a30a82061c45388c690b71bcc5f9476b82ba14cc7de86390bfe077c7e3837f0d6a101425a45c182ba14cc6b284b886e71bcc316436f8b023f62119c3ad0b0217bc32c8dc883bf18e461b417d819a33f202ecc8100ba2f246e28c3302fa0dbc5f984cd08d618bc3a88bdb099e3f2c0a081df16aa3a846898541176a08cc57841df986618bc3a88fcb02820adc18c822d16aa11ac1f68ea114aa15040ef8bb486df05f4619862f0e9211ac24780cd018a17cc1b6875117e62f6c7e581411fa20ac415b8b5507da3a847428541176a2bc44d084f5046734e40efc8bf17d905f60448b8a80bb01740be81c78646299a0becbb902fa1f9c0e3846902622e4a0e3c4db081218bc3a48cd3091e0db4066897b066a06d41a3870b0b8105f60448b6880bb32040be8fd500ba0c8c424832309b611ac629814114f6292c61c8e8c80bb01747ea41c38b02127a02ec4db08d61bd40b482fd00ba18bc315862705ea17cc66c87490ea20db41b9836f091e031406680c710b605040328fd1056224fc51988b915d60fb47508e850a822afc0a584f50ed622fc2d88fa503be15fc11981c3038d216e2358e8d15d5017626d8c03056e11ac37a862f0be61d243a8836d091e03140668fd10282216c7e785ad1d1a266c209840f0a822ebc65280ff09ea068c7dd813700ba0efc0418dd498070adc26d846b0dea18bc2f987490ea20db424780c5019a3f440a085ad12ae300c59a4fd9875a37227eacfd5064629aa45fcfbd0bde0eb436985d309823e5c45f4fd59faa18727ebc1b515053f5637a862f0ea22f542358c5302823a3459e4c518daa31425e6c63917993f4e31c84a298a30eb42e9417d811227bc0448a530646314c0a08c5102f93f467de8ecb13a2112c00c87131f993f3e23585149f9b020c0c44fcb90b62d541f68bf296cb11ac746417d96ca2cbc5b48b8507da05f27e4c68919a53f1e7de8ecb0a91102637984089f8b07bc2514b658dea1bcc5b24fc38b0e079c2254c818c7e05547de860719013f06191862c9f7f2dcc27089669d53063c7544fbd8d66161c4e84fa788d2334a155ccd7055502760da8185032a04e2003c0070139245e17a89169f4b1b143608ae49f1b055462948758b5a150c43a4f8788e23b5240bc57d0c92186228bc561102e145a7b3c6c510e53d5632c85cc9e6b) (q (ReplayFast.packedGroup 6 0x6fe29c838708ba1bac21c8477037e1c2c30941bf8a7215d40c0840b086903b60f18a72800f23ac469800700ba1c840db80ed0a721bf44528ee7118e1784371885f0fe6202417b86b50d421c54322877918ba11ac24780c5037d0bde463861508123b9c2f08f6110e506fe39081b70a7206140c5814119ee1ffa003c05d037e1bf402e85390e42001c3508715056e1ad40db80ed0c8a1de417b89ee91d706fc02e400781da234c42488d313de185400348d380ba1c840db887090a7118c46943758de62e12076c05d01da06fe0db8a8281db06fc1ba86a100ba14e437e80ed0c8a2172076c05d0a7203b40db872109da34723ffc5390e2a10c472140ed8d421ad402e85390dfa06dc390871501da1de60ae8b2d09690dd602e86a90ef106fe0df815511d506fe1ba81be8a0b078c53e437580ba117439081b70a720dd20dfc5050ffe245c4298bf3179206fc5aa485380ba141439081b70a72057442949178a0a1ffc5c548eb80ba1c840db853910a7274418c8187003232f41a547ff80ba14e437e8d030c8a18240d445058a0a1ffa27bc15509ed1ffe30a80ec8113022431546d180c2141c1f240ed80ba1c840db8539176a2e2c5e4845d118a15d42a08507134203b47c68af081db11a436580ed0da212ec0a087ff030a1fcc69b4719967209a2282c05d0a7206dc38c85051a391de638c8d22846f117411b461b88d611c45b042578bb6192412b45ab8a7a1282290c97d09b22e52099c15d18a502be17a8ab4813b1354099405d9f1a027402e8291015d04ce270896a826313545ac40af80ba02740578be6813b02740988133026202bc5f9426781b23442099c2b7141104c604e82b705621ad4099852104ce04c4759877884cf099c099809d056e0ac4424857b0de60c8c17a88cd0dba1f9c74d846b1561099e13385218266027415b82b10d6a148409888488a43027435a8c0302660adc15888490af61bcc19187e7119a189c36e8e9b08d633f211dc4d514b904ce11d809d05621ad40578a81026314f42bd86f310a502760998bd5013a04c448b809d1d66274c09985ec813b245c4e981330a423e3430d81e306460bd45598ac108e202742f08ad111062a5447583ed0b5502764e0853d10fa17b426680d90139274e09989d2976f1b4c35b89778b163e7a48bc23b02660bd47c68ad491fb163410285d291df13445cf480b86da23ba3b8c4d9130d0cbe1c083ea82671dc4405832f09c213540998c0914ba3acc495432f865e1dc64bb880b02661dc47598cb68ee329ec37a832305ea18bc3a88baf0b5a1dc4575477985f2245a197c80b015e04cc1978eb305f204c47ce432f826614f44bb880b0ef203640da818502822edc52e854308e21b0c424832f066a325407588fc976f06d437a850d0646233431785e10ea22a0c6404779826625dc4058d4106460bd446685dd0bc21de455f817317551de637a86270ef2150c23886c3176e12ec69588830226267a604c6e1119925de4bb81310c2a1f9c4054b318e3e30224bbc1330a42202c4bb84d5172525de40581330a42299c5e28b9303c61b0c43e82f50bba2b244bb8bc0901702bc11d880b02623acc57888a985e62682405cb31015e202c62981410dea2ed44548a8090172cc405788a102822ed4286847110152dd672482d71c212cc6057823b0a422f224acc4e71819221636a82070b160eac2e94133847604cc30a8f8d1412136c17bc849000f233442485e108120c8c0f182f50c5622145648aa115de201c23585f30a7e0db4003426385ea2bba11ecaef05ee267a099c23b00ba2e1409982f50bba2ac44bb8b80800f18ec22f8007086615041f38512847702bc02e8be7015e2f6c0578a8112b208f405782b705621ad442d8bf304c60c8c0f1815d0a6612d432588850eb22d54167823b019a3e7211ec959015e08f4131c85b17e62f2419181e30af611ac32586270eae1d643fa817d134206d45988af1192a0cd411683430536098a598c2b30efe0b3c5da80c5161b13d4608423d90b605742998c53063208b4578832304792b1e36b8ef893a702bc5ed496988fa162c613467186e219c47d64959815e2e2a41ec06107c1095e12b862d0c5636f4427872b0cd6095430c425784ae213c411883d1a02096c30c48bf961a1862405cc33101615ec53c8bc311530c8c62d480b91520c8c682880b146122a6313862f0efe1d442d68ac690171dfc405489183c6296a442c6f3112121f63718e971a011ed626f84d112d11b4636580ed065f274c28a40af815e01745e7832f015e2f52197ceed115215ec37980af0da22ee4535832f0d9b0c8c31345ab90fa2212197cad519d62e7a137c0791efd099e2a9826e847714cc0ae83fb1662335a0eac77504e5071e38d81d4815f3bb40e386d100ba05a417e823b115210245d28bbb17c62b7c2388543056618b43158d390ffe201c5ef8ed50b5a1b344c880af1a862dea11ec1e30566099a11dc1c70da21bf44548409047a14f42d5823b11ee18b431387ff0f6a22fc2d5853d0af60cbc2388959176d1ed65e2857b0f692da6179897a84771024316823b0ffe2f1445fcbaf15d622fc4cd45ab8a7a30e211dc57b0e3618b431486270ffe1cbc3da832f08e2150c2d5877f146624fc46685d9047516ae76a8a3315de078c13985ab15c90cbe52e832f157d1ed65338ac9065f) (ReplayFast.packedGroup 6 0x11a4268848e94ef0e3445e48c98a6a13e460b47ad94ee1eb2289c3ed1192144a751c6431d4541361038228883b01bc20e49df8c82277a825c3cf09453ee63548fb8a09336542cc8d9e8ba71b5410385d30d660ba21cbc63f072d1e0e30687829cbb183c72e50478c7e1292822c0d301f213ac09d4f698a760e4c7b48c04a087410412082aaa083008c0b28e70a07f091481ec081050540ee2c381e9180940e62ae81aaa06f09cc2de81dd03ea088281ac2f515ad40ce1e084ca9aa710746a985a0907f0b24165883f0c4d40c60db856ea05f091464a502d859609ca815c061027e063c09d442f885e2152814c57919d91a6634c869f0326063c262498d8bbe26325b6cb6d09c2257a813c4db09be25fa812c0cd13e5408e26d84df130540865c385db16fd407e1d68644a03b284c2ed8a1aa03706d409f5019819a2672504c0cd13290cc60868330904f28244c3430b856a08d4185451f8d7a209a1b3c3670a3e102a80bc9c10045215e42b90158332129a61fcc3f11c540461208318a01f07b4806c6410a91402e29d839307dd32060cc8c809adf0124025804f1add35de6bb900ea0131784503500788e61b5c07f84c6a00b1af437d852f0e29400e29e8fca806700cc0415001807a020a583c473160d3ffe02183ee99ff11c467f484d81fe04ea33ac67510993ff631f84a29ff302dc05d85269fef14f41f5484b8ca6212a7fac2d31fe93a963198ea497532ea44ca84d316fd3fd614a81fe965b1a9c596479b8b720a543cd4ff3840e088a7f7c53b087135ce0898125025235ca7f6c01d01bd3fae4e080de9aef403414e4d6b9ad635dc0888e069ad7049c08a8d6a9f5713e47d54fe983c63f4272cc11f0346376c72c40719b3a363c6c88d9700e236627f3c67301dd3f9614382a49ebf1904252426d9ebe09b40ed4fe1806a03927efc36107613cc62db8f290f121c9c2f148598b723cc41d0401390b20e8400680130f1d158622884450ac13dd63198f748ca311443284fdd85520d14385827e9fb70ffc42b4109816a04227eac0ff0279158e2a185629d9701847654fd18bc2334666886870d0a223a789c6b11e2612d2452c8a5123e136c48d4a4f94a229a426e8928914b138426f8a4e8ef322943bc48c18df218d44604fcf840e0b9a7e5ce8907dd3f1e2fd822a9f7b17ec1134fa183623e7e19c834298630aa43cc467b855e1c7c5e686010cf630c42a44f8788fe131a302c5f90c0a3cf4781ce8704453b660da834299e315ec39787331e061672156c2ad0e3e0d22211c42308c91e9631e85d4859b0b3424846f1862a1a8438786350c863b6222cc04919e10a8605482a108b21bc43d24377881e0dda3ecc44d0fb10766126824903b20c5a7c1c6230cb121de319860710ed30d631b860718693dd62c1852a98fb18cc2c1860718f93d862978fa09a770e343208d3a9e8f051c2d642678a7a099a184c2b5063a0c2279cc38d03bd3b7e2808ede9e6b1bdc15a85d69e571bdc4394f0d8c1e3cf2784c4690e731ce43714f038c320774116827e9df3142477b4ee78c823da42254edf871a31d269cc34f1e8d344e1c68d3a8e7f0a3439f48858bf62212598c60d1661231639088c4980b18fc60240e98a5a03a24b5c53312d5322e3208d1298eb14bc63a483b8de634e23adc04b1e5510de3908c8a886b10dc3898434800704443ad8eb90f8e0044001883a9dab019402a4ed196b20172765c3ad09ea0f8a065c0cb19a93a862528cbf1a953a7627e8faa9d2f1bdc190862c9d1b177c4394e8589fa237a72dc06101fe13d409d49d585760ae42c088851a9627545d84e4984a20a0a721c1051ec5384607b82ec9b931a9c35480c2975b335c01180d102b211fc5d64d658b0a0e142524d4d9da2060a6a1c2e7041a152469bc6b30d4a0baa694c1b7108d348e23584909a3b03f409e4d138b0e07a42a44d118316061c05b8caa9a0b010c0724d038322060a67ec02302b239c25d6c0f9018525866af896085c70b8c5d64cf7846a2222074c54f01d133ae6a68a6896b31bf45ac4b258dee1bcc5924b138dea1bdc5894cc5870a11dc1f54cb78c72396a640c19f062925ae0ad896a860f08d41834c71808a1292637c1cb049d04867c18121021e35ca62ec197068d0d360c3818b069a02dc0cb8043005a316e1ad802294730c8c18e8a389873136c4a047db863a1f6a1a6c021032e0d340164c3786ce100a604c2ed03360ba25b3cc09150122b625b80548c37186c4568b669867055c2934c278daa2ec435b4c1185da02fc35b4c0997e608d459548fb8dae23ea601c2490a492ec615c8bb097f7067409e4bb18576008a0a9c15301a206b40c14b958dae11fc15d86b696bb14f4744802301aa12825acc53917f52ce607f82e6965b1ad41744a4d9f4a1b8a504c97b0a23150c4ba43578a220d5a4f7c53313a7055c25a49c1817202ec35b497d85760ba24b5c4830a4d25863608baa922f091419b815505e1217629c885c800f017429c8007099a1c846384177864605da404c80909a2137c4b748eb89b2258a469cb87133a134c5d848a5914a134426f891c914b293426c891a90132d7426c8960837f31dc0df47ff8da6173a3bcca5114b6134c49444f785e62672003c00700ba13e402e85390e4206dc27b856e8c8b131c0ce84c08c2b1b0c5d946138d8a2bba17bc1950309)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c3568d9110de0b4c3cb82fb202636846d28da71b3211341ce8f2f1b5a0f1c2da88770cee41244c645af831e06346c785af1b2119d63408d5700520b440508ff10e763aec78f82ef065a3672177c1910336065c6c982ef1b1d0cb6050828b1aee0cb412982550ce91a0603882131f3d19d66cc82fd1d31179e75c87410b8516d6226818f1b26027c42085c31b3e1d041e3869b05a63692271c19d033e064c6c780ef1b2511160c781291b2510fe6d38cb1024e063c6c94331824a364c0c782a5822e363a14fcd8f031e04946c94299889e111442c8da085270a4c0c88197033e364c6c88da9053e019408883311aad0a4e6ce8299052601c410b82131b2636ac6cd8663014a0b540b5c2a502d61e72149cd57022e355c6ce8299087e364c0c681931b2236a422884e30052365410682930142366a271c18d194641642b9443f834603bc6d58415842a0d0a14fc197033e36446d48065053e0cc62288217042636ac6cd828d0cc602943e68680853f067c6d48451032e36440328d57013e022c456843f1b41022e146808b053d03be6ce82d5066236b46ab809f082a365401487b11fe2364439d873d03323c7c34b8da920c603bc25484b7095a00446d08da70b960ed47ef83bb1b3e368c1bb8da485df0bbc6c843319aae022c6ce82d51b3a027c19844c98cc60a9220ac1a308290a4e058806505aa1d6a045cd5701160a4c14c828d1b3236746cd81d10322066c0cb819f1b26363c6c88ca31b5204441068d9500523fc43d8873b0e860b4478f86ed04161f1c7b985b3095a36846d383b52092178c1dd86611b4910fe0328ed50ebe12b40158da707430ed46cf439f8742172c1cf43a1895200841d8839f8f2236821cec5b505323274006872c85a7028c0929038853f36ac10a8d9a80ab067c6d48197096e364403284c900aa366414486751b3502a6109834280e30b4c6d5804b00e236841078d950152369414f839c85470b546c7429f8546367c0388da10322367470582d5053d0e761ea8da6853f12bc14f87630fae1f6464c4071831e32646c780710ec21ba402581911b3a0b4c6d582131b360b543d18da702361e5a038c1911b3a063465182d51059012e0258da700e204361e18da080e3382c6cb82d31b5616e40258da7079e367c1a781931b5211341d087d51e0a1f4c75c82d703fa003c3e8404b9b2e0b4c6d582a31b3e012c6d0834f032236740c9818f1b52363c22682db0f35012e377804b1b2e0b4c6d5839d1b4204346cc828f0382063c0c98191031a363c6d48d9d1b2201c425682db0fc618447fd404b80960a8e1e78da705a636ac1e583b91b4a0e746d0404b85a636ac6cb8dad0b6e0a5c21f84e31b4e0e7c10c8d9b0dc2179c4188f0f1fea07ec02582a31b39138e1698dab07aa0f0c6d284e31b4110fe6cf82d31b56365c2db86610cc636946cd82191b2a3ca43c487d7032636a41df84511b420d3c21f47018dc21792377c3bf1b490e7e6ca90491e610b4e1e28da103223674380873f042e365c10e8d9507ae0f441698f5b1b4a367c3c48441069e1f5c377839e815302a41ce880c90b30eec6d247a385160f0c6ab80a1022e0cc61988f32853f12bc08d80f2821b06446ce818f052a064c0c68d8f1b520b6c651882d0ec204343d18f051eb636540e582191b3607fc19685b305fa196c124865f04a60a7a416c82d01eb0f0c6d3404b814a364c04581ff05a606446ce400b80960b6c0058f511ee23df400782008017002400580f48fc7080444f8f1a87e7110c1f9474b85161d322acc3a10e96170a1aec35d194110fe1d085b90ab1104610f8d9b0e7e013c034843f014e1d343f483d9014e10fc6d384110fc51cfe144873e88230f442084791833e218a39fc2171b2d1c0610f8d9a8ddf382c25783d91b4d02a61a7844101520e7c0c78d8f0326218a054c59900621f5c3a287d50dda015c6ab86ef1b36199c05485e280af028c02b40a99e9e110402780a90f2206447a8828b1b391bbe1ce8da7079e367c1a784410432365482488590ab3084c6cb44e3873a369c1e78d9f069e36b439f86611b360864377439da0b635f47d1839d031e363c0c98da90ab234243b186e102361c042714fa388823e8c1d2505b888235f41cf8fa3895e382e0c78d8e9afb1f4c75c8d09832606440c78da91b3a06346c78ca305aa1f4264cc1931b5127461ec8daa901b369c1e78d9e8f2316cc0348da300ce366439f8dad0f1f188c32e46ef8b6a412464e87910bc5107e20f880c861b0efc6d042a38cc616dc005819f1b521144144804d0f1e3e8c15181bb03821bbc1298d990c9a32641248611061a2742182c5b720b6000400583048473363c65882388e7f1cfc2da828d0cca11043ce87670c9d12fe27a8d08897b12f425f81d29adb35b46be81171c1535b60958d6c949f2a0453584db14a522964528a4e9dd73bac49e506f91fe259a836c43d008e14fc071506b9762308a834c10720cf1b5c2625065a0ca032406689a6a0cb246c0678902986714cc6194df98a7e10ca20ac20d06850c0e1818df908263692181c415081e368a11fc303047d418e08880f2a0c312bc079505f8076039a82ec04301cd416e14b83f0a0b33ae482bc74100b14156175819701853966008839e9bb707743cc4d619bb639646b0505386da17ca7fec3891ff9414622a8566a09f) (ReplayFast.packedGroup 6 0x36740cb8d910006044c76a400380aa00146d280291b26022c6ce819f1b52157422080a70006355c0098da7001a365c14b828f1b5a36641e783a51b3e3d3c3f6845708b60c0c32f8f8280ab022c6ce81971b2201940cf8da9000a36940148d930882029c0018d57001a365c2d985b90b7636ac6d684111b46044c45681f700a9022e0028da50052364c22080a70006355c0098da7001a365c14a800b0b722742014c0051b4a11040068d97009606340c981911aae36446d48d9d014612dc1184013800a3694220800d1b2e12bc0098d93009606340c88d571b2236740518230802700146d280a70abe04543398115001a365c83085b501150016014808d1b5600146ab800d1b2e004c6c7819b1b3a02cc7fa4013800a355c01480131b3602346d5800d1b2e0b5c10c8d95037a02cc0fe40298f121f5c0468dab000a355c0068d9707aa0efc1e58da71b42367c2dc8fb1095612bc0148da8802702346d580051aae01c46c9800d1b2e0a2405283d5077e0f2c6d38da11b3e16e41a78013029a11343c48da90fae06741d184af1b1d02ce2dc830c811b00141eb8d56805306746c74005800a36ac0148d9d033e36a40a8819b1b1e065c65181911b26027c1e483bd1b3e3684015835f1ee500a60028dab001a365c14a80291b1e06540ce818f1b2236a46c98065013e02340a187770165050e0068d97009a1d3422683bd1b4102ce0d5855b07a6369a046c29f00530cc40068d9705b60a5401485af1b26027c05940298ec23c140068d9705b600146d58f5703f202846ca821b1b3500160068d970052027c6c9818f031a06446c78d911b3a0b6c19885af02863ae40029056805300a40068d97011a36842dc8013052a36740a885e70b690236198808c82a306440cd8d930222363a046c08d1b4601a401480951b4e05447f183a082a301a40068d970e763de478f87bd1b3a066c0cb8d8f0fbe364204ac00d1b2e03bc6d485c30e763de478f87bd1b3a066c0cb8d8f095a328c078408d801a365c077802907760ecc21f8d9f0b8600ac39d873d0e86025434b86ed012636b4058828f051236646cd8623011a20da058c43f001a365c02689a900ca36440ca819702d9024e14b8304811b0eb42d983b31b3e0eec6d38dc71d7e103422e8421083602340e590490bca21e41bc408d8a1a094417e81631b22149c0a886b501620c540cd8d8e8053024c6d6808d01de36a42268da100521cec2e183bb087d03be0068d97033a067c0c98d8f01de3672049c08d012600346cb8451053236a40ce819f02db08e46ce414d812600346cb85b9089a07fc6d4819d033e363c045c2db1b3900a678780951e3e024c0068d97005216cc0e281fb03fe36640dd800f0116363c16d8d9d0322067c6c98da90f8e12b41dd8da6811706540ce8d911b5211246d183610c46094420582fd0ff100a678f878b011a00346cb808b1b3a00a46d4819d0326363c077cfb51b25022e0c8819b032e067c6c98d8f194636a43e3844909523f7c6d14029811a024c0068d970a8211246d183611fbe0eec11c81951b22331c7cc86111b32070411f400d801a00a46c98071031e0a946ab4029801a068c0148d570426044c6c7819b068500a6092800d86ae3c7c0068d9b042a084c1068dab1aae00a4271804902da36746d487411ef21a6c0a68d93013e06ac07782d30aae156c6c78da51b4e06546c8806504aa19dc6d6808b08a23d4212ac46507760f1c2068da11b3e412469c414d831e0a8c2d7400d801a0294050804f9b2601c46ab402986ae3c7c014819b032e16d46c78ca31b420a4c0788dad073e32a2006c3570ece3c7c014800d0f3e1e847bc87690d3605b46ab8071042e083c6c98dab1b2a06ac0a68da1009e094c12a8d9903a23a1c745824b0b6636b4308839d05260a343268d8f08a206746d4414d80e2364c2da8d9d029a36a42ad855d1b4e0f546d2414d833a06646c78ca30ae5013e10b8dab041e01c414d83570ece00a460e8c1b009e16cc2e5839d1b5a0a4c6c7819d1b521144146864e809f083c1058e87004209f41d883bf00c20f0c1dc84bd1832211448d400d853600a4027800d1b4205346ca822b0b8e3a1c6cc8287189505360e48211195236ac1728dac801b013c6ab816d1ef201241ab8f1f005216d46ce828b053a05341088f891b5616cc2718da9089a3d440068558829b094c1458d5705360d5c3b38ebb00523654115832d04aa0b546cc8d8f03a23a1c125819d0b6617143088da90ca236b2027c3571e3e00a40388217041e364c6d58d9505ca36b42648d9903a23a2c6d0804f0b6a36740a682530496188c6d18069088e1d2a2dac19b032e067c6c78ca31ee636a21abc0290e761e74418816d1aae01c4109820f1b26366c6ca83571d0e3664264c28704aa05221abc2171b56084c6cd80711b2602941728dad041e16cc10285cb0b9236841ce8621054e3f946ce82531b32066c0cb819f049618946c78d911b5218446d184b706ad0e763338da507aa0f2c6d390490e010b9614684c882db016c6cd820d104a3652014c6811aae00a41068d9b014205b4014820d05a23c7c2d78f9e80531a046ab82d11b2a00a402c873b1e3e0bbc6ce86811b2a19d46cd82151b56138c6d48d570052081c10182d1183a306c75d82d91e3e16bc6c9809f01de3e546c78741032a0b7c172810701f6)) (q (ReplayFast.packedGroup 6 0x18dc1228282838b115433441c189ea20f205ec33518a602f417541bd8df231920d5cea1197e297c6a58fc482e316042f7876a82df1c3421e4163875a058a0b6c6890d0a33520b1c20711a905462c583af0b9905363608bc10bf61b045e086c51592081c3618b9302a23ee40a641518d822f0436183ad17250536563814385f225ea095c3ad1e75048e1038c088243007c00d80de81eb29f453484551491003e7c0800f09be13845ab40f1a04e2db2056c0c9143501163858344801f3e040078b9c80271174758400f9f0213745b0400b815a003c00580450025002e0568045001502c60588e7f0cc639a2058c6610cca39b2056c00f01de0b9c05b8045015a05ec0bf834701621c2c3818709033203c436b8c2b03a63b041b0802301ba010c020814c81e302b40bd800f008a2e6c1a3819901e202c426682e70e3e02dc07a8f3d07ce142c06e849b040e080c7ef802307be119432d8f9302422f1c5e08bc510da2f22090c1210a862f6c5ec8bd510da2f4a090cbaf17562ecc4368bb4815b011405b800f01ea3cf40a0819902ce063415b8343016203c461182eb068e133436a870b0e421c7c7ef850b0552350c24d83df08a602b4502812110ea27f2090c2f9140102b60908bc714ce2f240568bba824304845d9854317b1048637a8121034a0c94652412194d62f6c5e780ad83c60c9c7e8400f815a003c05b814107ce03bc0908167031a0adc1a1834718461c2c38688270552298c4bd80df01c6006c02183ef08061334091843c8243003c02280f51e7a05ec0bf83470e1604ac06e80430082006c0cc82e7040e050c7ef8ec1024205361dd906c82870b9c10380ef18560c4a095c00f03320b9c02280b701ea05041f380ef0406008c62d897b06c23c9c61584cd104e0f7c091c4530a2e261a007c00f008b0b9c0c680a8801f0114005c0ad01ea3cf417380ef1a6e06341a387030e121c3438f81230016059c15b8c95184607442858279071e0faa005c70d01de003c79183eb0a16002c61183a91d8201e45d84123803e0aec47d84031886142a022c045015b1c847c8404581de01141fb812101ea3cf41688199104e0634056810d821a26144b284cf12e502b66c38e1d1ce637fc72280ad013e143a022c045024303bc36b81990989011675380f5008a3b041f140459d4e0d6c07a8425084e10a409080451762048a090c0f504560484091c2eb0daa3f7c1f141218d5e1a8415b82bb1022062c0b3410d821a1ed44ad410d89b6225a07ac2e7031a1052078c0f11c1a045c6bf40f1824a044c6ba40ef8d4e1ad417540b385f2267a058cd731ad9029e15a832503c60c2c11a889d02de0b3a051c4eb181902561c38fee81270e341fb86b103bd023e320844a811b1a943538af2811718cc1238d4b100901ce17b813480e3320458740678c6e0914292405587fe203a027c6350c860172026c6f502e1012e35986a505d100a632081ed1125004e090811b0256048a007c70d031500360cb8d028017108c1ef4005800a3c5a004c5830895001631b82848007179c0784001800a36940148001088636a400180ef1aad000e0018da101ea00346cb80051b4a00042218da9033e36740ce8d8f05b6064c6c98199194600a42af81151fcd00060028da50096364c0048d9d0336065c0cf8d8f194636a408980011b4e12b407887630e46152a000c0011aae000c0864009800a369401480130002355c004804b1b26000c6d0800d1b2e013414a80730d36002c6c7819d1b5215740d583c3088a369a005c00d1b2e01340028da50052002414a8f511efa000c6d082db0402003c1e1875b022a369a004c0051b4a00a40018da1001a365c032808f1b2206540cb81991b1e36746d4800b095a03d2000c04b1b2600146d28029001a365c0278065000200246c88195032e363c6ce811106be20d2027c0051b4a00a4009800d1b2e0fc414a8d9d0336065c0a88d8f1b22170c39d8f1f0fbd012e0028da5005200346cb804b031e06446ab8d8f1d7a3672014c0a3014e013a009c5b3000636840028da5001a365c0148d5700e2364c1e283b9078636ac6cf8da70b6e157c6d68013000636840028da5001a365c02680551fbe12a403380730e9a1b9c3f48457081a3b0428685530a8e36a2033c0031b420d840068d97052a0a3c6ce8d99032e067c7cc4055800a36940068d97009a368c181835108ae1fb43f587e90f9612c43a6837707ea0a3c1448d950c2236646cd81cb04d6092a014c029001a365c14a81f71b3a05442f382ee805316cc0148da7087e025400080b08053000c6d0800d1b2e0f041da8dab1b3e024c0158dad08b2004e03380691b321e3c6d14003800a36940068d970882000c6c7819b032a06740c78d9d1b2236a46c9829500ca029c0148d57002612ac6d387250b7236ac1e684851b3d004e0068d970006363c0cd8d9d052a06546c88065000a36940c78d93014e06746d4804d07e6197c2208f511e9e004a014c0051b4a11040018d8f032a3644032800d1b2e01340c78d93014e066c6ce82951ea23d3c0ce8da907e6197c02a8da70956004e1d287930b66196c6d64003800a3694220800d1b2e01340098da70052364c0538003096e36a40cf81991b3a3644651829505b601947a8875b1e9e04446ab805587b20f3c6d587c31b3d000e0028da50052364c05384410116) (q (ReplayFast.packedGroup 6 0x20de1b185e10fa602ca41ac2b7066a3e2c629482d8a7a1ad45d8838f14c1209617c89828bcb1be42f2480d89da01840dc8fd48ff7153c72f43638ff62f921aec0610bb21fb4113835d00460d8c1f047fb8bbe1fec5ef40cb88d2032a402c1b90a0e018407d813c8ff71f4c68547f986fa151a3f6c2bb1c2119f628383a282b7056c33e47eb80c20364280901a8fd30be44c447e38de62f8a3efce4312ed1f662a08b068faf081c62847d586721f522adc469019e156c24747d581f60b9a3e9c33901f63f3a3e8c71307dd1f3622a8d508f970cdc15545c58ca63082181c4730a6a0c0a272c4e50b890c0e27283028ceb153c33a47c785521f0e3908d1e87470fc41d147bd86da031460c47b583c60bda3d8c8210e5618623cdc473176d043e08b810f1acd0e8629e81898f360622172c1a302f1001e1d082e5000d025e0f180968f5b17841b887ad0a89110e1b884430f5b1a1c3448a470b3515162a288e28f47137c065431f8a7e2302183c31f060d1e864a482ce8e73033c39c479d84b21ada3cdc18d03151e5e37a8e9e8f2b417c0118e890f270e0418247918d0a1a3439c478f88d233523c5c7211a791e263908f5c84d301bc134477d8a5e30ea3bbc50d08051dae37a86268ed3192c345859e8ecf01f432182848ec714d443d47618c9219a23afc2310d622e3a3adc5790bb6166a3a6c2470631010e0218952814f20844158f6f0eae1d64053474b864a26ca3a1c31f064226d2177c19505dd1cfe31f83930a763daa060c0c11f9914a6301838d09fe14a4385870d18f51cf619287248e771a9435384ff15e5024e28080928e5b1af44e0849908ad199e15d8c00800b001413e46618cc2199c735472581e6033c2ad406980c601a46dc472380ca317a38cc3351e2d1c3e27c810d8a6a10e2052ce8907d5003e007810c81330264704809b1b5d026605280991b61111e2238e1708923862223c44d088e386a380c54707ed1bbe24186ee88fb01d423e88ec8ddf120401140138c86004a374cc150ae9144e2be86490a251b9e14d8dda8d5f0bdc58a46a18c6e236234dc6f716551a5e7438220895f18dc2c882430a55000e257811900051a0626888ea82cb059433ec4830185185e78880e08b5b158c45e871308e61af437c852507f20da42a345638b1e16442a344bb881e185a0d0c54308e216b42b184bb0282068c07581a08cf700d480b467588f61312339c6730cea24f426889308ceb134c26f8abc8ce724bc55184d9155d198e73e86631ccd19965f68bf50bb62f9a32bcb8b09ba2f6a328c24303b5193e23c80de8b5f11e42d7464da0161ac460246258406089a311c5831e71188628080948c23140463b45e78bee343225fc4550cdd0d3e07f84be80af0d3c02b45e59762008c2c887948b9b281426d89f48b970e2400445c991fe41bc06489f48b8f07940f580228b8b11cc64145bb8b76032481245bb92ca033c48942db8bbe0b6a2dcc2f9130d02b6056899c8b6f1acc15d8b768b6b2f5c26e8b868b5f01ec06f4573842a3c5c13e455f84423a1c13e455d8d8a2a822adc7fb059d156618e832513b5155e0b384b48a971b2c578454781a6036c011442585ca109203ac6d300e902f615d80bc8a3f18e433d40078b26001a0dfc4f9037d102e280840a86ef1c841bb43a38e420e8a0a8c6d302a1145e2e58656865f14ec19745158b063a92287c4eb200d138e2738c1e89931b6c4b044c18a5e28da25ec181050512c63198804895b18c442544ab8df21962242c6c11d19118615d8c1088b718c4601443789fa10da12bc6f304ad08de29b823688b30ae4679445780823bd2228c0df01c6010c63a44458a6e18fc22e8460824f38b471c81271af5110e1b884db187d110629e80d90a02305a21fc5fb1d9510a62bc8c8f0bb629c468d44278c7a147a212c05d0c861c3a211c2af18b1108635d8d16882b0aa41a1441188ea099a205c0db071e0fda1fac5811ea9082610481da87e7183c0d443f1833e2e6a0d5c60703550f5e1be83ee8113051c04442c188d633ec28a80c505810f1636983ad16090efe3038c06875f07b41d3c6071ff90e961d686d308e613021d1c53920610e863218ee2873f1aec7a143038606320a1cec1e703f10de6193862686ef14d474241f78c820aa471e40f3819e124a04bc59d1a0e0bda024c2f515c500965f68bf50c922fca008c097004a3fc439d8f1f05b2018c024844d1ee612dc4d4801101e607dc1d3435f8da6131a1abc55318650d46193806f1d2609a2198cedb03222a0a196c58306270e240ef430d96c6137c4ba430b8cb60c5a182c53b07dd0c0e2b58ea90add0bde15a831d059d0bbe019813485cb18d438740098c66002216dc5790d8219a4427885110461df481b42d7944e397452d42d5946a349452042d389ba033416980cd10250b4e34a8cd4854b012c2e742a3846a23d214fd0671a9e041465c429d864e0c845204167a02a059a14cc7211dc5015e02b84411e890a5e0c3803b03090a56020803d03110a4e11a8816851f189c345859a815302a417341d387521b5c23986bd071e0ee41db8bb1004e411456381d300450a1e19087ac850700ec040426b8cfa2be212ac70d0e260abc761407589ea01d211fc5251e460a0a11cc0611f8d08c631a8f4c8403008412441fd89b621ca0fdc7190b3907e652f849e83a3) (ReplayFast.packedGroup 6 0xf5e28084a10a020f5c2a348ef9d0e09fa43cc4d11565057e48984db11dd040e15f847f0206057c06143bb87760daa3dfc57d0f7d04c643c8130978b1b0451e49339266137c5524bc19a96077a5dbcdc7083e0f82562cfdf15892e465bd84db179d2e365c084db17a52dde56684db15512dbe0308b6d855e08ac7c4822896d70c746464a21863a0c8c5104b618da60eb4273818b88e6191207ec4b3031501d607e807496b72b5426d8ab08987067c0cd84c296af3bf44964b298d22167a590c50118e92c760ad8ab0960b1bcc5754af9819e0c9431388d51dae11b2579c6f3143104ae369812a947f1bdc3798b1c947b1b0c3628ab694770be449b4a3782b640d24fcc87b1899276e0ad823c93670be449d42ef8a7a03640da818b05de06122a8c15b18fd0c0e2a883028f371af43cd40a389d611cc29d87930a8e028a151c1470545266627883a29307033c00049718d1a12324b6c0cf1b9d156e192855a92c706dc02e494b8dee1bcc51e43838706411a493c03d0082062a491c1f900be089a490c0f10bbe28021b1c38d0a6a13e41ac415b85f2056a1acc5d90fa22e441f7415b93b60d642ef815b127a0d8c2ec838d096229c414c899686b30d8c2ec835909620e340ad474b86461d2a1acc2f906b11c9627c861f17221f422f9c47913a10d661b1815b127a176457989db06b1128e27c83a2877f17641aec63f0e7e03540d54359933e0a661c680610a023abc2c284771d9d056e17c815a82cb19041df415b82b60a642ef836302ca2e042ec8fb703de18cc65f84b10df21aec36a82071e760ed41ac8bb106ba259a0b2c15b0532177c5798b8082b70a642ef83630bb2056c191831d064a05942c18633201e32fc49089af147606ac2db815917ed059618e83230bbe24f41b185d914e2248c0b28325064626bc33e8a3482cb07b44b8415b8532177c4ed83630bb2128c3198fb7096232fc0ee836d124e13240ad86f50dee1a3c4cb8bab17822c840d585b701ee13440b2872501a228520adc3630bb212c41b68633197e177c0d585b70dc22c3c4b680f70be6373c5c680c5019e056c4fc492786c624862ec86330b0612c437c86bb0daa081c79d835908c226ca251c2990bbe276c1b185d915e6132451b8997175611a42688b0f11aa335466982c50e161c4c31f8a15018a0db42bb81b5093e0d2c0c581ef192d0a6617c83630bb20a642c1900f127a24842518b8892430d8c2ec8323063a1d2c51f8c9518a618560ac808a8947185414c84a306c617642c1900f1f6e24f44cf8721037221c4488ccbb1305185614c83630bb212c41b68fb703de18cc65f89db127a18545af8bb308d20dfc24687f50ed62c3c5e386f716520cd482044a386c617642588fb703de18cc65f86f9127a1aec36a82071e760ed41ac8bb106ba267a14cc2f912c60c8c18e8325094624f41b186bb100a249c4a582991221128e4b1893d06c617644f4864103da128c18e839112e224844a54971855234fa4b1c93d15e6276c5828971100a258a4b8c93d13321344402897093332d5c49e8a270c2a20144b88af913312d5e49e880513252c3e23484d1058a334c2bb8bfc960b24f45c4893d13b62d7c5798a270c2a2ecc5f58bf115f311a42be82c495e724f41b18a718cb21b9214cc6410a720a624a3c2a90f11248e49181ed128d298631f89770356041433a49478bb2190425183911242251a51ac323063a0c9451d805d135d276e4ed8a34946f1bcc5f449db8bbe0d8c42589db113d28d649e884b0165289e3798bf09403408c5b784e112c527a6191831d0e96017451f49db8bb216043eb49d183de079c01149b38bb2224c65f81ef004526a63198d1291ff3a2447f49838cb63dd24bbc38908ba11142588ebf07b525860dc8c6292b706e409f43f583860fd41e38f650e261c2c0e18fb712b615d21facf650e261c2c0e18fb70aea0ecc1fa47d1893e128c35887d0924317643208c8b201a248435280bc92bf1b0453a44cb8996127a4adc3b507e923fe2a38e9c8733005c1cc88ff08af17646b286bb094a1ac435586a508ad254e273819f0989254635d86f90b062e5249ec3391db524862ec8d4b14be1292486c38d0a02243244bc339112d244e5b984d516c510ae21589e8921b17646b284a50d62161c38048ff8bb2128c2a4839914bd23ee1c98c79201523d61998191118523b62ec8d6507261cfc25288eb8b0e151a471c90d12a201bc490484390862d6c26c895e9087137c268896c8f93118c28388430f922a2246ac325019e33523fcc501189a1fe463a48c186fa2d72456c19505cd0f7e1d883de913f0be44cb465d8d0618c432e489d8a02210a1f4c18f05cd055e0d7853302ae35521abc47b06ad07660ec83e88273140409c4897835e0d1a43dc4750a5e155c05b84b48b9f283c537806f1689163617c88268b1714042ec85cf0ba21ac42c6858b07661c02437c38f10de0f9243ac6bd1d12309a01ac38f07ca00d421c486f806a0fda265c20f07bd04c60988b6a85bf1ad416f84ca8703218c25083ef0702151a431c53b08ee3a242a38395087121667ff84a088af115c1f5436386620d8a186c30d09a213644b34851833604f23b8c771173e13844ba477189aa1dc2425c4f500c206c47ea484585f225c2420c2f9122120de17c899286c70d8c2ee85e1106e2faa41ecfdf07bd)))) (q (q (ReplayFast.packedGroup 6 0x3472063c5d910810056198815b0aa2211c17a8ae70de6005456d857b01e61fac0ad8adb155a306c31786290c961d2439787590dba33341628489005f16642364015908e056c19882f515ce15440798441118e056c2208aad0bb2164c37988b5116e18bc32587490eb21b740da81f9091a123c162802f018e0d542bf857d002907e62208aad00c21a542348abb09ea2c3460a80c501ae373c167836d03ba07e244ec061036a0d0c0cd8134913714cc02e815d201e0ebc789487980c23472423c3e50aa1210629c841b036e1e244208f6502e2325c4238187016e0392420cd11124e09de13b80828ebb066c3ae46ed89f231d463b89f906fa10122f1c6d3203d154619889da87cb141c03081b910a21e2a0a8c15b15bd00562f186ed002900d61988035064a05441f288ed0bbe40221f2c151006a0c8c192833102b617642a885df07ca26ba2a8c3e50e95054601a8323064a03cc198815b02a215440148b428fd3141c62445518bc20c940ad88d082a30c943a587c7108100d601a85510bc2177c4b680f302b60d8c81a40358aa217842ec896d01e613e40a88535006a056c3f489ad09f21af446485811e0202347f5455185ea056c2a887e992da03cc27c81510a6a31222a8c33113650d660f78170846f1c840dc823681e703cc1ac85d9071a05440ad86db05fe3a42079c15b06b203cc2f081510bb215441c382ff13591546370815b06b203cc2f0815111a20be42a882a9010a0bd45658a2b152e24d403784550a0237522a8c5e10662056c17a8acb0bb22a5c49a84550a02227403086630a2e08a21f2c3af11f50e662988643087a01ec2a8435981e617842ef8399064a0f941ac8a35075e281a2a8c33720850f961cc832501e617842ef815b0bb20d6451a88fb140d0d661cc8323064a03cc2f0815102b6176417a83590052268a1ccc0f30bbe05440ad85d90732154417a8aa9138e2ddc57082f9019e1bcc49b87e91b9e018427a836d07c9154617a815102b617642a886811d9620de49984db09c224ba340c68110f22a92340c4db09aa2a8a2a8c15102b61764340836d0aa226f467189c91d961bcc7d389be8aa31a041b6815102b6176417c85511d9620da2a8c92f0aa224e241bc0f30732177c0ad85d9106d1a061cc80f30bbe05440ad85d903860774582889b0d02338a44dc2f915f224bc340cecb106d0e66079842f02b603cc2f081510bb20bd41accad90de626b4765868081e703cc1ac833102b6226c1cc48fb83da277c0fb82a9107232ca1ccc15b06620e6417a88c795a2136c556439982a20cc40ad85d905ea0e6446382f906da2a4c49d48c7955a272c5738551819e1bcc6e74399955a272c5738abb019e1bcc3c740f381e60e6217fc501151103ce0798331064a0bfa079c2f50aa203cc198815b15ce1bcc313877502a2176417c893b0a022a241b68cb503ba078c11c82a9145d1546198855081e7056c1988c7f0dc20cc40ad88c701e6226e192889a81e7056c31382f50fea2ab44e589c50b3203ca476ca110bba282a22bc63f11f510be2f085df146d0d660ad8331071a0bd44d98501121a1c4c1ac4399866201260ad80490bba31fa17fc15b113505462b4842f0712176482385850d660cc422e8ffd083618fc0a8845302b62ad429d873f11f623b422b8399016e133403f89eb1ff215040cf8ec905fe2c9411e85df146a1ebc2f649c595a22ab426d8af8885f05441988569156a2b5c21788d5081218ac40382f50bbe0cc40ad85d915c627145724ae386c6056c575815b157e2b545508d1515912b5e1c684750c3e119255ac15112da056c559c32518c12a9e2838ce692db0bd42ec83310ad225b44e2842f0bbe056c57249c58cb20dba4b6c2f502b6273c0ad8b050c5e1d2455f8ab111fb033c82748d5864a211619189b6906f2c1455889cf0c5e1d2406787e9209e136c55947e98c5e1d244b680cf15f20db482781dd03862ada340caa7138a307446a8ab48ad32d7c217c3310717056c131415187160cc40a886810bc2177c21782a90f8e15a43f446818662054421782a90f8e15a40ad8c7f0bba20da2b4c4ed0e42176436983ad18222bfc263856903360d22217c151085e056c21b858b02a210bc0ad8331086e08f2217c15108ba1f1c0ad842f0b1717844d6442f866223f41d2c681108905460a8838b82ca10bc4ef435f875a0e940ce835e82a32d7c0a8833102b631fc1c585dd02b60cc402482f50b1626ca1c5c33108c90546370815117fa2b8c2f085df02b626b417a838b15ad2b8e5fe81510662056c63f85dd0662056c17a8ae313660e2e369838a97fb2d7c5fe833102b60bd460189cb11aa2aea60fc19d1ec505465af815091ab11a446a4b5f8bc211f60ad829082a30cc40ad85d911fa2d7c5008061055208ac11481eb03ca3e2423e80f90cb205442e348fd82b60cc463f8bfd02b60bd460189cb153a0dc4192896c87170eb42ec81c111fa0dec1c5802301f211f260ecaa709a22ad260dc15b1806136c5684c178d861b1455a48c78de6231a60ac13f016a04f2608c6a70d623d522c5c5010c421bac23b858a980f176435388fd1d11162e3538547040a19642c54c0382b62ab42f08aa697fb0cc451385e10fc52d7e5af85e102612fde2738c1897e30e347e94be3870e10f25ebc38f008210e2489ce8907ae037c011837d0149) (ReplayFast.packedGroup 6 0x2c8a521c77d079a313251fc4d10076074251eca6313d528ee371885f0fe6208c43e8c89174e2d1c6e68b7c915b22b418a4a37851a3c2a517c6a71a5d21b636186c1174114763b0851d10d916f62bc85bc8ca7194c2c48fd894571bd45e44a2399f6124c1b88b3691a70dc46078d1a874b255c4b38443130d05861d288d2818705840614a11803227ea484c5891976149208dc909023604a47074a0b82ba14cc2408401096922d65c188b51601281e35386a506d5231e35a88c6929718a46e78cd30e5e3902100c58f0402252a474cb8911d22e121b0c36106151a5e41c869693f7082c11346658492203a171cb0905c6296a024c0490cc927a622e86351d61279e346848f12cd26762ed899c93bf1e4442b47bb8df21eea2abc01f0a5e10042ab49db944633524b9c5db14e525564b9898512ca263c4ca8955085226724ecc6f50dee2c42193ca79064e285a4eaca7d064e286a4e5cb8909b62f624e3c46507c510be0ca818d027901262178048938b2e947d98bba937f163c010852a91df23bc110452b849214aa4dec339173526ce1a2820d05cd26be39081b3068d1e263c482a90e422e6c0db853910ba065c0cf81871ab210c42b8421d88ca08724d1c6b30d523e121f4cd2b17b50f6e10d821107d20d0a10ec3db043a0f72013cf1504360864013496d875a15fc10385fb0ba2162432c494b87fa203a1f0c4e706fa0ea41f0494389be261a4a0c70d119124ee0c681931ec124e64ca8b7f09ba2f4232bc657134116d62da899c926f0dc45c34935833e0d0a1a0c70d0682061a499c6f7163524b62ed89278bc22fb2491cbdb1792150c5da4921936e3a5c52144c58d521ad481984c48e8718d429546178e3e185a14ec743053a2772486c6310d05242e78e830a9213391c0898e1e91f71c2c788804491db14ec21d48d184922342295c65b0a55234632d82590a5504467238d890222387a428c851068d2326762834a918f1acc1b54235846a148a45bc973173a06944fd4269864e09a245ac23514a1226e37988568e4b181c1c6872490f73da41c9853b0c7e33144f5803d014a40ec03f46d180c21174368485782da21ca420c6c309aa21ca417c54f105e11ec42046d18da20f7432185fb1fbe10ca423cf69180a034c06d8a5e860b0db4182428f90be2184411828e8adb15042b6484388aa0714828866f0ac20a3476e430589d611cc18248419b8e2bfa405c6dd0a8d1f5e81d886320151f2631f839320163f0c43147a38c1a1f222ebc6f30af6166c40585d68e770e4c3be46dd857a09046e1466392161354484466181ba035452f45df805207b4320827f1d0e181c11142df8d520b7a2bfc5fb0fad110e26d8442800f14fc003454b8d86152a1cbc069072d0dbe2f7836e8ad317fc5f8412b8bde04aa2a8c6030e750e0e38d886a869b1c1c1a640698b0a0e0a032c06500d10cbe23b832e81131bdc04445238de633a2143c6f7050d14863798ac289a318dc81f44cb8a62215a246c843175110ae2fd89d4877f10ac26d84d513cd070e2f881c2873f0e7c26884df12850e7e4a084d915f50d8e202887a858b12f41a5422580c201ca0b1c65902c507e643986890d8a24fc55887a3139d062e37b86f3129631144ec806f15e900d61d686d3031500562b485d9006a005403080c70cfa0b12063c1ed055208aa00ac569006a176400a85390e420e7c2ec8569006a00541b180c702b61c841128539036e0efc3bd81f9093e161c29041f9836e14e4265401583f2031c2b480150662056c2ec89e903da07dc1548f0283f315a401a85d903f214e4390848d073f403c355839e8a43082c49184cb83de020c688448d8ad200d40fc853906c606dc2ec82250b82065c5cd43bf8e421dec1c88d05010634a2112c7210ef6005c041848c83f3177c0638569002a0cc40ad85d9146a07b40b281f705520e347438921044a0f3c1e586550cc2198a063c569006a07e406383be891b06dc29c8d29016e061a060c7130e0a1adc4e080c0877f15a401482c486ab0c7417c8918858b005401a805d02b60bd451041f98ad20d8c1aa41c18e420aa40d9834a82a301cc29f82c481cb036429e8184802b039400a8507074600d200ac3bf01ca176400a85df02a20bd40ad803503822aa456681f900c2189c3fa848d147a2adc5878c870e260314039448d81ca056c00a85df05ea0704030803502a213d42468a990c7e06ac068901a891b0bd400a85df02b6070456683bf0bb2054401a81f916ee039412f81a301e5070601a815105ea056c014805d08da056c1df82f50bb2054401a80e503821a0458e86271dae01841ac80290836176416280c51b9e33541b686951b06070a1dfc0e502a2110401a40e5802a177c17a815b147600d407281510bb20d8c42040e5802a177c17a815b1476056c17a80e50de63e3a072c01502b60bd41df81510836148c41b84cb1a5a150412f81a3006a0d64246858d12d606ac072870b1da63cb2265c2f9125912362ec815106de0cc432c43bf85ea00542ef815b077e28ea236c6f70de62a2a1dfc15106ab0e342ec81c3006a0d6429e81e7014a03544e883ab0b020efc1988465099619642e8415185ea00542f08150813b02742904073836a01ca0e0c06109ea04ac1d68205038206b460a8d4a858b06d40418d4c83f31bd43798a3f11362ef2079c06109ea)) (q (ReplayFast.packedGroup 6 0x1bbc26a84e112dd09761418e4884b71be431b8c84849b29ac525844314a506f638f81bc84131c8427888de8317094413f417197123cfc5d9414d88e613ac38041438406194207fc5830c663c7429240f18de62eba063c0c710be1b8c3428fc8818f1fcc4b840c188d23cd2047c14d10ee03fc0478581038617bc0b888930daa4034063805d049a08241bf86bb176203046a540c78daa17bc5e681b707e9023e07f80c7071a023c07f80c7088221dc56887d1155213340a140c781fe21dc0a68607018e19040b281f71916239c44d8934818f053419c887701fe05345cd805d018e062c126829b1db6181c56886db0caa2c940a180f114022294333866b1cca3944427825b0c59062e303822b01c2011402f83d1035634dc05a81951f99050e02e8b25027b20dc5b58cc8818f03fc43b814d15a219f40da860700c20d3c69f80c70992050c266813d182a337c38581aa82870174592813f937221ca07fc14d10ee174c0a680ff066a21dc568813f071a062c28d8aa902ca133427388d50992050a0c5c25d027f053407f8877066a2c944d78ad103160a6c28b851f055204fc51680f11402213c333866a8a2f062c14d89af029a03fc19a887715a2147c09e82a9099a04fa0c5c9af10ee2b4428f86550316145c07180f11402199c303884c8a2f181c69f418b829a03fc43b8335164a2b440c5883710be145c516418b829a03fc28f89af10ee2b440c585178c82239c13f418b866a2c9446a890510e60d3c26440ff81fe240c28b80ff071a070c43b814d15a220dc42f860702ca02144d3818b1459145e07f825d8a022aa207fc9af10ee053436d825d099a03fc28b812b001d03fe12e89af10ee2b4407f80e301e2181c28f8a010caa199c426ce5105963812333c8e90c922b5a07fc9af04ba13340a6860700c234fc0af80ff109a199c82e898284bb21dc0a6825d0ba72f34538425d8ba626bc43b814d15a2147c12e829b0552269c09f425d8c0e272411580451bc209721e8c44b07a215222e9c14d1522257c0e185ef076a174a548c14d135e21dc4af8517979a17bc03085170dc9257e0a689af10ee2b4428f860700c234fc063822705363ba409fcb2511aa28b4439884f12bd039e073813e945b235431649af829a0ce44d7413d867a181c030813d05c2089a11ac57d0469289e157878c9393181c1158045209509763038223010a3e5c12e412b840e04aa1b1c21302790d6e4fc8c4d18ea0d6c1b149c783663e7a4ddc7211bc926e602e8b6a92bf1b044af8c2c935706dc29c8d54934f0adc19a8c951f2e22b212ec0e31cc6393c6eb8e0104ba41924c1cd3705ce085424f495f97a612fc5f5451b8a361df2104c2b9041124d6645825091cf0cd4473492f866a0942482cb250346235443986c1185a2f4c12f8bea9177257c43948b9833a3d8241bcee1113d1e2616e813c8c3b06d47ea45df866a3254123904088db06bc7cf434d90aa0a120a6c14d0552177a0a6c14d15a20d3443b82f50f1215a4481805d144211b417c81690c5218bc39b87530c391e261a6814d05ea1e242668681106e06d443c4789869a053443b805d05ea2884236851f0c5e1d4c314873715a20be40b4861d95de187455088bb1172210a1a6c14d069a1aec382878891370e441bf8cfc90a30aa478a466186da070a047c53d011e198477346ab89b62cf2259c38d03850d360db86bb10ba1aac22584b306991a5e192831d137119ce39089350add146e0908362829b053432088d903ee00a41548696829b147c339851b029a20be17a8b5a8a2f089c28b89c68ce72acc28d80850c0e21dc56882f5105e19cc4398fa50466356a339c6f3188a28b403789c889bf211426f81f9864a0c8c4d3414d829a133404288770a361b6c17a81f905f219cc482892f01c62d5c4c146738c0e06e40308b0d182a08cc4fd801901cd07e626687210ce606e40308850829b235443b851b15a207e40a6482f93762a4454d80cf113507e657081f910e63e946ad84f1105d053643b84090a362b444398fa50d8a05340e190531561146e28f851b120713345544845864a0c8c481455d864626aa28dc87715a2146c3a58a270c2621ca28dc7d110ee2b44422851b0aba1b8a28dc51b10be0c9456c484595a2211452686e303861a14362861d06da273c3e68a32908b217c571884515e618b2571c85f064a18b4570c2f516092b6631686f316a11f46303838d09f21f4211fc6db1d21050e43986f502850746122823e807f134401f81d092e325c4316494389b6250a56bc4df13352b462ec8fb700291e7637c879c959b090c11f491d923a33aa3c6c6390bfe1e32561c4eb18312af641c8f77026d1ec63d88d0084ef00f413b4ab789c230e2551c4df12891a2631388730fea1a2436186c5091e2a8a43dca5114b6133c53447fd88d2133c3fe46638cc6138443d4a57955e2adc55e49f786e240a248fc4711a6521ee26c89f68e771cec43d491d923e138426a891c923f247c26c8a5695770dc45994ab7899e2b4a52fca5f17812ad62a1879693a7176425880148ddf2e6426c89808d2b2dc41b88b3a87f714fc37783fb13a50b8e66a878f0d2a0b8a080c10120a907560ea862695530e3430387d09533100c22d4a97840614aa49bc93716a52a4e31786290e921cbc2cf86910af212445bf4a8b8d4e3eaa544c6f70de6) (q (ReplayFast.packedGroup 6 0x315c2328c3c84d73e8414841d3811e0c945a28bcf05f226440e98be508aa0bd456f826b17be05cc58d86f710821ebc3ec8ba484d70c3c0d1848519861bdc4328b1b0e6e0cd477f84be83a70c940e9887305ea1b0456f858b17bd074e38f86f50fc62eec3189004806b0a3c370828f0cba134c0e98035167a138426a8957166a119421f403583a60a3c26681f90cba09ac1548239006a1dc2135c1d30cba0a3c13585fb11be021410382f514661e544e7426b8b72138448a892b0bf602143ca41d38cba0a3c0fc81d313ca2cf45a6832509c213542bc8957166a01842399045000a102c52581e3119a223c17a8b510dee2a8412c826a83a70a3c0fc82c507ee13540e98325064627f400289b683a70a3c1fb84d5058a07e40e982830dee1bcc0028b0b09a22eba002c06108e6102c00282a90102157a141c1d3058a018414783f709aa0bd41418bab15ca00161a78e5b097a00120e9c28f07ee135416284d3099a07e42b086f50b9a115434281d314ba16b45c941d38dea11cc20580870d56299c63a81d310911aae0f188988d0b1bd44db8a0303c631d467283c919c1173637a8a1d14fe2f1c2d6c1e300de31d46a48c248ac30bd431787470ac22fac53a8a1517562b944668ca703a61b5c5f483e70b59158631387751912078c52e884b14650fde32e828f099a07e45028bd3064a15e41fb86ab05071b0414784cd050607e21fbca05064a29ac0f1806f111e309437a8d4918ea2ee2162c4d30cba0a3c26681f90ee216e4270899f132e245422a8579064a0fdc16286f70de6253c268899a858b0aa48148cf506da192445e8c1913361c3416286a087ef2454192892b03c601bc447808518490a0e3138775205232241b682c31a66119c1fb83ef0506156638988d88a2f0aa41c58deb0456088c022883904fa1c6474344d391ea197414784d3055e2cf4270890512ad134e32e828f055e134c2708905125624540f1860d00de02146df44d3855e0be44828986851f0a3c26980150bc20cc42ac44d3851e07e4192832311c226dc2688a1905ea0be416389cf122a21f419a8173056e3004264428f851e056c2f085dd04c60054483863109a6227a11ec15b002a08f447184db8c62134a147c4db05520a3c6db82f51f422a82147c4db0552094c32e81f911ea145c2e685610d0a1b8c147836d16422c4c26884088ac318a4316887310821cc4360874b0eaa0c3c69688690a82158458388da8eab08e45f5474b84723e922e6cbd90b9a1aae37b86f3162e13445ea45cd890a08e45e945178b7208fc17c899f111a222c18781a30686158419a851689b7136c52585c583c6334226dc65d03f2136c66881e314fe29ac45788b1061e0be449582f514661584316892106e61bd464a8a7b14ce091c3fc45619032213c25f81c50ac228da26dc2af19a2078c17c89051255134e2fb85c4861f097c8288685103507e604781f908fa0c3a1c5c2a90c6e37aa187c1f90cba023c5c8838a800b0aa411088d904fa0014022830f18a50e2e0fc808f1bea07e40478a0f16f60b9606789de85b70aa411c41f9926a07e42f0838a83f324d4481865d0e9607e415482e5064a281426d889513c227c403082390f3211544f688e905b50b9632e89350e9607e41548903139617340af8239171a0b943558b2e85cb0aa4030822104721e4c5b9845505b623a43cc86370d422c0c13f806b0dee3a1c32584d3069e1d5417247938af227dc067879283f31d2c32e88e703f2136c63348e7926a1d2c36d865d12060bd447386290e5e293c5ad89cb02be078c4b682731719257610388de91cf1b6c345868f149e2d6c0af81e31cb616740628e4c8e97197449a89030e960aa44ae8325143a239c4f2495d8e9633444ae8b2f0596277a4aec23912ba2e245c084850dee0dd43cc8b0292bb0dc4063474b92a60c94191874b03f21eb44d2495399a2078c12649359206241e15789058c1a34fa481c08f1a1608fc0ad865d074b0be41d248e78f5a27d2471c6db05ea0be4775465d8cba1c06402870091bf01847de465d8e021c8432e8853867221aa289c2f90a361c84426825b0ec61bb42a08975133e255c4cb899b12f611c4289465d811e1c040ad865d010a0be4422892b122a255c4c881e300de30943138ed70eea1a4e0f18f49111e0db4349860b0e1d197632e870102b60be4422884d8b92259c18689de8cbb023c18180e30cba257417c88e3107f0214000465d8cba0be4422465d8e020c0c071865d02b60be44b689970b92259c495895703c6313c4fb465d8e02162c231c2af0e42118c306865d10a519ee0ce8fce86071c8418140398cf600e43be481f8bf63fca3e8c223045620e4002458b855e17dc7f9423d8b1608f22acc74b186215623cac1e300de36fa3c9c68d11a51da607188730b9231aa380c3e5047d09e6010801b803e006c13c455788ea155a1cec0190739194e2fa86528aa311dc3c945298aa214a2377c47312a51b1637a881e8b5b16b4561466b90561da20e9c1d30a1d134e2ee883e8197134c065432180761e52044c32101110a6630382988ae708442b945b7857216da333c60d16dd19467478f5917d1174e1b680a489a30914268803f147e006c3be85d30d6637045ff45d38806019a28fc325063a275a28dc325063a241a28bc9151d2e253a278c6c51561096e35e825a87eb) (ReplayFast.packedGroup 6 0x20436b829f06860d2c013870d08762084397872910ca20dc26686df0942244c2d480b513820bb4263811b0aee07d41cd85bf132d10ee35e81eb03ba167421d85771fd50a7e0f581e51d12139c0c9829e8103011c7cf81eb0102134c0f581e51d1223d4260828089a7063462944c184a2064c19c818f031a3b1c23282e71a6e149c107830b121620f225ec20303ca088a208c6d5040e1fb444285c712b909c658384eb033e064c59c820f1fa9036631b853d01b226c42088267071e1ac4744827115990cce5558332887707740f281eb0ba61682213c37d0b8d0fee38f842687b70fec01143cd8686063c7e743bf80c213d430e4047808e0606154846c829f21cc66882cb0f21011e02385fb029e10540bdc15b02f6133407287210a6e1174374417b85f220dc42f88610fe606040bd86270596279a108c4c902b61b6c00786e310be142c3b48181858e05ee3f98823191216746678691064a0b2424789ec829f011c2fd8005042205ec36b814f157206040c5c72110a506060ad88e1000a07740728cd082f7056c0bd87c70e4221ac19a82f90a3621320bdc4c9000a07740ad818111c240bc0bd8a3a8303057c668417b864a0efa0a7c6d71cb61fb47d74047829e011c154843b079a0f641ed822104060aa429e80a5097a05ec1a583430e160cd40c5417b830205ec6298572897b0aa435081811f3d10ee0a782a9008e14f421d839904060f4c51782208877053c02381e5073101de35386a507de076c1b6822d117d011e03b81eb00be0e3c06e804687a70ae41018c0887332304801433380c226c42808267071e0df435886b508f22d742e3820303b6088465e8332829f0aa421d8643070e050c0a78c770392290c1ec83d302420e641ed83a184fe3c5c110414f8876050c321853b070e17ec3f284c907420aa40ad858d07b62364035807b088613341ec86e30442217c101876f014a244c06280b718a63e7c0d18cdd140a053c0bc44438dd6193c04a4143870e2c840a1443b800a0f6e19c83da882b0aa47d043c99d120f5a1d5c2a901c212740cd813a84db14040f581e5055225047e541438c8614ec1c380610a0218841f7855101a61ac435a88630b8e080c0a1822104da27aa1d0c5fb0c1a056c27c83a107461f1c15483ab13760c0c28943ab89f214d43f283870dd6025400986d10b5d0e8627c83c908ba187c35386b507460aa412d80051c7e26ec2b98c08866703641d042638c6a0ff41bd8df8849b14fc03c88d6847f072c0f9423d87fa008a09cc3fd06f6163c1b440e592863efa051c0a30b26039409c8fd7047904e607285e104c503ce03e863511b214fc0d78d1081cb028c0798947047e028c0da824d01b204e4072424d814606d4079824d0666042c41782f50756184c556854515390eae17a8cd907561eb455243ab814605a422184f111660b94371424d81e6028c112c1b50a7e01f40c38197082903ce11f80a30cfa028c07982ef105e0892118c6271bf6223a112c0f3049a0c8c4a94139832a04e2079c23f01e62aac05140f3847e08dc05180f3036a08fa079ca8301e608fa09fc337037503ce112813f01460f84079833706f606ea09fca83047e028c02e8b2504620d5c6ad84c1027d08c625e80a300ba0eaa079ca83047e028c29f822501e605540c240f3844a028c1f080f30a7e18d40688259066e06ec1fe843b02fe0c541b088c6844b028c29f822501460f8407980d104b208c41d584bd899a21e426043ab96262dac7b384bc81e708fc051853f044a08fc07984c1018a0eaa260c2f50d010eae051805d164a26e4344436187560d82137c0dd04dd12fe35e8cad0d621acc64d879d01aa311a242c6a313fd0f8606b826e846308c402a865b1d3232ec46f42718c6e06241388c370a490d9e55b8aa315f90c1637b831d0c590b96433875310ca1cdc42f877310d2210a0ddc3e119f9028e17a80a30bc20d9c57740a385ea06ec24284bf060a06ec1728883047e273c57783251fa212f40ee864305521e6413f8b05048221cc0518d5a85cb273c558832505c90c1624281bb060a12fe56a8b5b09aa1f9455f4305897e08fc34b848503762b5454786f711962104439872f157e1a1c182859a897f1a5c4e78a8f15621bdc0678856897b098c7f48a32890b08fc11b81ba88fb1c844b0446f899a31da1c0c53b0a020e0221fc1e31d2910d62bc8d3087c3091c1554367966206ea1a8c46f0b6109ae22e8537070e1d8c27c861f0e1e15d41b38f210869086e03082a904d507261ff8475098206647ed41bb8b2606ec66c40a7814e34020ddc1bb0bc20bd45778015047a136c33341bb9c5e0be417a8325000a077411f821b15aa110c6688ab1099a13540308abf208a0f8456a844315620c9400281dd19a2135455f8473081636f457586f900c21af45428a3303e61f1403781bb03921b4c57286670ac215e45fc8c2903f602842e182891039086e17a800503ba1f1c5428a3300de1f0c14d821b188a0d421f0c5c706fa0f841d4860d04390fde60a8fae861f080c563402b80560162162c37109210a3e2c48c26850716242bf426b847223ba0fcc06f1145074e31885e680eb0fb46e8403583c61bdc4474005811e00d423e865d011e00d40fc8bcf141e0c940e984e109aa26445d28473081601d400285cf010e023c5a28bcf120e2f9422a826b0536))))) (q (q (q (ReplayFast.packedGroup 6 0x22e21b1c77d08ea326c06a83da820b139c23988bd10b20df483581050bc90d6e23886c4869f15445ae839501ba10e2036c5fb040e1b5402f838f1812089c35a806c85770aec05a8270864f1b1c48f402b900a00aa053c1e3014d0bae2bc87b884ff124443f8469112100ae013802b1e1a1f4c13f8335192a3b94116828f055240bc76c8025058e0c9450b8a131436176c3d8428f804e371213fcf0d004e0c74595426d863a0c944ee411786460c74520403596fe2e1c5288b010af2176c01a402b84da00ac42587d31e1a009c13f8bdb1e1a045c0138bed05d63254817822d004a216c290828f0bb62fba175c5930d360124147c6270fea15e444782cb190e2ed213fc0271715045e0138bdb17162fb42bc859304fe0dc41478049022d0a3e1478b54822f189c44787f5022d0ae60da83e084ff2ed454084cf03c609fa150c5f720990a760f1888e822f078c1658116851f28ac050885a851b11a447c878e84ff252c345868d148e167a11dc88f05963352097c1e3059629444698a4880ef18a4313872f0fea04bc3ad8076825f33345c34117990e296a03bcccd16fd01665aa8371171500ae21b826d082a009c08582d105f61ab43a0805900ee0d3c08587d30caa00943f280610c220e1c49185551cea00ac6c64087840e4134175822080ef1fac1cd80db010e016406980c5069e009c08582d105f61ab43a0885b0fa619540128061022e01dc4918555074901de280834f0b2614bc3fc835b04fe0ae41018c951bfa27541938a35051a176c03b405987361fac02c853b01a6036c147891280b31fac1cd80db010e0d3c013856301a6031408582d105f61ab43a087d30a02018408b823b1456248c217855518a60a74315880705420164097836304062a5c38983d686c708841758228825f1404030842f18a6158c37c834f0d7a0d8c3898a97025e0cf43c44059818a11dc24c8eaf0806176411880fb006201646ae84131b0904be2808061085e314c1a78b2d05ce04bc1b183ab8e1a0d1a1b1c29d145614041f7836d06c508ee28087f9047600842ef43a59b1a20046ec426d855e3e820f5c1eb04da0eac1e4439b8a0240aa1b1c593009203ea1aac36d06fa03ec01185d90c490d3e2818ef6822f045c65c850e861f0fe481e42ed85963ada175c1dd0bb208c216fc07f11d90a865998b3b15ee278c7a38b3684ff189c76b86290e5e01843fc8b2104060db407d85d9044e07746e5859e842317ec826417799ca046e0f18a8081f705dc8148a72816314845f9402785f2046c07d84cd07460844058827f004e137c0ad8d410b9225ec0f186f5046103a636b80e9032a19d213fc11b0a5a084405880fb099a0e8c071802709be1c840ad8d410b920c340f1854f0ff608c42b583bd18e50846058811b004e03ec26683a30b261c842668211070e110c04a803b13d209aa108c4cd0a6a00145eb81f3003a0f4c06f8a8a83172dac316411b823602c407280fa823703ec08d82110162009c17c88451a820be40ad81e3099a1dc44bd86f502ee1ef4118411b8162009c36d853d01f613340c5891d08e630341f7885901aa0db405880270db624740ad837d0bca269c08d418b81f6084429e80b102b60be419181e3099a1dc44bd8c0d0dea062a100c2010089084623a852f01f6133442c8c4d0162009c2c9821108a200740f98c77000909c61038e60842303ec013846f02ad046e17c835516ca249207dc0b1004e09fc6a040b1842202c421b81b90e42046c26680fb0a6e0d2c002821907ee256a08dc0b1004e084421b811a81f706e433987d501f60d8a0c5c0c5046105b60f18230829f01040f940b18162053c0d88270829f02c410880270237056c46a8cd10236053c165816d14a5053e08d814f14a502c601382110162062a14fc5fb05fd08ee62680d308ea14bc42c8c7513f21f541018c5a81631334058815b053e2354030823b085e314c150423b847629aa150cb130c521cbc26681e3119a05dc644823106da03143108f25087200142018713054213545e9890917a90a865d58909175d0a7e3fc828f84061f52146c67f047d062e0138211051a056c46a828f02e6062c08d86f511750a3e1088027051a2354058815b162609fc535884114b90a36058815b11aa09fc5358a5d1082334437981dd14f60724002427f82b6046a108c67d0fd606d41088271869e057a108c3bf004e1fac0ad8f8d16d6334408d82cb14ba294c3c8878e8317046c533417b88ba14dc31a843313d20f9c03587970ada05e20a2c6d50b120f4c332411b8646171208bc2b9061d02c63f28eb304e20012050c63507fe0c2c35880479fb606645c740458df20a3a013c18b0552009c19c83cc804f0aa423682a9004e0014321828500f609fc20a8047097a08ac0bd840d11ea094c0ad853b1d121f944898443070e0f541e18f7b028a02dc7c18c5304a207242c68555067239b47378e791d0639fc145844f01620a82013c2a908da0aa401380451f3e02060f583390dae064c0c782eb20d60b9c1d482de808b10541084027808a1f940228047082a3e7c0f581e51d12221c00f853b0d7a190c47a815b0326196c1d8802702b60b440c6818f0a4e0b9c2c6820f1d0639e46c58e6d1c763884227828d0142045c3914027804e0cfa022c08106720112040c41502b60e9420a804703d607940ad86bd1d12) (ReplayFast.packedGroup 6 0xb446348c6d1bd237bc14481ff0f0a3df4356879f05f605240968de301d63b1c19f8fce820b16ec0718655004a041432b8e02820b00942dd885b0c52190c15484cd01e633c45f940f3808e408204bc035001600ac01380971e1a16ec07180b1816203b64b6800e816302840b98a890daa25b41e980b1049e14c46f683a5116a0ca417140a182c6142a04bc0271e1a007a03dcdcf16ca40a45be4035927a028401a83570142002c01580271e1a28ac03d86270eea0a0c32b8077012e24dc8168fa8812f28ac317874914462e2a040c11b020d01ee00580a11e1a009c015828300f62e2c50480810bb64062040ca090af228ac176848b091208ea03dc00b006a3c34013802b01e628ac7c68096808f189c76b862f0e9201dc2cc8dd2806b0284005802b004e01ec7868339006a40bc34d847b008e0a0c1548343205e16ec083810503ba1f4201acd350b7611ec02382830d36189c3ba8035020e03b428285790bb6346c5aa407b801600ac05080271e1a0a0c515807b0b761b5c41a80e301020aa408381dd07161a8441c812104420d0c170826482430644082410784622a4c8108371168104160c9818f098a308a040c62f0e9200d451180810b6a176c49c407b850601ec36b8835020a0aa47cf4105945616ec04bc593006a0124040c62f0e9208c404b8cfb03c6229203dc2830b761b5c41a865b1f26041404081910d42063c03d906a820b164c0248a2b0c5e1d2404b80350cae33ea050c10700da04140838133004e002c786869b0a6602840908339074904860158f0d004e189c3ba862f0e92003c03b89371f5209cc1658b8b1dde2ed2050c02b0016041c082813301e60ffc0a280a0820f009c015800b1e1a142c2dd80e3001e041c6f18121116e31ac3c7412192ca2dc40d289f2820f00ac0058f0d001e142c07180270b7631a408281070c62064c090833900563c3428580270b76038c00782af1bde197c16888c31be602141458001013605aa090c6f90a622e3c19f818f01dd041e01581a300163c34007850b01c6009c2dd8c69020a064c08381210daa081c4428c091762017c108818f067a3f3a090cc6b00ee24dc34a825f16a9041e37c86350a621d7c408833f079a196a082c00b00563c34285800f004e186c0828555124628ac0838a831c8a04840ab8339112e1c341ed41578c5e1d24007859312aa23945c54121945614fc31787490ea22e2c16089db023e25e2083c1a31e1a003c4918a2b07d10416786850b001e030e07185bb016315544918dfe80373934139400b9e1a009c005801b192a05cc772822d01530094058401b927a006a036c71f112d006e0058027003602a403680c30fca02a2061c027151200943138775018611d426583e71b762fca036c0a90daa14ec1e9838700da244c15d80a481532a240548593004a18b4315884f0e562fcc5fa8bed16aa01242bd8b6509761d82070c4e708e61b5c083906908ca0b9c263819307523e7c835821510dd02a610386d50bf60ce432c82a4809717ec44286d507a6081c0368e89004607cc15d822709420f3c1f5401b804e002c54486270eea006c02580a90fca030e2c98bf3176a2f245f680491a020b0c19340a9872a0d8a025c6d50a7a0f4c1a7836b19360e1c4428ff70576008a00dc00b004e2a2431387750056006c0ab8593009613a41b680490ca1012e4918bdb13422fd45da8b5509ae34b201cc281050a072c497401f95022fcc5fa825717d9006e36a82070672012c174400b8056009c00f801b0c6a072401c833518a605cc7728195001634dc185404594d2078c3574039839227643f280a88037007c01580390672006c62981731dca06540c68d37001621c4385830a80370ce400d82af118603847cf818f01de0b9c69b820308b609e454c401b808a0ce432d801b0c6e0aa40708f9f031e03bc69b83171216100c09083ea8037196c19c80c30e161c4c1a3818f01de0b9c69b82031d3232b400d831a8187196c0ec89bf0805011619c86f90d7a1b541038589165a0ba422c83cd055209244d188851d820114292871300d902a64918bdb143e26845da84d71d5500e600f80271a6a0ce401c852f0aae041434d833908ea0ec41ca82e712763e7c05482af08ca083410a8ef107c60e3c24d8bb101860aa41aa42659ac22682100c0c9132900e623a86f90d7a1b5410381730b1211642ab80450cfe3ef435e8038803f009c00f41a189ce0f841cc401f8672007a021c53d01ba010c7fb404b910a20b200fc3bf14561af429e81bd003e06bc236826f055218bc325874f0ea21d4c3ab82010cb63e4c025810720d5012e0d7826f0d7a14f40de846d0552080432d8f9303762ec431a804b1d322a5c35284be80971554236829b0a7a1af43dd81bd05ce012c5968c09032a1d0c37586bf068208b4266806b04ca29a452d81a114c908061038173165a080200fc3bf0d7a14f40de83db08da225c154870b1f1a196c0ec8c3708060f84010801f11a10f8606e838f1fed0f6e7e78195035e11b40c382970fdd0efe23a815707fe27ba0abc46d0552055a1dec4ed01d10e961038fcf0cf62cb40ca85268737128c390839b0dd9029e5408bf3143e029c595439b866a21ac4d3436b892a125c052818980f206221b1c38706c6080c19c82e686c318d41b083fd06d5025e5df8b1114ca15e404b4395832a)) (q (ReplayFast.packedGroup 6 0x106c03b408b95ee2d2c5248b4f056a1efa038c05100e2201439287210162225c78685bb01c6181c03b8a81143e2d54037883e8103314c19a8195136501de22e84450c7e0e245628eb080e3014440280ca80db18e42ff8f39012635944754051927a01b442580ed00da030c36b8dfd00a2181c03880a7017e056c7868081104a0384592862900ee1ccc452836705f20a4c4c0406d80a203b43038071014e01b42dc407194720c9406c855c80db032405f815f0c0e01b40ad86e310be1fcc4398077173e2dcc37a86f3056e325447e8bb917aa022c502848300e103b6028806380162f3a028c93d00a2029c0ad80630dae02fc061884b1bfa2c9407080e5027903863f2833901c103ae37188650e6e1472031c0a705f2014405f84c902b6018c52e8975064603245b1815f018e07f41b6851501e1018e17c80bf0992056c26a86e310be1fcc031899f01922e240b8836d0a2a03ba031c0bf0992056c26a86e310ce1d4c432873710be03ac22a90511102068c03140eb817e13240ad84d50dc6217c3f982f901d60324076851501de0dd47e08a5281df056c47e904f059221043798b25081204cc50c40ed86da0e2479f8b2e81d7181c0ad892b12ae0c8c31f8389208e21040d585150d4a02f459240d998a6325430a805c817f1aec36a8885083610ac10385810dca02fc04740519e1a002c028884b00ad0146053815b0016032c3e98a6f064601443f1884117490146005886d02b60c8c5d284d50dc6217c3f9815b108201444998c950266091c50787f911fa2dea065cf0d015b002c02b40a7927a02b4786809b02563c34056809b0186009406189a7022e029a061c51510ee25441bf89d0817f09c417489d1095602fc16e40ad81423c3406180ad0daa257444282070fda2742056c0610c0e371406580ad192a3e5c12581e7044d032e030851510ee160c319839106fe079c4e880f70a56314c2ef80b71456248c2178135099a068c1f440c98a020a645548f01110a0d642c081e710e9030e06580c90d761be428a88770b0618cc1c8837f03ce06ac061852b0daa081c23040c38a16003c62985df02b2030a065c38d0a2a03264d38117015a02c636a842b024502b601280a797e62d9c04b8bec81433c3404dc00b17cd025e2be8522810f211c047408185f225fa03dc733052501de5e98b170d823caa036c6c30d822e5a031c54102b619a4337864705360d0c19a818b164a2c4c7ba875f1976023a02fc5510c9a17cc805405793220be45f340518dea2eea025ca0f019e2dea023c4710f2d01161928d18806f294406789b4805f0f9c3cb402b864a3aaa013caab01b1007e1928117066a2e6c68c400b8016007c7868027063a00ac19a8b2a80570c7478682a9004e0d0c2698b2a803f002c786828e8017007c00582af138d007e00589bd1e1a002c390802b004e007c4358329066a1a6c01785bb04b618ac1cd8f6f143e03244a68979006b051c184402f804e002c786801f0e4221ac19a869b19b6068c194862f0c4e18ac39a8ed71ede2cac15482f70fb60774116827d00d605e450f401f9e1a00ac01389a1003e032450f401f804e00ac786801f134e216c3138ed7005e0144053803712da3c34018c593009100be78680270016007c4d385350b26012c017401f9e1a009c2c9802b0016007c06285bb0a6a00d40258030806b0cd4629819501de3eaa018c0ad0b76031434d870f06da03ec60582012039007e786802700161c840158035006205cc34d86271dae014400f8283006f189c76b862f0e9209fc2cc82f7129a27740658b08803f009c3138ed700a200ac1688283003d00c601a8f0d00161c842c98031066a314c1a28039009200da01cc6d7106900de15b802b01c6009c16888ad032a083410a82131bbe379c0bb810f03c600dc48d4031804e002c786803500561c84168869b0c5e189c39a8ed700a200dc27680e900724074023803103c6041c54982f706da121c0bd8b1080731a6c08d8230806f007c02381610bb6123200fc23103c61de400f40358b26002c29a804b00163c343908027005e06cc438402f8d36189c76b802f0062078c17b8b270bb62c7a018c97314f900be34d86270eea3b5c3498a80803f1e3c16b400b805e01b40178181005e00d4005802b004e3c3400f8031171603344d0403180ba2c943138ed70c5e1d24028803101da124c1b8871d1ba500c62fd80b1040e0aec6558fe1044d00be01c802f0672230a017c039055e164c01786d50b160a8401b83d303e500be005802b004e00e446e8ee5055e00d459885bb01c61834544865f010a189c0008ed7008a014401784dd114a078c17b894c805f189c76b803119aa00bc6e7405196021ed4528403180c637c403d82310136165c0188261054e04bc0f08a5111561e7c1a98350807300d4005802b004e014404082a900ae1b5410388850422207c41c805f0b8e2ec44be82710072063c3e74057804e00ac005803500a2020407186551e1a16ec42d8025020e077432b851700ee03cc70183c107b224dc0188cf50a1637dc6b484a900ad020604085f90b76038c05080ed0bf205cc54486d512da0f4c1278ded116a1e3c55d8dce81033c342dd885b01010146005802b01c600d40138f0d0b76025c12982a90c86216c3178765020a0284043805101d6003c2bf83ad00be1f7a075c2070b66) (q (ReplayFast.packedGroup 6 0x298c01e40eb81f62c5464f80ea81f7000417a8a8681d7251400082f3150d036617b80011519032e303835c816704145184007800e13fc28089a0800f140400380b30e3e139c280802b0bfe15a434e838d01960f5406c400789f213fc28080fb0a02001c63e802a800f139c28089750a0213343618007022a044c4cd8501099a005437188650e6e217c27c86f310e60c14334832508a604644ab8501099a14ec1c380ea82330c8c48c805d108903ae32184ef01d6243a089c501000e044a08ac0150d861b8c4328737038a044e4cd8649132d001e280802b0a0217bc17a800680f701ec02e411198e21522087c50717f504263638bb4820f0cdc1a4410583c62b72080c20511bd03ee00085ed130903be03482f301e2261a05fc71b070602c60c88cda80d303c40008ad5000f001c05f402b8002028c4d64007805603ec00086b915be351c6a2871b0a9a2b9435f86cf0af22afc0348aef0bb613fc55880cd1e6e11a421487f70fe21fd479a8aa10e5e2a3c1398007058e038c639862680d300046a3854d0e3623d41578b6d1466078c26684ff0f060f545588aa1121a03343388aea805703ec000802b00d202fc6a2854d0a523d0435284cd078e077c24f84a501621c4c32081a3034a400468889ce817f03fc07d406981f601a407f40ab8e3e108a034c71b084615342668f410a5200ac07d8001015602c40928113023e01a46b181091ae102c60008aa115622bbc55f90511de633e2055c54d1a8a1a941e784a5093e086447d406995421154577402b805614ec05f863f01f60e247fe84b1094a07743528d4500d203ba015c0bf0c7e03ec00083891ffa12c425281dd0d4a351407780b1075e00ac034c2f9000202ac57483250de60b4a015c1a50c7e0e24258841b00d21cfc22b87e5016e28f42668f610a82040457486f3005504065e2801519b902fe07d863f0a7e02fc07fc00105f22bc207dc001127d03c607881a901ef00047ce40f383ba1982078c2f90352000461740ef85e6000417c89cc81db2e6c4a3819f032e231422e89aa807f07b401f40e98b96023a072c38d13a501fe03f89ea81c300ec05b817f01bd03660008b6c8197316410c863903be229c1b283de814f1b0405340c9863a2c9a061c0c3131a263a061c5dd133902ee07180df01760fba05fc71b090a351205ec71b0c061dea058c06913a20e5a056c5ff065a03fc25840ab80020bcc55740a78d922bc2050c957133e11544c3401980323fb204fc09f034d026e57680a315b5026628685548007000c65b405581ba3a2201fc6410b06245c122800903a2015401f4071855207b4038407b8d7218c415786170ba90196072865680b7270c0378a28807b1c2c0b740118002028a001c1cb000618ec22f824d047e0c4c2c1824a801b248c05189c48007000c11f8041007a32ec0d781550305000e35d863900062d6465d40038bfe1aec2c981690396026c37c84b10b060dfc6a580ab014240041d983c7079632ec17e889b02b2066c0c8833b098600340cf8153030e27044b5870d0806000c33b811c8007197c0e986d91f121b6c00880030bd220cc39387dd0e8a052c0328d6b104e38cc02d8d7880cb388c7138db51c4a38ac224832a800701946b78003104e049c0a5876d00f63854709844701323db203dc11502323602001ce6d1b16388473c82750005004603d85e91cee375c6c48e811caa387c088801080f720cc41887dd029638a471a8e371c0e35ac03d40a18396092412a87a681370174637409383c6200a048c323087d022e27c8094810311745f1407b9e3e0b6425b844d1cb23dca00bc01d002e07ca03bc53d14ed0146320858703d2112a005c6110ff211d400c81cf061d00060008051001607b4031400b8016212c06540518002002c05086410dae030c30381ab19160142038c767011d002e49e800a80c70e9c047404b845a205a005c00100e201dc00087c700162f94786807b009601dc0858001001610440318ba5001602040058be716f623cc0248b451abe1b8c234873905c9020609884cf16f101ee03b800106663c3402580770002002c03d800517cd01ee280806103ca07aa025c07700021f1c0008077044a01dc000814308223be40058ba50016012c0988be68097357c0058be716f6012c0248f0880ef000406580718c8230d430381ab1916403c352805183ee02f4128401f8a6a13f447f8e89070a0fba000c051003e1c04000401f80a2000400f82af0f1a01c200fc0510e42225c028808b077a000400f807700a201c4002872102b61b6c04088d5016213240488b2500f50246390800501022442045c001003e001402880710d76022c18180e30186024438285a70b462e544e8840706d1024630386d7035616dc23f81008117000400f800500a201c40f3872102b61b6c0408b1311aa01dc05884c9011601ee439862902c21de41cf848d00f62022045c5830c6614aa03bc05100021c94038401f80a21c8444b80510116007c04580510c0e01da045c00100e31b6c056403988ba14dc27c86e8803f181c27686d714c10006028872100e212a4048801f137a024c27687250c0e00e409580c301d2203423180250caa25dc2dd80e31c06026c0428001143e0094053806f15ee051c04540a792520b540948286813700945e18bbf14ca08d4588409380a201c4048809a80ef) (ReplayFast.packedGroup 6 0x3fa009c387003213e404580390c3e004c36e84790641006608d80790dea1f94017863f0c8618d400c801100b600544678084803300bc321811b0fca01e4491807f1342011408184cd00320252081c6f50c5a20645ed8efb143d0066017863500fe0e1c321853b07de0064089407f82361f94000802f0c6a190c31f80790dea0e1c29d850107de0114233862717ce2ed45f98af10af61dfa017c11b0fca01fc491803d0a760e1c08d80790a02188406d838107de1b742338045005e0b7a03fc0010fca356c008811b00f21bd4081805b002a1b8c430807f00560e0436e88cf0c4d01fe08e850100fd047629d80ad0239040e1c3810307021454015411b815a31da03fc7d700fd04560cd83aa82230ddc0ce84fd1a41000e2c18002821f06bc478410b819e0b3c0ee860700c2070c08a89fa820f0dc459482c4807300e40454103848e0af46e080fe81f70044282400d801a1c24464409f88262cfa006c09f0206041c07d80010019041e030810281f71c443848507021e15ba04fc1b10205014e491801113890036154810b01f61c44384869f03620d1c0cf819b032e04d4293800d1996304c657809f00a605a45318c40801b1aec35c800c8207002c35d86b90056268207dc6bb020600ac07d821f020d040e07d821f0206041e27a812082071ae401e40fb8d7201d427a80610d323472025c57b01f500a601481f700962fb207fc2bd0e9903e631981aa81cf115420e40df822e017402240d3982a039a061c51f10e5030660b887280eb002c03a40ad8016001a001c003015902e615785fd0e2e3ab42fe86390e2e1a0c1e3881481631b1c06040a99aca151c2c384a50e5a1522053cd61026a2682051c19f1921026e27d8e7a80f301e45e48e7b00022b2403c8bc90a122da203cc0010fcd01d67cd806880af0cdc0aa8107030a061c3788cc105e100f600589a0805b18e4513815d00ba282c2ff85830222000c66b8318803b14fc31a8df9087a01e411e400b85e603fc085860f00d100165b0801d071e0e341b6800500021af4054805701462fb4005802d12b2037c05c80b7007a06f45ff826d0d36302c27b809a807b00b44ac8005003a0e3c00580df01720004054805701460e341b687e50d7a029c6e187a5045a009401e80a317da20847ac875b00ea0bcc04d403d8e5600f2053c01917da09b405381dd04ba18f405880491eb102c6136885b1d69029e42d82eb17d900b600580a90002015c0518bed003a0e341c7837d06da14bc51580a703ba00b401180c304da04b2053c713001600743f282a9069900b6000801d071a02a402b80a3001614bc24e802c807b18645f9402d83ba2fb41b6810304da28ac096400b805a0fec1ab84e7003a0e3c1be87e5007a002c5ae403d8152000402b80a3003a2fb4053847309ce16ac06a837d06da009405885d9076e3d6432288210d521a94394803d0b8e16f40fa81db045a22fc5f940b1800a007423984e70b5603541be82a90b8e046a02bc01d071a001402b80a9803a139c23986cf0c8a0edc180401d917a0aa44a04005800a22f438987e509ce2fdc590801d080e034c386847308163acc000821b19b6171c5a483a9140e131a00ec0050fca2c84005801d0ca60004333400b8042002a00ec005029a00141d484e509ce1f9410e8005117a1c4c23984e508163acc3f2903d048605341d484650245002e31b85910039001600286bd015206f400540a981521c3405840a981520ab41d5800b800a0df4239840b12b2034c12c8023000a18dc1be8eb3005a1f9435e8243095e049c00586d30cb502a6002863706fa11cc2058eb3005a1f9435e885519de256440880d30f660a140e58022803b090c09340058fca3acc239840b01f204941c68129000a139c73d826d025e007401688c31fba08b40eb879b01522f9a097c3c90e26094481e412589ce3acc3f280f902520df4239840b1ce20aac0ca824110160f2455e855881f300b41be84730816139c35e812f039e008c2a380f9024a04ea097c4e7084e03e40698dc903323eec0c683b9026d04b61758be68257008c66b90108253139c26183b909ce0482016c6f90fca1bec38388bd1e962144016412788061492092c3b9079e3e1a08dc2230456083c08d8e7b042e22a4034411b80c600aa086c54b1769039652d80a314b1030e0e681cb1b823b32057c37b06c102760f1801a810f11c4092405b80b60f94043408f85361f0a02dc15f010e000404784d500b501fe29d85510e760e4c31f80db18ea01fa047c087099a0274047838d03ce181c14c81ef1d121604767409d8002028c057405b85ea016a043c015061a004404380e5013a1bcc06184cd011e1b6c1918325123a198c0f481f10731039618684cd0056023c29a83a301e2169408d810c81870bd400085b905f22104498408787ea004404387250619021e5d184d91315021643980011ab501d60618993124e262202dc05b193e2b4a02dc50101462b2c2208edf071a03940438ac10f92181c63e806103da021417f8a95159e2edc02d8074824b135c2b2412380c213d41ee41218362347208fc579053904761c9873b0c9a046e02080bb817610e2047c64d011d046629e834e8157180405541098d82042208ac01d0739044e35a8a24820b0aa40fb81ed0c0903ee6dd8cf5081e33b201ec473034100e61c3845d0072)))) (q (q (ReplayFast.packedGroup 6 0x402a801b016602ec0488111011e07ea00dc0f10f8e026c159801b01e7078c04240e981e603a409283230002006c15980fc80e704b4409407180e601c2088c0bb00de03f2053c0cf0155026e053809b018a0fcc5538112814f031469487210a7206dc1f88571030a029c7838174814f031469487210a7206dc1f88571128e01442188033030a06541f980a681e30fcc01e409b818a026c088803c805b00b42ec843701e100b6016801308c90576102891282a70c94055402d82a617641e583c7071e0ecc0168399040a395c2e8402d871a004c47a8153071e0ecc603801106fa114c1b6815d026a00b426d841e805b05240cc802c82bb1ddc256808b0af61bd402287b90c520494398841682b71d5c1344157826a05040a4415397ba054c1c6804882a72f7408e84530bb2054a093c1270195054e47a808506da004c1c680d30022024c4148747083a02ac7eb807482a3017c09a84a0829b03342a1808080f3149c03c414b897201e20a4c4b500f1051e2008078828b154c03c41438a9e01e209fc15d00f104f624080788277120c03c41378a6601e209ac52f00f104ce2968078825311ec03c41058df601e2014c1050051015e0d78056819304a406440af8b1e02ba098cfd7007904be61a808a825b0ad415980c0825323d408b412785e603da092c1e301e5048e0008667003100460088be68243004452b4029802200a206fc01101bd029e00880a6821b004408640c980220322059c011016500de0088036823b00445f640598022016208bc011022d0116008804482370044136411980221a5208ac0110d35044e00885ba804b004401240f5802203d2087c01116cd042e008885a8207004458440fd80222a7a079c011149103a60088b5281cb004450d40e18022294206ec01114f9036e0088a6881b3004456940d580222fd2069c01116a903460088b2a819b00445ed40cb80222bc2063c0111715030e0088af68183004454640bb802228c2056c01115d902ae0088a1e812b004452d409180222732045c01117e501f63e6836d0215003e03e801900220aa4042807d17ce078c0078b8b0646216c14d808b0746287c067862701223b5c11682f7059e2cac1588dc28117141c007408580222a0203fc011185d01f600882af004a17c400783e501e1003e00882af17160094323885b0552037c3138ed70fea003c2f885810dca01fc039807d03860db4248846906de02060088bb480fb00440ee820d059e1ffc03e407f80220abc01282a9018a033c0668a1f134206d403f81ef0432054203fc5f11eca070c389863f01f901ce31387f51dae373c0798dd2801f004415480df055e216c5c580250c8e003c06280cf019a287c00f89a0801f00445f386271dae0aa403884cd00e621ec00781e30fa60b3c03ec2b314ad01ce2fd8fd9075a307c1e2407180222f9c31387f51dae373c3c78dd3000200641b681e31a1e039201ec0110079018e4b5807880bf11d403c401f80c206d409a811500e5004617a8010802b13d40308120802300040088adf0db6181c03a8071002a004c1c682ff07ca119200ac0011562018c0ee805f002a1b844e9836d064a033c39e868f1b9d005602f81690db6181c03a806100c607bc0f3801f002a14541b68001064a2d6c063401580022c14038805f02d21b6c303807500c2018c0f781e7003e0c9400a407180021b6c303807500c2018c0f7805f02d2199c05585eb0d3a0f1c0d880d280bf000417a805f139d007e0dc8507003e034a02fc00105ea004456f80010db601c430380750cfa017c02e8a210002017c582867d0fd63f5c00acb5b0c4e218400a8001010a08cc526405f80c203a4038863303de06ac0688150805b129c03c4003805a000a02dc2a90e0621441a240558cfa0062029c07d021d0036006896880a3003442e403b801a1092017c00d1d4500ae0068ed08043003438a401d801a1ada009cbdd002602b400e40138042004c015401d8c7e004c00e83870a760fbc04a80bb0d623c62010c03d00270074009811b00f200041c3853b0fca140431083ef018a119c010863f0c8618d446a802f11aa1bd4315864b0c4e3dbc3ac803b00a2014c16782b301b1014e05981e30b2a1dfc52d4051846205b402880b30d96296a028c6270eea18ac118816d016629e415985d680772f845068b19054629b2017c0790dea004402d8015018100860008021002200ec1484021823600741c3862101b600bc16f83e711aa14ec28083ef08ce01e43cb802102361f94491403b8a02017a017c53b070e0e04028850107de119c00e8013023601e437a80010fca00bc01d80111ab6016c00a80c2807701e437a810d04da2fcc5f3857b1d360ad4595402f80421f94000811b070e014429d850107de1ac4233801d0026090c40783e700a601e4017826d0f2d00be0088290804300ec017802080771c2c321863504d500be22e853b0fd10086045853b010200ec27c8443003b032c1c389b1003300ac01e40138236004c00c801d070e013c29d832f004200bc03e8039827e0172017cf7f13d606440dd40218a76062200ec3870026006408d80d501ba007408c80550046008403e805d07fa098c12c83ba8043004c29d810e803b03741c3804f0a76008400e813f13d5007603e817f01fe017200cc013070e26c40df808b08ba27a406a801d01c2) (ReplayFast.packedGroup 6 0x3e16781dd0039002600f80290046003402280db00123154007401f8052021406386f301161a3c34686ff0046003403e80cd00b200740ee82cf0f521eac4a4872f0e920db400f848f00ca00fc687801104e60472014c323001a00c40f1801100521a3c063810b00b201c2014c00d015600a433c8749018e008c0678c87019900a6129802900120202018c0c7001a02ac014825300120c8c01180cf006219e41bc87491dae00046e982cf05660482018c0230d1e0b3c3d58749003e0332014c01501a1008e000807f07ca03da00ac00d015600f400a802306521e2a011c015063a1bdc3158f6f006a04cc01e801503721c84051878a802b033401e831d0dee18bc3a48015003f0034011400f801a038401b8c8701290036006803101a200340188115063a232c399800f0c961d64154801f03ba0bdc062889d0031007e006803111961ccc00782a9003e00640da80610f9e0e8200fc00d055200c408a831d0c563dbc3e0822d0fb60ca403c8342801f01f4014812e801b03b4006860700ea003400f81dd10ee022c1d3860700fa197c0018117022a18ac7b7862d109e06d4030822b0536003c33680f5011a0ad467b830702820ca41d58d54811b03ac22a80c2803f00343038003022e04543258759003e01d2006c00d022a023400c804f0c961d64006801f800204b4305801e811b03cc008407d86620352021c0c9064a0c8c04f80e48083017c09a850102a20fbc1be8041008501de0028298804304dc0104073818a018e003815080bb091431b8e4a80af1cbc39b859d0dce19ba001c00300620172026c031015500760e0801c808710140a4401d9862000400e40238102031c02c8c86803b00c4055832501960bcc07b82db11ea03540458373109e03340128023045a07dc1548049045e071406940098012000c02e8999007900260048001000a032c159801d0086004406980c7008a01340ee89070079013602c8371059e38c43d58749020d010e37e871f08420abc4a0401d9662002606a8001003a018c0028085008601143138ed70cf21d2406380cb05e611ac69182b301ee0db416781dd03c6004402b8009023a20ec0454043803a011404286271dae018c0028043018e02ac06580cd00160acc07b82cf03ba078c008807d074e034a00ec063003a0474379808b0d1e197c0228005018e013400880718a2a21dc1b681dd0f410076379808b0dea010c094868f0d1a018c02286fd000a1b4c2c4801d010a031c15f80f90022078c16787ab12921d241b6848f1a1e0192031c00500b3029c06340578cf21d1c02280ab00e2224c0e184cd0e2618fc1b6847d01a6039c06640538566032a021c1330286082401e4041816e10140b34005838e000400284e70086014c03b84e30bfe3ce42b48623008a031404685850b0e07740208ec90216015c37782ab00e5015e05a8a5e80a7139c239835f038e048c021c4e708e6178c02184e7038e014c53b8f010c0e1c4c04680a900e9014e0e38005009e004408e8043018a000402686271dae014407d8bcb0159014608e8011009e0134496811f0109013e08b800d008901363478085013a0352021c1c7000a139c23984e3183216ac606801106da04d437a804516c204742bc87b9181603ea015c467156a017a011c11d0056022a001c00d0c661bf402880030046003404d81590355000e0188003001900ae01280968047004c0188038801b03b404f800d064600ac29f87b7009e008c031814d0282013400980c68073002c01c402b8002032c008809f03c60c8c02987ab0e923b5c02180ed013e0c8c006803100ba004404080d30ed6323c01580c6808703b400080d90022027c0f183230086014e15982f3059e03dc062801e808703b4008809f03c60c8c018805d0eb23b5c335876b0056046201cc2ef01ed003600c800d01ae007a006c0ed1d660164018805d036a010c37a8fd7013e1bf401c858f00ae031c04d81410646192c31389010eae1dd41f38525045a0c44006805280af1c2c3898056807303b4018803880b3013c0494043827e04dc02c80ff052e2eb2015c13f00be010c015409f80620212015c53d027e016407f8db31f99000e001802a8137018c06380cd0062026c19180848137008c37a862f0e9205f407b81b5066e0eaa049c53f01261edc031409382b20504018805d00461bd404280c70cf20c8c23587510016013428c80f7029a0f9c15c82590a4a091c09c8bac804704fc0114063835e0a5c0c3803100ba020c45086b5015e335a011c0230dfa0142011c1370062017402c80ff00f20a5c67e8023033e018a03cc1ad0079016609e81470291014e008811d023e228c04f80928063251c47a8059026e055402980d3019a00c400889170116026c04080790d6a017c09e813b062a031c09587fd052a0a5c7a985d9067a08aa03cc13700f2064c0c3833719260bc204dc129028a01e202cc15500a6034c02a80d5019a00c400886f5122e022c2bd83ed18a6032c1598091000a031c02c846b0f02105c3f087750fea0b347d64091829a0204086835a80a714fc029408f87da034a018c16500620cdc44d405581aa115406640318c0e322a00dc01b046e03c200dc011006203c43e3811d0022026c074801b01ba03ec64480550f8620ac072829b02b5006e08e801b01e21f1c33e8044803703c43e380110af2)) (q (ReplayFast.packedGroup 5 0x660038966802b000c05c89908027000c73d84cd1b9a15e43f880b100f6253a008c00b12ad002600188f70c120022007c0030e36016c017400d800e2952004ca450005001e5ee8002800b14444c340038012007400180d1001e00240098007000a05340068471011200e40554007801200140408001000e00240098011001e000c002814d002a034c08a862b01aa201c06880cd1a5a3d1c26b80f70fd602aa00ac00900260014021811b063a009c07581030182023404380f680230024009800f0006000400a808b003234ec008857b025a022c004800501a60fb4048401981160024002814d022a045c31580d3100e0fb46ee8080801f002402f800f04ce00f2007c0090006005400c89a9001d006600480030002046c02f8135022a00543258759025a006428083d702a2031416781dd0201003e0048013008200f2001c0090026000c0a9800f003e00542c4806707ce002400280810036007c0048005001e000c26880150b12019c06683e7010200ac1228135028e09ec3e5400f803e0004045810b001e00d400f400f8c56201c00480050102034c03f8053001e053467f400f8c961d640048073001d007e0048013003e00440018001000e005400480cd01aa034c042807f00aa02ac0f180f70046119414f402380de00241b68d490f9a354c0168c3c803f00540048d130006007c0f381ef03ba011400087130c66169c0858009010a032c05286cd05660314279401f802a12cc004401b829a011a003c00900260054157800700160a8403080f6800f0abc00d80150bea007c00488f500fe03dc003823900c208a430b801717ae057200dc00911ea00e200ac01511ea021400d8015003f0024300806d00e9006e00a81310022006c00f8023002a23d406f808b0de6192c3ab80d3015607e40878ee50cce049a00fcb31002b00f400d808b0de6009400f80310022005406a80d30092012a00ac0290062005401ac325009900c603b800880530024002801f0532006c0128009011600443f580410236023c6dd401f8026002200ec43701e1006e004800518fa007407887a30035007600e800918fa048a00ec01d064a0c74055800301a100760048c7d0026005415480d300aa035402480050102007408e80110af2042400f862f03aa18ac314874703ba015c46c87c101a201ac1168f3508322224233847107ce055a00fc00918fa004c00a82a9022a000c02e4015801203540248011023a013c00a401d801231f4008811d0c6218dc027804901aa0056042811f00a21bd4062800b00c5003600480050101002600a80d1001a0c940268008801b007c32587590002014c004800d00b2) (q (ReplayFast.packedGroup 4 0xc006800f000a001c64f80e30c1e00040048e7b099a11a42e4893f132e245464382b30fe2156c0ee8011132221dc41d899a8023176c6398434801f000c64f80070016259a006c3310006002c64f899e801317e400140058012000c00281b51dda002c4ba40098006003c00885f90e3600140db800d0076001c0da81a3001239ec266800b12ce02844ab89970ace10a440c89910fe6180c79f8d4506da1a942588f5f12c5004600281b7036a002c4c3400f800a06d4004800b133d0036006860f000500360018007000a06d40d180091cf613346a28d470d7e1b3c00580ef129e1bdc18e8975132e267c12f8957063e259c146857d13350016001800f0e360d2c2fc80150c1e3974002803304ee2844041400580063bb41f9860f002a0044007871b1aaa04dc04c8d591a4e1a9464f8e5d0eba17e41a580091cf6060c006820b001601a4002801713f6053c25283b50cb6004a00bc21907a22dd44c881e312550056001871b19b50046001871b18b9003e001871b068e065c00180070a7e327c38d8347001e0c7c1f980bd0bf23bb40048e7b030e06142e0800d002e183c72e820b13f6067c32c83c30022004e00580051ca6265a008c0030a7e1c6c0828021085a052a004c0030f0e0fcc7768c9f001223d4008800b12ea005400c8013132d) (ReplayFast.packedGroup 1 0x16000c003860f193e0014422800101dd001e05f80028003000c64f8eed12ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34831 : (runProg 6 (evenMask 217) (s34831,get4 s34831 0) p34831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h63 h64 h79 h84 h94 h96 h100 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5034,Z943,Z943⟩,⟨Z1914,Z5972,Z1914,Z1914⟩,⟨(R u84 Z2705 84),Z7168,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4011,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1126 u94 94),(R (R Z5312 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),Z6192,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2929,Z7849,Z2929,Z2929⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4727 u63 63) u127 127),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1459,Z5549,Z1459,Z1459⟩,⟨(R u100 Z2283 100),Z6460,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z689,Z4885,Z689,Z689⟩,⟨Z1743,(R (R Z5782 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z6791,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5208,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1952,Z6040,Z1952,Z1952⟩,⟨Z2755,Z7290,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),Z4223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R (R Z5463 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2185,Z6260,Z2185,Z2185⟩,(R u121 Z2953 121)⟩,⟨⟨(R u28 Z560 28),Z4778,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1510 62),(R (R Z5580 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2336,Z6572,Z2336,Z2336⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u79 Z754 79),(R (R Z4903 u63 63) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z5802,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6894,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,Z5233,Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6090,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z7464,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4515,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u26 Z1289 26) 28),Z5481,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z2236,Z6320,Z2236,Z2236⟩,(R u57 Z3020 57)⟩,⟨⟨Z599,Z4816,Z599,Z599⟩,⟨(R u96 Z1652 96),Z5740,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,Z3355⟩,⟨⟨(R u1 Z823 1),Z4958,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1852 100),(R (R Z5831 u63 63) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2644,Z6965,Z2644,Z2644⟩,Z3611⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3860,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1088,Z5288,Z1088,Z1088⟩,⟨Z2070,Z6142,Z2070,Z2070⟩,⟨Z2884,Z7676,Z2884,Z2884⟩⟩,⟨⟨Z488,Z4635,Z488,Z488⟩,⟨Z1384,Z5499,Z1384,Z1384⟩,⟨Z2261,Z6383,Z2261,Z2261⟩,(R u28 Z3091 28)⟩,⟨⟨(R u79 Z638 79),Z4864,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1698 65),Z5759,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6733,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3428⟩,⟨⟨(R u26 Z873 26),Z5002,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u100 Z1868 100),Z5858,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2677,Z7077,Z2677,Z2677⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5043,Z958,Z958⟩,⟨(R Z1922 u69 69),Z5996,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u100 Z2709 100),Z7191,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z302 7),Z4039,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5426,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z543 u67 67),Z4742,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1470,Z5557,Z1470,Z1470⟩,⟨(R u100 Z2288 100),Z6476,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z703 u94 94),Z4889,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1750 100),(R (R Z5787 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2544 121),Z6879,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5215,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1957,Z6051,Z1957,Z1957⟩,⟨Z2767,Z7303,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z344 7),Z4243,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5468,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z565 28),Z4782,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1553,(R (R Z5585 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2345,Z6588,Z2345,Z2345⟩,Z3320⟩,⟨⟨(R Z780 u15 15),Z4929,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1793 100),Z5809,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2607,Z6898,Z2607,Z2607⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5266,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1992 7),Z6104,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z7498,Z2826,Z2826⟩⟩,⟨⟨(R u26 Z452 26),Z4547,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 (R u26 Z1300 26) 28),(R (R Z5487 u63 63) u127 127),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2240,Z6336,Z2240,Z2240⟩,(R u57 Z3033 57)⟩,⟨⟨Z618,Z4822,Z618,Z618⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5744,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6680,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3375⟩,⟨⟨(R u65 Z840 65),Z4962,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1856 100),(R (R Z5837 u63 63) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2657,Z6986,Z2657,Z2657⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u54 54),Z5296,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2086 57),Z6154,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7724,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),Z4667,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1389 u92 92),Z5504,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2271,Z6400,Z2271,Z2271⟩,(R Z3119 u92 92)⟩,⟨⟨Z652,Z4869,Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z5767 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6747,Z2489,Z2489⟩,Z3443⟩,⟨⟨Z897,Z5014,Z897,Z897⟩,⟨Z1873,(R (R Z5865 u63 63) u127 127),Z1873,Z1873⟩,⟨(R (R Z2692 u20 20) u36 36),Z7103,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1000 84),Z5048,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1928,Z6016,Z1928,Z1928⟩,⟨Z2719,Z7212,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z310 7),Z4083,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),Z5454,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6228,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z2945 57)⟩,⟨⟨Z551,Z4748,Z551,Z551⟩,⟨Z1490,Z5564,Z1490,Z1490⟩,⟨Z2310,Z6492,Z2310,Z2310⟩,(R u126 Z3205 126)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4893 u63 63) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1754 100),Z5794,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,Z5220,Z1027,Z1027⟩,⟨Z1966,Z6060,Z1966,Z1966⟩,⟨(R u126 Z2800 126),Z7337,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4251 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5472 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2200,Z6284,Z2200,Z2200⟩,(R u121 Z2961 121)⟩,⟨⟨Z576,Z4804,Z576,Z576⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),Z5721,(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨(R u126 Z2382 126),Z6620,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3325⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4933,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5814,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2612,Z6906,Z2612,Z2612⟩,Z3586⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R (R Z1075 u69 69) u87 87),Z5275,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1997 7),Z6116,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2851 u63 63),Z7566,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z467,Z4567,Z467,Z467⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨Z2245,Z6348,Z2245,Z2245⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z625 u15 15),Z4853,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1666 1),(R (R Z5749 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u79 Z2434 79),Z6700,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3384⟩,⟨⟨(R u65 Z849 65),Z4968,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1860 100),Z5845,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2662,Z7025,Z2662,Z2662⟩,Z3645⟩⟩,⟨⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1108,Z5303,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6160,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,Z7809,Z2908,Z2908⟩⟩,⟨⟨(R Z515 u15 15),Z4687,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1393,(R (R Z5508 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2275,Z6420,Z2275,Z2275⟩,Z3124⟩,⟨⟨Z663,Z4873,Z663,Z663⟩,⟨Z1729,Z5772,Z1729,Z1729⟩,⟨Z2504,Z6759,Z2504,Z2504⟩,Z3454⟩,⟨⟨Z909,Z5018,Z909,Z909⟩,⟨Z1888,(R (R Z5870 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u84 Z2696 84),Z7126,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R (R Z5053 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6028,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2741 u54 54),Z7275,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4211,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5459,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,(R u121 Z2949 121)⟩,⟨⟨Z555,Z4770,Z555,Z555⟩,⟨(R Z1498 u94 94),Z5575,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2320 u46 46),Z6516,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4898,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1758,Z5798,Z1758,Z1758⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5228,Z1044,Z1044⟩,⟨Z1974,Z6079,Z1974,Z1974⟩,⟨(R u126 Z2809 126),Z7393,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4365 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5477,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2208,Z6300,Z2208,Z2208⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z595 u92 92),Z4809,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z5731 u63 63) u127 127),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u126 Z2390 126),Z6644,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3337⟩,⟨⟨(R u96 Z803 96),Z4952,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1848 100),(R (R Z5822 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2623,Z6926,Z2623,Z2623⟩,Z3606⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3837,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1079,Z5279,Z1079,Z1079⟩,⟨(R Z2053 u36 36),Z6128,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7631,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z479,Z4607,Z479,Z479⟩,⟨(R u28 Z1351 28),Z5495,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2252,Z6368,Z2252,Z2252⟩,(R Z3069 u127 127)⟩,⟨⟨Z631,Z4859,Z631,Z631⟩,⟨(R u65 Z1689 65),Z5755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6716,Z2459,Z2459⟩,Z3390⟩,⟨⟨(R u65 Z856 65),Z4975,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1864 100),(R (R Z5851 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2666,Z7035,Z2666,Z2666⟩,Z3661⟩⟩,⟨⟨⟨Z291,Z3879,Z291,Z291⟩,⟨Z1118,Z5308,Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z6176,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2925,Z7830,Z2925,Z2925⟩⟩,⟨⟨Z523,Z4711,Z523,Z523⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z5541 u63 63) u127 127),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u100 Z2279 100),Z6440,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z678 u46 46),Z4881,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1738 u36 36),Z5777,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2509 57),Z6776,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3470⟩,⟨⟨(R Z938 u20 20),Z5024,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5955,Z1897,Z1897⟩,⟨(R u100 Z2700 100),Z7158,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z945 84),(R (R Z5035 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5976,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u100 Z2706 100),Z7169,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4023,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1127 u94 94),Z5420,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2930,Z7852,Z2930,Z2930⟩⟩,⟨⟨(R u79 Z532 79),Z4734,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1461,(R (R Z5550 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2284,Z6464,Z2284,Z2284⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z699 u94 94),Z4886,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1744,Z5784,Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z6823,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3501⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3776,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5211,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1954,Z6044,Z1954,Z1954⟩,⟨Z2761,Z7294,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),Z4227,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u32 32),Z5464,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2186,Z6264,Z2186,Z2186⟩,(R u121 Z2954 121)⟩,⟨⟨(R u28 Z562 28),Z4779,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z5582,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨Z2339,Z6576,Z2339,Z2339⟩,Z3317⟩,⟨⟨Z758,Z4922,Z758,Z758⟩,⟨(R Z1789 u36 36),Z5803,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2593,Z6895,Z2593,Z2593⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3808,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,(R (R Z5234 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z6092,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),Z7465,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4519,Z436,Z436⟩,⟨(R u28 (R u26 Z1290 26) 28),Z5483,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2237,Z6324,Z2237,Z2237⟩,(R u57 Z3021 57)⟩,⟨⟨Z605,Z4817,Z605,Z605⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5741,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2402,Z6664,Z2402,Z2402⟩,Z3357⟩,⟨⟨(R u1 Z825 1),Z4959,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1853 100),Z5833,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2645,Z6974,Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u54 54),Z5289,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u100 Z2073 100),Z6144,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2885,Z7683,Z2885,Z2885⟩⟩,⟨⟨(R Z489 u90 90),Z4639,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1386,Z5500,Z1386,Z1386⟩,⟨(R Z2267 u36 36),Z6392,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u79 Z641 79),Z4865,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1700 65),(R (R Z5760 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6743,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3430⟩,⟨⟨(R u26 Z882 26),Z5010,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u100 Z1869 100),(R (R Z5859 u63 63) u127 127),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7078,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5044,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6004,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u84 Z2710 84),Z7198,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4045 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5427,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6216,Z2151,Z2151⟩,(R u57 Z2942 57)⟩,⟨⟨Z546,Z4744,Z546,Z546⟩,⟨Z1472,(R (R Z5558 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2291,Z6480,Z2291,Z2291⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z704 u94 94),Z4890,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1751 100),(R (R Z5788 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2547 121),Z6881,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5216,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1959,Z6052,Z1959,Z1959⟩,⟨Z2769,Z7304,Z2769,Z2769⟩⟩,⟨⟨Z387,Z4245,Z387,Z387⟩,⟨(R u84 Z1221 84),Z5469,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,(R u121 Z2958 121)⟩,⟨⟨(R u28 Z566 28),(R (R Z4783 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1564,(R (R Z5586 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2346,Z6592,Z2346,Z2346⟩,Z3321⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4930,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u100 Z1794 100),(R (R Z5810 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2608,Z6899,Z2608,Z2608⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5267 u63 63) u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z6108,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,Z7506,Z2829,Z2829⟩⟩,⟨⟨Z453,(R (R Z4551 u63 63) u127 127),Z453,Z453⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5488,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2241,Z6338,Z2241,Z2241⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z620 u15 15),Z4823,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5745,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R (R Z2426 u15 15) u63 63),Z6684,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3376⟩,⟨⟨(R u65 Z843 65),Z4963,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1857 100),Z5838,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2658,Z7003,Z2658,Z2658⟩,Z3635⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1103,(R (R Z5297 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6155,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7729,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4671 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1390 u92 92),(R (R Z5505 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2272,Z6404,Z2272,Z2272⟩,(R Z3120 u92 92)⟩,⟨⟨Z653,Z4870,Z653,Z653⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨Z2501,Z6748,Z2501,Z2501⟩,Z3445⟩,⟨⟨(R u84 Z902 84),Z5015,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1876,(R (R Z5867 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2693,Z7112,Z2693,Z2693⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),Z5049,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨Z2731,Z7225,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z316 7),Z4111,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5456,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6232,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u28 Z552 28),Z4749,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1495 u94 94),(R (R Z5565 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2316 u46 46),Z6500,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4895,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1755,(R (R Z5795 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2560,Z6886,Z2560,Z2560⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z5221 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1971,Z6068,Z1971,Z1971⟩,⟨(R u126 Z2803 126),Z7350,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4329,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5474,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2202,Z6288,Z2202,Z2202⟩,(R u121 Z2962 121)⟩,⟨⟨Z583,Z4806,Z583,Z583⟩,⟨(R (R Z1579 u15 15) u63 63),Z5723,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R u126 Z2384 126),Z6628,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3326⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4934,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u100 Z1845 100),(R (R Z5815 u63 63) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2613,Z6911,Z2613,Z2613⟩,Z3589⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R Z5276 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨Z2852,Z7615,Z2852,Z2852⟩⟩,⟨⟨Z470,Z4575,Z470,Z470⟩,⟨(R u28 Z1346 28),Z5492,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2246,Z6352,Z2246,Z2246⟩,(R u121 Z3058 121)⟩,⟨⟨(R u79 Z626 79),Z4855,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u1 Z1668 1),Z5750,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u79 Z2440 79),Z6708,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3385⟩,⟨⟨(R u65 Z851 65),Z4969,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1861 100),(R (R Z5846 u63 63) u127 127),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2663,Z7026,Z2663,Z2663⟩,Z3647⟩⟩,⟨⟨⟨Z269,Z3876,Z269,Z269⟩,⟨Z1109,Z5305,Z1109,Z1109⟩,⟨(R u121 Z2112 121),Z6163,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2910,Z7812,Z2910,Z2910⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4689 u63 63) u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5534,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u100 Z2276 100),Z6424,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z675 u46 46),Z4874,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1730,(R (R Z5773 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2505,Z6760,Z2505,Z2505⟩,Z3456⟩,⟨⟨(R Z915 u90 90),Z5019,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,(R (R Z5871 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2697,Z7141,Z2697,Z2697⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1009 84),Z5054,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6030,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2743 u54 54),Z7280,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),Z4215,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5460,Z1182,Z1182⟩,⟨Z2177,Z6247,Z2177,Z2177⟩,(R u121 Z2950 121)⟩,⟨⟨(R u28 Z556 28),Z4774,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1499,(R (R Z5576 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2326,Z6524,Z2326,Z2326⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4900 u63 63) u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),Z6890,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z5230,Z1046,Z1046⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u126 Z2812 126),Z7395,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4367 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5478,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6304,Z2212,Z2212⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z596 u92 92),Z4810,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u79 Z1591 79),Z5736,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u126 Z2391 126),Z6648,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3351⟩,⟨⟨Z811,Z4955,Z811,Z811⟩,⟨(R u100 Z1849 100),(R (R Z5827 u63 63) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2632,Z6947,Z2632,Z2632⟩,Z3608⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3840,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1081,Z5283,Z1081,Z1081⟩,⟨(R Z2055 u36 36),Z6134,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7637,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z481,(R (R Z4617 u63 63) u127 127),Z481,Z481⟩,⟨Z1358,Z5496,Z1358,Z1358⟩,⟨Z2254,Z6376,Z2254,Z2254⟩,Z3071⟩,⟨⟨Z632,Z4861,Z632,Z632⟩,⟨(R u65 Z1692 65),Z5756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6725,Z2461,Z2461⟩,Z3422⟩,⟨⟨Z859,Z4976,Z859,Z859⟩,⟨(R u100 Z1865 100),(R (R Z5852 u63 63) u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2667,Z7038,Z2667,Z2667⟩,Z3663⟩⟩,⟨⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1121,(R (R Z5309 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u121 Z2121 121),Z6180,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2926,Z7831,Z2926,Z2926⟩⟩,⟨⟨(R u79 Z525 79),Z4715,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5542,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2280,Z6444,Z2280,Z2280⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z679,(R (R Z4882 u63 63) u127 127),Z679,Z679⟩,⟨(R u100 Z1739 100),(R (R Z5778 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2512 57),Z6777,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3471⟩,⟨⟨(R Z940 u20 20),Z5027,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,Z5956,Z1902,Z1902⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7163,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R (R Z5041 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5980,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u84 Z2707 84),Z7172,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4027,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1128 u94 94),Z5423,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,(R u57 Z2938 57)⟩,⟨⟨Z535,Z4736,Z535,Z535⟩,⟨Z1464,Z5551,Z1464,Z1464⟩,⟨(R u100 Z2285 100),Z6468,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z701 u94 94),Z4887,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,(R (R Z5785 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6871,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1019 84),Z5212,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1955,Z6047,Z1955,Z1955⟩,⟨Z2764,Z7296,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),Z4231,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5466,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2187,Z6268,Z2187,Z2187⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z563 28),Z4780,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 (R u26 Z1519 26) 62),(R (R Z5583 u63 63) u127 127),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,Z3318⟩,⟨⟨Z771,Z4926,Z771,Z771⟩,⟨(R Z1790 u36 36),(R (R Z5806 u63 63) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2602,Z6896,Z2602,Z2602⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,Z5263,Z1058,Z1058⟩,⟨(R u7 Z1987 7),Z6095,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2821,Z7483,Z2821,Z2821⟩⟩,⟨⟨Z440,Z4539,Z440,Z440⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5484,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2238,Z6328,Z2238,Z2238⟩,(R u57 Z3022 57)⟩,⟨⟨Z606,Z4819,Z606,Z606⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5742 u63 63) u127 127),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2403,Z6668,Z2403,Z2403⟩,Z3359⟩,⟨⟨(R u1 Z827 1),Z4960,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1854 100),(R (R Z5834 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2646,Z6976,Z2646,Z2646⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u54 54),Z5290,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6148,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2888,Z7687,Z2888,Z2888⟩⟩,⟨⟨(R Z490 u90 90),Z4651,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1387,(R (R Z5502 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2269,Z6395,Z2269,Z2269⟩,Z3114⟩,⟨⟨Z644,Z4866,Z644,Z644⟩,⟨(R u65 Z1701 65),Z5764,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6744,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3437⟩,⟨⟨(R u84 Z891 84),(R (R Z5011 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1870 100),(R (R Z5861 u63 63) u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7079,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z997 84),Z5045,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7199,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4047 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5429,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6220,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2943 57)⟩,⟨⟨Z548,Z4745,Z548,Z548⟩,⟨Z1484,Z5559,Z1484,Z1484⟩,⟨Z2295,Z6484,Z2295,Z2295⟩,(R u126 Z3202 126)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4891,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1752 100),Z5791,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2548 121),Z6882,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5218,Z1023,Z1023⟩,⟨Z1960,Z6055,Z1960,Z1960⟩,⟨Z2770,Z7305,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),Z5470,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,Z6280,Z2196,Z2196⟩,(R u121 Z2959 121)⟩,⟨⟨Z568,Z4802,Z568,Z568⟩,⟨(R (R Z1574 u15 15) u32 32),Z5713,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u126 Z2377 126),Z6596,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3322⟩,⟨⟨(R u79 Z785 79),Z4931,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1799 100),Z5812,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2610,Z6900,Z2610,Z2610⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5268,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),Z6112,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,Z7509,Z2848,Z2848⟩⟩,⟨⟨(R u26 Z456 26),Z4559,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u26 Z1305 26),Z5489,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2242,Z6340,Z2242,Z2242⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z621 u15 15),Z4824,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,(R (R Z5746 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2427 u15 15) u63 63),Z6688,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3378⟩,⟨⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1858 100),Z5839,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2660,Z7023,Z2660,Z2660⟩,Z3642⟩⟩,⟨⟨⟨Z265,Z3873,Z265,Z265⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z6156,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7730,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z503,Z4679,Z503,Z503⟩,⟨(R Z1391 u92 92),Z5506,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2273 100),Z6408,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3121 u92 92)⟩,⟨⟨Z654,Z4871,Z654,Z654⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨Z2502,Z6749,Z2502,Z2502⟩,Z3446⟩,⟨⟨(R u84 Z903 84),Z5016,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R (R Z5868 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2694,Z7114,Z2694,Z2694⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1003 84),(R (R Z5050 u63 63) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨Z2735,Z7246,Z2735,Z2735⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4119 u63 63) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1146 7),Z5457,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z6236,Z2164,Z2164⟩,(R u57 Z2947 57)⟩,⟨⟨Z553,(R (R Z4750 u63 63) u127 127),Z553,Z553⟩,⟨(R Z1496 u94 94),Z5570,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2318 u46 46),Z6508,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4896,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1756,Z5796,Z1756,Z1756⟩,⟨Z2564,Z6887,Z2564,Z2564⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z5226,Z1032,Z1032⟩,⟨Z1972,Z6072,Z1972,Z1972⟩,⟨(R u126 Z2806 126),Z7379,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4357,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5475,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2206,Z6292,Z2206,Z2206⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z593 u92 92),Z4807,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1580 96),(R (R Z5724 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2386 126),Z6632,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3328⟩,⟨⟨(R u96 Z796 96),Z4935,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1846 100),(R (R Z5816 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2619,Z6917,Z2619,Z2619⟩,Z3594⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,Z5277,Z1077,Z1077⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨(R (R Z2872 u103 103) u127 127),Z7628,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z473,Z4579,Z473,Z473⟩,⟨(R u28 Z1347 28),(R (R Z5493 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2248,Z6356,Z2248,Z2248⟩,(R u121 Z3059 121)⟩,⟨⟨(R u79 Z628 79),Z4857,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1669 1),(R (R Z5752 u63 63) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6712,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3386⟩,⟨⟨(R u65 Z853 65),Z4972,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1862 100),(R (R Z5849 u63 63) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2664,Z7027,Z2664,Z2664⟩,Z3649⟩⟩,⟨⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1112,(R (R Z5306 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u121 Z2115 121),Z6168,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2911,Z7816,Z2911,Z2911⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4691 u63 63) u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5538,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u100 Z2277 100),Z6428,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z676 u46 46),(R (R Z4875 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1734 u36 36),Z5774,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2506,Z6761,Z2506,Z2506⟩,Z3458⟩,⟨⟨Z917,(R (R Z5020 u63 63) u127 127),Z917,Z917⟩,⟨Z1894,(R (R Z5872 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u100 Z2698 100),Z7154,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1012 84),(R (R Z5055 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6032,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2744 u54 54),Z7287,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),Z4219,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5461,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2180,Z6248,Z2180,Z2180⟩,(R u121 Z2951 121)⟩,⟨⟨Z557,Z4775,Z557,Z557⟩,⟨(R u62 (R u26 Z1507 26) 62),Z5577,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨Z2330,Z6528,Z2330,Z2330⟩,(R u126 Z3304 126)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4901,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1779,Z5800,Z1779,Z1779⟩,⟨(R (R Z2582 u54 54) u58 58),Z6892,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,Z5231,Z1047,Z1047⟩,⟨Z1976,Z6083,Z1976,Z1976⟩,⟨(R u126 Z2813 126),Z7428,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4411,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5479,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6308,Z2226,Z2226⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z597 u92 92),Z4811,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 Z1640 96),(R (R Z5737 u63 63) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2393 126),Z6652,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3352⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1850 100),Z5828,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2635,Z6953,Z2635,Z2635⟩,Z3609⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3854,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1082,(R (R Z5284 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u100 Z2067 100),Z6136,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7674,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z484,Z4623,Z484,Z484⟩,⟨Z1379,Z5497,Z1379,Z1379⟩,⟨Z2255,Z6379,Z2255,Z2255⟩,(R u28 Z3080 28)⟩,⟨⟨Z635,Z4862,Z635,Z635⟩,⟨(R u65 Z1694 65),Z5757,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6728,Z2463,Z2463⟩,Z3425⟩,⟨⟨Z864,Z4977,Z864,Z864⟩,⟨(R u100 Z1866 100),Z5855,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2668,Z7049,Z2668,Z2668⟩,Z3666⟩⟩,⟨⟨⟨Z293,Z3983,Z293,Z293⟩,⟨(R Z1123 u94 94),Z5310,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z6184,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2927,Z7845,Z2927,Z2927⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4719 u63 63) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1447,Z5544,Z1447,Z1447⟩,⟨Z2281,Z6448,Z2281,Z2281⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z680,Z4883,Z680,Z680⟩,⟨(R u100 Z1740 100),Z5779,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2518 57),Z6789,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3472⟩,⟨⟨(R Z941 u20 20),(R (R Z5028 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1903,Z5964,Z1903,Z1903⟩,⟨Z2703,Z7164,Z2703,Z2703⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),Z5042,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5984,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7184,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),Z5424,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2138,Z6208,Z2138,Z2138⟩,(R u57 Z2939 57)⟩,⟨⟨(R u79 Z538 79),Z4737,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1469,Z5552,Z1469,Z1469⟩,⟨(R u100 Z2286 100),Z6472,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z702 u94 94),(R (R Z4888 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1749 100),Z5786,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2542 121),Z6878,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5213,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1956,Z6048,Z1956,Z1956⟩,⟨Z2766,Z7301,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z343 7),Z4239,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5467,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2188,Z6271,Z2188,Z2188⟩,(R u121 Z2956 121)⟩,⟨⟨Z564,Z4781,Z564,Z564⟩,⟨(R u62 Z1520 62),Z5584,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2344,Z6584,Z2344,Z2344⟩,Z3319⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4927,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1791,Z5807,Z1791,Z1791⟩,⟨Z2605,Z6897,Z2605,Z2605⟩,Z3566⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z1067,Z5265,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z6100,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7484,Z2825,Z2825⟩⟩,⟨⟨(R u26 Z450 26),Z4543,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u28 (R u26 Z1299 26) 28),Z5486,(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨Z2239,Z6332,Z2239,Z2239⟩,(R u57 Z3032 57)⟩,⟨⟨Z609,Z4821,Z609,Z609⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5743,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R Z2423 u15 15),Z6672,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3372⟩,⟨⟨Z833,Z4961,Z833,Z833⟩,⟨(R u100 Z1855 100),(R (R Z5836 u63 63) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2649,Z6980,Z2649,Z2649⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u54 54),(R (R Z5291 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,⟨Z2897,Z7723,Z2897,Z2897⟩⟩,⟨⟨(R Z491 u90 90),Z4659,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1388 u92 92),Z5503,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2270 100),Z6396,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3118⟩,⟨⟨(R Z650 u69 69),(R (R Z4867 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1703 65),Z5766,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6746,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3441⟩,⟨⟨(R u84 Z894 84),Z5012,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R (R Z5862 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R Z2691 u20 20) u36 36),Z7093,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),(R (R Z5046 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7200,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u7 Z309 7),Z4055,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6224,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u28 Z549 28),Z4746,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,Z5562,Z1487,Z1487⟩,⟨Z2308,Z6488,Z2308,Z2308⟩,(R u126 Z3204 126)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4892,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u100 Z1753 100),Z5792,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2550 121),Z6884,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5219,Z1025,Z1025⟩,⟨Z1963,Z6056,Z1963,Z1963⟩,⟨Z2771,Z7308,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4249 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5471,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2198,Z6282,Z2198,Z2198⟩,(R u121 Z2960 121)⟩,⟨⟨Z573,Z4803,Z573,Z573⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R Z5716 u63 63) u127 127),(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨(R u126 Z2380 126),Z6600,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3324⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4932,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1805,(R (R Z5813 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2611,Z6902,Z2611,Z2611⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u69 69),Z5270,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),Z6115,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u63 63),Z7562,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u26 Z459 26),Z4563,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R u26 Z1313 26) u58 58),Z5490,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2243,Z6344,Z2243,Z2243⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z623 u15 15),(R (R Z4825 u63 63) u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1663 1),Z5748,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z6692,Z2428,Z2428⟩,Z3382⟩,⟨⟨(R u65 Z847 65),(R (R Z4965 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1859 100),(R (R Z5842 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2661,Z7024,Z2661,Z2661⟩,Z3644⟩⟩,⟨⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1106,(R (R Z5302 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u57 Z2093 57),Z6158,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7794,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z4683,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1392 u92 92),(R (R Z5507 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,Z6416,Z2274,Z2274⟩,(R Z3123 u92 92)⟩,⟨⟨Z657,Z4872,Z657,Z657⟩,⟨Z1717,Z5771,Z1717,Z1717⟩,⟨Z2503,Z6757,Z2503,Z2503⟩,Z3452⟩,⟨⟨(R u84 Z906 84),Z5017,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z5869,Z1885,Z1885⟩,⟨(R u100 Z2695 100),Z7124,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),Z5052,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6024,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2740 u54 54),Z7272,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z335 7),Z4199,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5458,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z6240,Z2166,Z2166⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u28 Z554 28),Z4769,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1497 u94 94),(R (R Z5571 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2319 u46 46),Z6512,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4897 u63 63) u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1757,Z5797,Z1757,Z1757⟩,⟨Z2570,Z6888,Z2570,Z2570⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5227,Z1038,Z1038⟩,⟨Z1973,Z6076,Z1973,Z1973⟩,⟨(R u126 Z2807 126),Z7392,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4359,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5476,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6296,Z2207,Z2207⟩,(R u121 Z2964 121)⟩,⟨⟨Z594,Z4808,Z594,Z594⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5730,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u126 Z2388 126),Z6636,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3335⟩,⟨⟨(R u96 Z800 96),(R (R Z4936 u63 63) u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1847 100),Z5819,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2620,Z6920,Z2620,Z2620⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3833,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1078,Z5278,Z1078,Z1078⟩,⟨(R Z2052 u36 36),Z6124,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2874 u87 87) u103 103),Z7630,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨Z477,(R (R Z4587 u63 63) u127 127),Z477,Z477⟩,⟨(R u28 Z1349 28),Z5494,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2249,Z6360,Z2249,Z2249⟩,(R u121 Z3060 121)⟩,⟨⟨(R u79 Z629 79),(R (R Z4858 u63 63) u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6713,Z2454,Z2454⟩,Z3388⟩,⟨⟨(R u65 Z854 65),Z4973,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1863 100),Z5850,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2665,Z7032,Z2665,Z2665⟩,Z3651⟩⟩,⟨⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1114,Z5307,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6172,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,Z7828,Z2914,Z2914⟩⟩,⟨⟨Z522,(R (R Z4707 u63 63) u127 127),Z522,Z522⟩,⟨(R u28 Z1404 28),Z5540,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2278,Z6432,Z2278,Z2278⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z677 u46 46),Z4879,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1735 u36 36),Z5775,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6775,Z2507,Z2507⟩,Z3469⟩,⟨⟨Z935,Z5022,Z935,Z935⟩,⟨Z1895,Z5883,Z1895,Z1895⟩,⟨(R u84 Z2699 84),Z7157,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1015 84),(R (R Z5056 u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨Z2749,Z7288,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z339 7),Z4221,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5462,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2183,Z6252,Z2183,Z2183⟩,(R u121 Z2952 121)⟩,⟨⟨(R u28 Z558 28),Z4777,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1509 62),Z5579,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2332,Z6532,Z2332,Z2332⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4902 u63 63) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1787 u36 36),(R (R Z5801 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6893,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5232,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6084,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),Z7463,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4419 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5480 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6316,Z2232,Z2232⟩,Z3018⟩,⟨⟨(R Z598 u92 92),(R (R Z4812 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 Z1642 96),Z5738,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2394 126),Z6656,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3353⟩,⟨⟨(R u1 Z817 1),Z4957,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),Z5830,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2637,Z6957,Z2637,Z2637⟩,Z3610⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3859,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1087,Z5287,Z1087,Z1087⟩,⟨(R u100 Z2068 100),Z6140,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2878,Z7675,Z2878,Z2878⟩⟩,⟨⟨(R Z487 u90 90),Z4627,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1381,(R (R Z5498 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2258,Z6380,Z2258,Z2258⟩,(R u28 Z3081 28)⟩,⟨⟨(R u79 Z637 79),Z4863,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1695 65),Z5758,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6731,Z2472,Z2472⟩,Z3427⟩,⟨⟨(R u26 Z869 26),(R (R Z4978 u63 63) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u100 Z1867 100),(R (R Z5856 u63 63) u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2671,Z7051,Z2671,Z2671⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4007,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1124 u94 94),(R (R Z5311 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z6188,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2928,Z7846,Z2928,Z2928⟩⟩,⟨⟨Z529,Z4723,Z529,Z529⟩,⟨Z1450,Z5547,Z1450,Z1450⟩,⟨(R u100 Z2282 100),Z6452,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u62 Z3183 62)⟩,⟨⟨Z683,Z4884,Z683,Z683⟩,⟨(R u100 Z1741 100),Z5781,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2525 57),Z6790,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3481⟩,⟨⟨(R Z942 u20 20),Z5031,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1905,Z5968,Z1905,Z1905⟩,⟨(R u100 Z2704 100),Z7167,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34831 ok34831)
