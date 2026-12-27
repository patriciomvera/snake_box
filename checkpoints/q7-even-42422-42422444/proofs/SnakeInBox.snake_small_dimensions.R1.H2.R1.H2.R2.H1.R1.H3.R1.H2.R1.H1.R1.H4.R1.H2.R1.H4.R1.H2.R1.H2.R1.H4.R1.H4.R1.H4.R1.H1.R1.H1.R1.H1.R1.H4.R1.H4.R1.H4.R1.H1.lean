import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s39962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 8191327243009885143088) (lf 57349)) (node (lf 6375596055) (lf 9060679792) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964864194) (lf 8412679162496524402732) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 7449927719) (lf 1071957875511640072) (lf 7449927719) (lf 7449927719))) (node (node (lf 684626317392527492) (lf 900805696709787676) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 963853890657894424) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1035953265466703924) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076833839) (lf 7305604288900155785236) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 102258474123275) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1035913684256079900) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 963880278936961096) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 118759604551702) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 109960223391816) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 116556286296104) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311374647448) (lf 1053967665184194660) (lf 119311374647448) (lf 119311374647448)) (node (lf 3522871) (lf 8191327234213792120864) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597573) (lf 3383707) (lf 1071978769453793374) (lf 1597573)) (node (lf 88521223381137) (lf 837753097467265048) (lf 88521223381137) (lf 88521223381137)) (node (lf 118210990497987) (lf 1035922480751755308) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 6272559594774731063308) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 80999653353768227677749252) (lf 9060122664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670217) (lf 900805692213231644) (lf 3288670217) (lf 3288670217)) (node (lf 14027432077) (lf 900819989085880374) (lf 14027432077) (lf 14027432077)) (node (lf 7584211025) (lf 7674638249566820237332) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812111379) (lf 9329049652) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 94566456066088) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564368533) (lf 1026932872743518284) (lf 14564368533) (lf 14564368533)) (node (lf 3260687) (lf 7010483408616565243930) (lf 3260687) (lf 3260687))) (node (node (lf 972865490711117960) (lf 1026937272333533268) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11732412989545260630046) (lf 126451354222632) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489179290) (lf 666607513118081032) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244363) (lf 7305703377987562766374) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 83571943833624) (lf 7969930299621600002122) (lf 1409392645)) (node (lf 11476983971) (lf 900803493190074392) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 102262634922036) (lf 5973286983) (lf 5973286983)) (node (lf 8121000009) (lf 7969687071156861091852) (lf 8121000009) (lf 8121000009))) (node (node (lf 7527046280383705464964) (lf 126453166161960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 774704905868115996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 100064014762038) (lf 16040730831) (lf 16040730831)) (node (lf 1728691) (lf 7969930269934786052116) (lf 1728691) (lf 1728691))) (node (node (lf 86321931657363) (lf 1035927976698888203) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824099) (lf 1026920777309929512) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1026937271326900308) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 8191093047033168429088) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 117655797940235) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515697) (lf 8043600165833586163756) (lf 1515697) (lf 1515697)) (node (lf 122610177917086) (lf 6125039683181291503624) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539285) (lf 8191327237512327004198) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 83571944390680) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 900803495874592792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 981901273039798324) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411962027) (lf 7969849200743446724620) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 1026915282369413164) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 900805695434719260) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 963872582892437562) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307161176) (lf 999889283538255894) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447000599) (lf 1026922976333217803) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552530086) (lf 963880277192015912) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5973401625) (lf 117655798153302) (lf 5973401625) (lf 5973401625)) (node (lf 3195179) (lf 972878685319921696) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 125353654681700) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758963907) (lf 900814491930394668) (lf 13758963907) (lf 13758963907)) (node (lf 15772459235) (lf 7305658325498614562824) (lf 15772459235) (lf 15772459235)) (node (lf 3424613) (lf 972878686393663536) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 972881985465417790) (lf 548869)) (node (lf 14966595743) (lf 9329164400) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964814980) (lf 8412697176895033917484) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 65428391780423) (lf 7969885227341442498568) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 900803498022609030) (lf 1026906483658555403) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035927981061849222) (lf 981868290106933272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 125352782102580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110620845065368920025317422) (lf 828750302298767380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 112155286732811) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 94561490010152) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 8486529204579442917448) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 936853181466918934) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454868) (lf 109960223506504) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855786745484361882) (lf 117655261069352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 1053968764158951526) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 7305658340891777351716) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3506559) (lf 7969930293024530235454) (lf 1597575)) (node (lf 725166411895472272) (lf 981868287690604568) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127008023060679) (lf 94566053969964) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121016421) (lf 7305577262904345001996) (lf 8121016421) (lf 8121016421))) (node (node (lf 86321394720901) (lf 100059182333963) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 1026906483658653724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 963870383332311094) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792661942320) (lf 936849887495585812) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161191059) (lf 9060728884) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 116553870114856) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 1035940072535146572) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 7969714100451206758426) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 116555749425163) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 128650914381864) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7674512142180183867400) (lf 6376087639) (lf 6376087639)) (node (lf 3440973) (lf 909828290939273254) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 900803497418096664) (lf 8781623067663315697738) (lf 10000343173)) (node (lf 15235113123) (lf 83571339853848) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 981894675969933364) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121098281) (lf 7674566187574735667212) (lf 8121098281) (lf 8121098281))) (node (node (lf 385035) (lf 9060679720) (lf 385035) (lf 385035)) (node (lf 8633913991695749628042) (lf 981870486713958428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 8412616119798322495546) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 720660604922314774) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525703317) (lf 100063611633675) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557072917) (lf 900822184887795752) (lf 3557072917) (lf 3557072917)) (node (lf 999917878962176198) (lf 116556286525524) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3178785) (lf 7969741125347505913888) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 1035947767908483083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 7379535393577343860780) (lf 1597507) (lf 1597507)) (node (lf 6376071201) (lf 7453205256490795139080) (lf 6376071201) (lf 6376071201)) (node (lf 3391835) (lf 972878685991010346) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 85764591550471) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 8412634115505134338072) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 116556286296116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 7674755338759085572108) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433759) (lf 94565516541959) (lf 1433759) (lf 1433759)) (node (lf 96768634470540) (lf 954848890426392604) (lf 96768634470540) (lf 96768634470540)) (node (lf 941365585509941392) (lf 1026922977675739194) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563509310) (lf 936839987327189014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84022336846697872777953286) (lf 102263641997370) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974287311014) (lf 1053952271081603112) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 1026940569861783642) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 7674701306558673305632) (lf 3211569) (lf 3211569))) (node (node (lf 87971467575436) (lf 126451354222603) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369609411) (lf 8633995055385167888428) (lf 15369609411) (lf 15369609411)) (node (lf 15504007363) (lf 8191102041038283653128) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 7969849220534656024624) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 999907981276201030) (lf 286739)) (node (lf 999903581619609754) (lf 702645107438092312) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 56630687899719) (lf 981879284820557868) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 8191291192222633558024) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 1053928081825431563) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1035911484695953432) (lf 22542605918217) (lf 22542605918217)) (node (lf 182524299550794) (lf 128650377510964) (lf 182524299550794) (lf 182524299550794)) (node (lf 131407411994831) (lf 7969714097152671875092) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456905) (lf 119855827861556) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 918828887084204072) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1035937873511891016) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 936857579513495574) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 1053954470104891403) (lf 101715094446217) (lf 101715094446217)) (node (lf 434221) (lf 119854821228584) (lf 434221) (lf 434221)) (node (lf 1558297154224209946) (lf 126452293894246) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162439) (lf 7674737337554715590692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 8781623061066245931070) (lf 1335443)) (node (lf 3422855203) (lf 83570400231448) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 1026920777309929524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584145481) (lf 8191020978444014092300) (lf 7584145481) (lf 7584145481))) (node (node (lf 112710479126669) (lf 109960491499560) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 85770363011100) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 1026920778652483638) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7453376399873705295892) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 900819990092513334) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 126450682724392) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 8412679184486756958292) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 7969786158045244817434) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 116557293273172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 837764092583641132) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8523603999) (lf 101164196741128) (lf 8523603999) (lf 8523603999)) (node (lf 3244369) (lf 1071957877524906022) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 1026904286984699928) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 837753101628162072) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270279) (lf 109959216431156) (lf 14564270279) (lf 14564270279)) (node (lf 61030076801099) (lf 8781397853597086302220) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 837764098019508268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3020251173) (lf 85769960456220) (lf 3020251173) (lf 3020251173)) (node (lf 5436465229) (lf 900822188511789114) (lf 5436465229) (lf 5436465229)) (node (lf 8523800663) (lf 972862187813158934) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822122132367603810436) (lf 900822189384204346) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544503578662) (lf 981886979388424232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951430) (lf 981902374027870294) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195173) (lf 7674611234566125731872) (lf 3195173) (lf 3195173))) (node (node (lf 2214830107) (lf 119854821228555) (lf 2214830107) (lf 2214830107)) (node (lf 1663171) (lf 837764096744439852) (lf 1663171) (lf 1663171)) (node (lf 193520355442720) (lf 6125057697579801018376) (lf 193520355442720) (lf 193520355442720)) (node (lf 3318163) (lf 7969885246033140170794) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 774704907143184412) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628003282983) (lf 8412670144302153367576) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 117655261069364) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 8191327223218675843084) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 94567060668460) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 981870488190664732) (lf 3288719403) (lf 3288719403)) (node (lf 114912656949392) (lf 1053944575440011322) (lf 114912656949392) (lf 114912656949392)) (node (lf 3227907) (lf 855780690384781334) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 102262634921995) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1035940071326973992) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1053962167626055770) (lf 8120901705) (lf 8120901705)) (node (lf 3326257) (lf 7674737335355692335136) (lf 3326257) (lf 3326257))) (node (node (lf 2214846491) (lf 126453166309478) (lf 2214846491) (lf 2214846491)) (node (lf 13758963845) (lf 7896161321232462676012) (lf 13758963845) (lf 13758963845)) (node (lf 8634112179769926238370) (lf 7453277314084833198088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162479) (lf 7969885249331675054128) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 972891881070067792) (lf 1106053)) (node (lf 2214797329) (lf 702645112269930520) (lf 2214797329) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 1026915281094344748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 5682263784414951669772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 85769960259595) (lf 1400971) (lf 1400971)) (node (lf 2751782921) (lf 774704900767809564) (lf 2751782921) (lf 2751782921)) (node (lf 182524299550732) (lf 8456634420) (lf 182524299550732) (lf 182524299550732)) (node (lf 1076488969238724782) (lf 7969741118750436147220) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027202705) (lf 126452897726516) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1026915279751708712) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 109959619477576) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326221) (lf 972891874627551254) (lf 3326221) (lf 3326221))) (node (node (lf 119307817394313) (lf 112159515148364) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148527) (lf 125351842578472) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 8191327236412815376420) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 9060679691) (lf 8781587036667273412678) (lf 1089541)) (node (lf 11208532131) (lf 7895981166252251250712) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 900822184887795764) (lf 1646665) (lf 1646665)) (node (lf 6912811049) (lf 972854491231731724) (lf 6912811049) (lf 6912811049))) (node (node (lf 112711552835717) (lf 117656804573224) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082649251) (lf 8043555121041219354652) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 1035927978309894198) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 8781541973183208931348) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 981884783385329718) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 8456142888) (lf 3691405347) (lf 3691405347)) (node (lf 122610110882003) (lf 963886876543598676) (lf 122610110882003) (lf 122610110882003)) (node (lf 3490073) (lf 7969930273233320935450) (lf 3490073) (lf 3490073))) (node (node (lf 102814874558611) (lf 1053959969609433174) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819243169) (lf 1053936877918650412) (lf 12819243169) (lf 12819243169)) (node (lf 122610245099679) (lf 999873890375352328) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391829) (lf 7674755353052736733222) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 1053925884748972056) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 7896107267041817853976) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125705) (lf 112157702848564) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630363545429098538) (lf 7969786150348663422988) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 981879282806915083) (lf 1433745) (lf 1433745)) (node (lf 3288702989) (lf 8412553052910864777244) (lf 3288702989) (lf 3288702989)) (node (lf 62127843418185) (lf 954865383100809274) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 936836688792256534) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848893111279748) (lf 963872583899070522) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015777091751) (lf 102262098051112) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 1026938371241181270) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 7969786161343779700768) (lf 3260711) (lf 3260711))) (node (node (lf 1946329101) (lf 1053967664244621323) (lf 1946329101) (lf 1946329101)) (node (lf 14161600707) (lf 8043681230626878980140) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 7453223270889304653832) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 8781587021274110623786) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 837755301658050588) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 954846692342661144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 1053962166686400564) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856897071) (lf 936830091722407956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957261) (lf 94566456066059) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 1026906484464451612) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7896161336625625464904) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 1071953475719790614) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 981894678989979720) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276715) (lf 981901273039798312) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441764505) (lf 1035953266137808996) (lf 119311441764505) (lf 119311441764505)) (node (lf 3506485) (lf 7674755349754201849888) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 128650914381831) (lf 2080595991) (lf 2080595991)) (node (lf 15369674957) (lf 954857686519414828) (lf 15369674957) (lf 15369674957)) (node (lf 15369781412) (lf 891813890416492552) (lf 15369781412) (lf 15369781412)) (node (lf 3342703) (lf 7969903263730184568880) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 90117) (lf 3391859) (lf 8781623053369664536624) (lf 90117)) (node (lf 6375858207) (lf 8053981195) (lf 6375858207) (lf 6375858207)) (node (lf 954875284611940484) (lf 963864885774172204) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 6912794663) (lf 7305766411889671651336) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379382255801213173892) (lf 954848891969896476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 963853891194765336) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1053967664244621364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324303) (lf 7674539170375017906196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 102263909990452) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1053928082765594652) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 963880279473832008) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 122058139484182) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 109960491827272) (lf 48930482233365) (lf 48930482233365)) (node (lf 104466155454618) (lf 116556688949288) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311374549144) (lf 125352379547748) (lf 119311374549144) (lf 119311374549144)) (node (lf 3391803) (lf 8781623044573571514400) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3408255) (lf 7674737351848366751806) (lf 1138823)) (node (lf 10805813401) (lf 900803493189976088) (lf 10805813401) (lf 10805813401)) (node (lf 127007083520195) (lf 1053936878321745964) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 6493920523659648335884) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000833945388945089052676) (lf 3489988619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 954848888546983964) (lf 1400875) (lf 1400875)) (node (lf 114362968260748) (lf 918834387595395126) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584210993) (lf 7969786154746709934100) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 9060679732) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 102258474123304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118761551708308) (lf 1026932873280389196) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455))) (node (node (lf 972878685320454292) (lf 1035944471588290644) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 11732696719070832476190) (lf 126451891093544) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 120410617757850) (lf 5903624711100845686792) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342667) (lf 7453277330577507614758) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 83572212269080) (lf 8191291228506517274698) (lf 2483134469)) (node (lf 12013854883) (lf 1026904284635496472) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 918844280247222324) (lf 48933166964745) (lf 48933166964745)) (node (lf 8120999977) (lf 8781343810401557757964) (lf 8120999977) (lf 8120999977))) (node (node (lf 253969) (lf 7516520455) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 774704906270769180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 100064014827574) (lf 13893198023) (lf 13893198023)) (node (lf 135255098540210) (lf 8781587009179482718228) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108257235091) (lf 1053942377423388726) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 1035927976698888232) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 1026937271729553492) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293467) (lf 6494001599448057430048) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 117656804900950) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515681) (lf 819749697698054188) (lf 1515681) (lf 1515681)) (node (lf 122609909481630) (lf 6493974564656153624584) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359063) (lf 8781650069469870669862) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 83570936971275) (lf 581639) (lf 581639)) (node (lf 125355399856260) (lf 900803496411463704) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819656) (lf 1026937269984591924) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411765419) (lf 7453376395475658784780) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 1035922481355735084) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 981886980865081402) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438225983) (lf 101166210138134) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47830836371475) (lf 1035930177937129530) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 981894675969933352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 117656200872022) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244331) (lf 999900283084193824) (lf 3244331) (lf 3244331))) (node (node (lf 88521223348365) (lf 125352782102539) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295834819) (lf 7822338316140471222316) (lf 14295834819) (lf 14295834819)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 999900284157935664) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 999903583229689918) (lf 155659)) (node (lf 12819095707) (lf 9060728952) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964864132) (lf 8486484153190006341676) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 61029808136231) (lf 8191246156226359771144) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 1026906486276390940) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 1026904285441196056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 126451354222644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567638062) (lf 7305631310497920057364) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 116557292929076) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 819749693805658152) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1026930673720262728) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 972881979022753814) (lf 3293449) (lf 3293449))) (node (node (lf 88520954912905) (lf 963882479503720524) (lf 88520954912905) (lf 88520954912905)) (node (lf 483381) (lf 1026940568519524392) (lf 483381) (lf 483381)) (node (lf 50033349713947) (lf 1053968764695822438) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309887) (lf 828759099465662500) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 3539327) (lf 8191291221909447508030) (lf 1204363)) (node (lf 1335331) (lf 1026904284635398168) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 94566456623148) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040457) (lf 7453151215494289850380) (lf 6913040457) (lf 6913040457))) (node (node (lf 95117487743109) (lf 102263641554984) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884532267570048622602) (lf 1035913683047612444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 963870383869182006) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 972878684514615316) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 8456142859) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 117653515960360) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 1053954471044661324) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 8191075029336124031002) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 116557293224020) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 8053981224) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 7969660047360073564168) (lf 8523604059) (lf 8523604059)) (node (lf 3457357) (lf 936849888703545382) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 954846692946640920) (lf 8191327260602071187536) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 819738703118647320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416009) (lf 1026930672914726964) (lf 5436416009) (lf 5436416009)) (node (lf 7583899689) (lf 7969714092754625363980) (lf 7583899689) (lf 7583899689))) (node (node (lf 385055) (lf 9329115176) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1026906483658752028) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8633977048683239768122) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 101165404733462) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 100064618856502) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387137825643986964) (lf 918836583665713192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568621101266) (lf 116556689244244) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211553) (lf 8191102054232423186464) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 119855828041818) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 8412553061706957799468) (lf 5033746499) (lf 5033746499)) (node (lf 6376005665) (lf 7674566185375712411656) (lf 6376005665) (lf 6376005665)) (node (lf 3440987) (lf 7674701312056231444522) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 85771235426332) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 918817894384107544) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291179273090748661770) (lf 116556688949300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 7969903243938975268876) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 94567060602924) (lf 1695903) (lf 1695903)) (node (lf 95119165653132) (lf 954848890963263516) (lf 95119165653132) (lf 95119165653132)) (node (lf 941365585509941392) (lf 1026922978078392378) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884026638398) (lf 999890383049900054) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517438318590189256710) (lf 102262098051083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220161190) (lf 109958679560232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385241) (lf 1026940570264436826) (lf 5973385241) (lf 5973385241)) (node (lf 3244337) (lf 7969849211738563002400) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 126453166243942) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369674947) (lf 918828889500385324) (lf 15369674947) (lf 15369674947)) (node (lf 15504007331) (lf 8781397851398063046664) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 8191210149419573297200) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 1071965575314260038) (lf 548883)) (node (lf 1318945) (lf 7379400274593406222360) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 981879285223211052) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 8191327221019652587528) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 85769423388683) (lf 614411) (lf 614411)) (node (lf 2751782949) (lf 1053925883742339096) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104460) (lf 128650914381876) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994799) (lf 8191075026037589147668) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940553) (lf 119856096297012) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 954857684640038952) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 1053952272021405768) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 972886377069330454) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 112157702848523) (lf 119307280490633) (lf 119307280490633)) (node (lf 434205) (lf 119855223881768) (lf 434205) (lf 434205)) (node (lf 1558295504352788506) (lf 128650914431082) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211591) (lf 8191246171619522560036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 117656804573195) (lf 7969903275824812474438) (lf 1597587)) (node (lf 2886000675) (lf 83570937102360) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 100063074762804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584145449) (lf 8781316788803793485836) (lf 7584145449) (lf 7584145449))) (node (node (lf 112711552868493) (lf 116553870016519) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 774704901304713244) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1026920779055136822) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7674737328758622568468) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 918834388602028086) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 128649974415400) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 8486466160781729382484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 999900282681540634) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 981902375571374166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819308721) (lf 900814488306352172) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 891787497707847688) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293521) (lf 7453376409769309945894) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1155205) (lf 1026904287253135384) (lf 1155205) (lf 1155205)) (node (lf 55528894308389) (lf 837753102030815256) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 109959619084340) (lf 13490512009) (lf 13490512009)) (node (lf 61030076604459) (lf 7969759128750899150860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 918828887084204043) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 819740901605031964) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 918836586081779770) (lf 5436465225) (lf 5436465225)) (node (lf 8523800631) (lf 101165807435798) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848893111279762) (lf 918836583665713163) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437512784544503578646) (lf 1026922976333217832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 981902374564741206) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 7969759139746015428640) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 119856096542810) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 193520355377184) (lf 6493992579054663139336) (lf 193520355377184) (lf 193520355377184)) (node (lf 3375457) (lf 7674755355251759988778) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 85770967089180) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 8486457120597125791768) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 117655797940276) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929895) (lf 720657306387398676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 94566053412875) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 981870488727535644) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 102262635364410) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 936845484885409814) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 102263910498362) (lf 1253401) (lf 1253401)) (node (lf 4228341787) (lf 112157702848552) (lf 4228341787) (lf 4228341787)) (node (lf 5973286937) (lf 119854821408858) (lf 5973286937) (lf 5973286937)) (node (lf 3375413) (lf 7969885240535582031904) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 126452897923174) (lf 2214846487) (lf 2214846487)) (node (lf 15369674953) (lf 8043735273822407524396) (lf 15369674953) (lf 15369674953)) (node (lf 1876069) (lf 7674638242969750470664) (lf 1876069) (lf 1876069)) (node (lf 3244399) (lf 8191246178216592326704) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 999913478834339920) (lf 1138821)) (node (lf 10625473221738958618640) (lf 702645112806801432) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217821732469624815622) (lf 1026915281496997932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846534) (lf 5903624713299868942348) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1663115) (lf 85771236081692) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 85765396955164) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432139) (lf 8456699956) (lf 14027432139) (lf 14027432139)) (node (lf 131407344681134) (lf 8191102047635353419796) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7674638256168252833928) (lf 126450682724363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941189365801) (lf 1035922479140667432) (lf 26941189365801) (lf 26941189365801)) (node (lf 186922882998292) (lf 7896161338824648720460) (lf 186922882998292) (lf 186922882998292)) (node (lf 3162383) (lf 1071971067906097174) (lf 3162383) (lf 3162383))) (node (node (lf 119309428072601) (lf 112158642372619) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823216705591) (lf 125352379449384) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 5903588682303826657288) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 8781650068370359042084) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 702645113813434392) (lf 8191327255104513048646) (lf 872488965)) (node (lf 11476967587) (lf 8043555118842196099096) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 981886979388424244) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121098341) (lf 6272586616372495335436) (lf 8121098341) (lf 8121098341))) (node (node (lf 112711552966797) (lf 125351036780555) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361715875) (lf 8412490002516081475612) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 1053942376416755766) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 7674755343157132083220) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 1026920779659116598) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 900819985864507432) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 8412697198885266473044) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162395) (lf 8191327230915257237530) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 117656804786262) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564849) (lf 94565516607532) (lf 1564849) (lf 1564849)) (node (lf 122610177982670) (lf 7305604282303086018568) (lf 122610177982670) (lf 122610177982670)) (node (lf 3424597) (lf 8781559997477323096102) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1053925885017407512) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 8043681219631762702360) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335817) (lf 112158239719476) (lf 14564335817) (lf 14564335817)) (node (lf 1630363545428901930) (lf 8781442889593360089100) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 981879286095626284) (lf 1695889) (lf 1695889)) (node (lf 3020201997) (lf 837755300114546716) (lf 3020201997) (lf 3020201997)) (node (lf 7583965261) (lf 954865383637680186) (lf 7583965261) (lf 7583965261)) (node (lf 16577781943) (lf 972865486348091414) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830433718291) (lf 963872584167505978) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669479) (lf 102262634922024) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 1035945569556414550) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 8781442900588476366880) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 125351842578443) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 8633977040986658373676) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 6494001586253917896712) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 8781623050071129653290) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869319544422404) (lf 837755296490422283) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 8043744270026546003992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439491) (lf 119854284357684) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574799) (lf 972858889278242836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 100064618266676) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 1026906485001322524) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 954873079682203720) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 108863999754262) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 1026930675263766600) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 1026937269984591912) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441666201) (lf 1035953266674679908) (lf 119311441666201) (lf 119311441666201)) (node (lf 3522869) (lf 7969903254934091546656) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 128651921129578) (lf 4228112411) (lf 4228112411)) (node (lf 14295867525) (lf 954857687056285740) (lf 14295867525) (lf 14295867525)) (node (lf 1892455) (lf 936849886690279432) (lf 1892455) (lf 1892455)) (node (lf 3375473) (lf 8781560002974881234992) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 891817192172601406) (lf 155653)) (node (lf 10805829787) (lf 9329115248) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878649868420) (lf 963864886311043116) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 61029808365639) (lf 7969849198544423469064) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 900799099506311300) (lf 963856091224653852) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 963853891597418520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 125351842578484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324271) (lf 7969687075554907602964) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436219409) (lf 109960223064116) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 85769960947740) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 981894677446475848) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 130854232637462) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 109960223457352) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466155389082) (lf 981902372551442472) (lf 104466155389082) (lf 104466155389082)) (node (lf 119311240331416) (lf 125352782200932) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162431) (lf 6494001601647080685604) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1204359) (lf 3441023) (lf 7674755366246876266558) (lf 1204359)) (node (lf 10805813393) (lf 918817891967893528) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 1053936878858616876) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 828743704692031500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 9328558120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58826892337187) (lf 963856087935942684) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695823) (lf 954863184614424630) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 855785094202769428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 8053489675) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 109955995041832) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 1026932873683042380) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 7453205266386399789082) (lf 3326223) (lf 3326223))) (node (node (lf 972878684850651272) (lf 1035944469373550603) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11732696719070564040734) (lf 126452293746728) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999919527894007962) (lf 828743704423596040) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375437) (lf 855785095410728998) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 819738704125280280) (lf 8781587038866296668234) (lf 2483200005)) (node (lf 15235080355) (lf 83570400329752) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 954873077803057204) (lf 4899528713) (lf 4899528713)) (node (lf 6778593321) (lf 7305631306099873546252) (lf 6778593321) (lf 6778593321))) (node (node (lf 385041) (lf 7516520459) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 837755296490618908) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 7527172404258653405242) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 8191327227616722354196) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 100064618741814) (lf 117108525670547) (lf 117108525670547)) (node (lf 837769598262853778) (lf 100063074762792) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804653068487) (lf 1035944470044786772) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326235) (lf 828753601639006240) (lf 3326235) (lf 3326235))) (node (node (lf 8043492070650799079562) (lf 117656200593419) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1450145) (lf 819749698234925100) (lf 1450145) (lf 1450145)) (node (lf 1004422578034032798) (lf 828750301493461000) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408215) (lf 7305703380186586021930) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122439) (lf 83572212826136) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 900803496814116888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1053958868151468084) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 7674737324360576057356) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 1053936879865249836) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 918820093944234012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724066449) (lf 981886981401952314) (lf 114912724066449) (lf 114912724066449)) (node (lf 1720444884563640414) (lf 855775192826560534) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832446984211) (lf 1035930175722176523) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107989974287311026) (lf 1026930672914726952) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526426882073) (lf 8634103167064992415834) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309867) (lf 1071957877122252832) (lf 3309867) (lf 3309867))) (node (node (lf 720662262378037388) (lf 125353654730852) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369576643) (lf 7896125292435443646508) (lf 15369576643) (lf 15369576643)) (node (lf 15369789603) (lf 7674593206973476683784) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 7305766433879904206896) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 936857586492899398) (lf 286731)) (node (lf 14966579355) (lf 8456699915) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 8634058105779951190060) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7674755336560062316552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 1035913685262712860) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 1026904285978066968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 126451891093556) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 7453205263087864905748) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 117656804573236) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 837764092583575592) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1026930674257133640) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 999903577189629974) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349909) (lf 1026932871938015243) (lf 101715631349909) (lf 101715631349909)) (node (lf 483373) (lf 1035947767908483112) (lf 483373) (lf 483373)) (node (lf 1558297154224275530) (lf 126451891175526) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 83571943604235) (lf 8781587032269226901566) (lf 1335435)) (node (lf 2617548835) (lf 1035911484024356888) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 94566456688684) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913040425) (lf 7674512144379207122956) (lf 6913040425) (lf 6913040425))) (node (node (lf 112709673787525) (lf 102263909990440) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 85769423487004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 963870384271835190) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 7674701299961603538964) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 837769595309211702) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 119852807651368) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 112158240014412) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 828753601236353050) (lf 3162391) (lf 3162391))) (node (node (lf 50031738740763) (lf 116556286296075) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 8456634408) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 8191020976244990836744) (lf 8523604055) (lf 8523604055)) (node (lf 3490125) (lf 972878685722574886) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122437) (lf 963853892201398296) (lf 8781623070961850581072) (lf 1122437)) (node (lf 1351717) (lf 7822257240352062128152) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 1053952271081603124) (lf 5973286921) (lf 5973286921)) (node (lf 8120770601) (lf 828753600296828940) (lf 8120770601) (lf 8120770601))) (node (node (lf 647199) (lf 9060728872) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 1053928081825628188) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 900822187572265018) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 855768595756695574) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 100064014286859) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 954865381221548072) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 8412697199984778100822) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244321) (lf 8781397864592202580000) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 119854284357643) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644359235) (lf 8633913990591875072044) (lf 6644359235) (lf 6644359235)) (node (lf 5973352481) (lf 7969714090555602108424) (lf 5973352481) (lf 5973352481)) (node (lf 3473755) (lf 7969849217236121141290) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541666164741) (lf 774704906874748956) (lf 22541666164741) (lf 22541666164741)) (node (lf 56627600613411) (lf 918817894920978456) (lf 56627600613411) (lf 56627600613411)) (node (lf 99740291233317385855918090) (lf 981902372551442484) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 7969930265536739541004) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 94565516541963) (lf 1695919) (lf 1695919)) (node (lf 96768634421388) (lf 963856089681149980) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912791199888) (lf 1035930176393625658) (lf 114912791199888) (lf 114912791199888)) (node (lf 3187075) (lf 936842186350477334) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546404981246148614) (lf 102263910432826) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 109959216431144) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865737) (lf 1035947768579670106) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260721) (lf 8191210140623480274976) (lf 3260721) (lf 3260721))) (node (node (lf 87971467526284) (lf 126452897874022) (lf 87971467526284) (lf 87971467526284)) (node (lf 14295867593) (lf 918828890037256236) (lf 14295867593) (lf 14295867593)) (node (lf 15772442819) (lf 828759097586614280) (lf 15772442819) (lf 15772442819)) (node (lf 3457387) (lf 8781505959779352690736) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 936859785516154954) (lf 548899)) (node (lf 2214846489) (lf 7822122132363240767512) (lf 2214846489) (lf 2214846489)) (node (lf 56630687948871) (lf 8634103141776224976940) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941351) (lf 8781650052977196253192) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 85771236016156) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 83570937692184) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 128651317035060) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407344877774) (lf 828753600833699860) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11879587985) (lf 125353386082356) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 963864884028997672) (lf 16040452263) (lf 16040452263)) (node (lf 186922882998354) (lf 109959216758856) (lf 186922882998354) (lf 186922882998354)) (node (lf 3260685) (lf 999907975236206614) (lf 3260685) (lf 3260685))) (node (node (lf 119309428007061) (lf 112159246712908) (lf 119309428007061) (lf 119309428007061)) (node (lf 368669) (lf 1035953265466703912) (lf 368669) (lf 368669)) (node (lf 122610245066955) (lf 128651317149802) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227975) (lf 7674755351953225105444) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 126452897726475) (lf 8781560015069509140550) (lf 1597603)) (node (lf 3422871587) (lf 83571339755544) (lf 3422871587) (lf 3422871587)) (node (lf 8486466157489772093574) (lf 100063611633716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121016393) (lf 101164465176588) (lf 8121016393) (lf 8121016393))) (node (node (lf 95118293049477) (lf 116557292929064) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 6862963500321660567580) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 1035927977370370102) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 7969885233938512265236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 954863185621057590) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 7516618792) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 8634040113371674230868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 7674737332057157451802) (lf 3293463) (lf 3293463))) (node (node (lf 102815008792731) (lf 1035945571099918422) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308705) (lf 981879282806980652) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451407) (lf 936823494652641288) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342673) (lf 7674737338654227218470) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 1035911486239457304) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 7527172385566955733016) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013063) (lf 954875276826345524) (lf 119311039013063) (lf 119311039013063)) (node (lf 58830516477995) (lf 8191120057635816423436) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 963864887317676076) (lf 1187975) (lf 1187975)) (node (lf 3020251149) (lf 819740902141902876) (lf 3020251149) (lf 3020251149)) (node (lf 7583965263) (lf 918836586618650682) (lf 7583965263) (lf 7583965263)) (node (lf 7986798647) (lf 855771894291628054) (lf 7986798647) (lf 7986798647))) (node (node (lf 954846693886673028) (lf 954865384644313146) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512780695877238806) (lf 1035930175722176552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401685) (lf 1026938370301657174) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 7305703374689027883040) (lf 3211559) (lf 3211559))) (node (node (lf 1946378253) (lf 119855828156506) (lf 1946378253) (lf 1946378253)) (node (lf 1859779) (lf 7822320301741961707564) (lf 1859779) (lf 1859779)) (node (lf 193519952724000) (lf 828752500516749320) (lf 193519952724000) (lf 193519952724000)) (node (lf 3408225) (lf 7969903260431649685546) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 85771235524636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 954846691403137048) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 117656200593460) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574827) (lf 101165002047508) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731789) (lf 94567329103916) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8486529180390187106332) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 102263038083130) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 972874282441244694) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 102263642112058) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 112158239719464) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 119855224062042) (lf 8120901657) (lf 8120901657)) (node (lf 3391797) (lf 8191246169420499304480) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 126452293746699) (lf 4228128799) (lf 4228128799)) (node (lf 14295834757) (lf 8412670155297269645356) (lf 14295834757) (lf 14295834757)) (node (lf 195719848542244) (lf 7969786148149640167432) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 8781541988576371720240) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 999917876880851032) (lf 1204357)) (node (lf 10805829789) (lf 774702701744554008) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 1035922479812231212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 6051198665889813790732) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 85770967695388) (lf 1155085) (lf 1155085)) (node (lf 3288670245) (lf 819740897712603164) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 837769594302578742) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 7674611227969055965204) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 9060614196) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 94565516541992) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564368595) (lf 954875279242330188) (lf 14564368595) (lf 14564368595)) (node (lf 3211535) (lf 999917870841004054) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007049) (lf 963886877550231636) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705567) (lf 125352782102568) (lf 69823216705567) (lf 69823216705567)) (node (lf 122060489244874) (lf 7305541231908302716936) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162443) (lf 828755801064947750) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 83571943735320) (lf 8781623065464292442182) (lf 1409359877)) (node (lf 12013838499) (lf 8412490000317058220056) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 1026922976333217844) (lf 5436416071) (lf 5436416071)) (node (lf 7584129097) (lf 7305604284502109274124) (lf 7584129097) (lf 7584129097))) (node (node (lf 6346382602072256233604) (lf 125353654517800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 8633850931400998748188) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 1053942376819408950) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 7969903248337021779988) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 1026920777309929483) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 981901275053113428) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195163) (lf 6125057710773940551712) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 117655261069323) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 94566053478444) (lf 1564833) (lf 1564833)) (node (lf 1004422578034032798) (lf 7674539163777948139528) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473749) (lf 7969930279830390702118) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 83571944325144) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 8412616101106624823320) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399305) (lf 112158642372660) (lf 14027399305) (lf 14027399305)) (node (lf 1630361895557480490) (lf 936849886958714892) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 1026915282100977708) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 837755300651417628) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965257) (lf 8412679170193105797178) (lf 7583965257) (lf 7583965257)) (node (lf 16577650871) (lf 999887084514967574) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650343447) (lf 981886982408585274) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 102263037575208) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 1035945570093285462) (lf 5973401673) (lf 5973401673)) (node (lf 3326247) (lf 891813892027105312) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397525) (lf 125353654616164) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 900814490990870572) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 828753600028393480) (lf 7181459491) (lf 7181459491)) (node (lf 3375461) (lf 855785096081817648) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869320014209030) (lf 837755301926486044) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120685952419553286) (lf 8412679151501408124952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509461699) (lf 119854821228596) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574767) (lf 999880487445118996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473609) (lf 100059182432267) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1026906485403975708) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 954873080219074632) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 111063023042582) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 1035937874518523976) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 1035944469373550632) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311307448473) (lf 1035953267077333092) (lf 119311307448473) (lf 119311307448473)) (node (lf 3359031) (lf 7969930276531855818784) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 128650914381835) (lf 6375596059) (lf 6375596059)) (node (lf 15369609349) (lf 954857687458938924) (lf 15369609349) (lf 15369609349)) (node (lf 6913024071) (lf 972878683709308936) (lf 6913024071) (lf 6913024071)) (node (lf 3457393) (lf 7969930285327948841008) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 936853188446388286) (lf 286725)) (node (lf 12819112095) (lf 8456634379) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276696379524) (lf 963864886713696300) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 56631493189671) (lf 7674737322161552801800) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 900803497552822404) (lf 1026906486007955484) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1035923583015338118) (lf 981868289704280088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456714) (lf 125352379449396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110621361578709332567834702) (lf 6125039689778361270292) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9731940489) (lf 109955995041803) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 85770363666460) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 981894677983346760) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 891817184522125334) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 109960491892808) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816283967642) (lf 1026938369496236072) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 125352782266468) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 828753601907441700) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3473791) (lf 7969903271426765963326) (lf 1335431)) (node (lf 10805780625) (lf 954846689523728408) (lf 10805780625) (lf 10805780625)) (node (lf 127007486189767) (lf 1053936879261270060) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584145509) (lf 7010429357724455305228) (lf 7584145509) (lf 7584145509))) (node (node (lf 81000834017453136196747268) (lf 100064618266664) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 981870486713860124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 8412679167994082541622) (lf 5436465227) (lf 5436465227)) (node (lf 7583965233) (lf 891813891221798932) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013707411) (lf 9329115188) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 112155286732840) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775721031) (lf 1035940071998275660) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 7674566195271317061658) (lf 3178773) (lf 3178773))) (node (node (lf 972878685320454280) (lf 116557293158484) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325111) (lf 128650377510952) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 891813892429758502) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 837753102634795032) (lf 8191327257303536304202) (lf 9463472261)) (node (lf 12013887651) (lf 83570937200664) (lf 12013887651) (lf 12013887651)) (node (lf 5973352521) (lf 963880277192015924) (lf 5973352521) (lf 5973352521)) (node (lf 8121098313) (lf 7453205258689818394636) (lf 8121098313) (lf 8121098313))) (node (node (lf 647185) (lf 9329049640) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 900805692213329948) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 8043681238323460374586) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 8781623037976501747732) (lf 8523817079) (lf 8523817079))) (node (node (lf 86321931657349) (lf 100064618807350) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187605) (lf 100063611633704) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571270) (lf 1053958869091172436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391773) (lf 7305658338692754096160) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539944263818) (lf 1035947770123173978) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104465954111648) (lf 819749698637578284) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376071249) (lf 7305631303900850290696) (lf 6376071249) (lf 6376071249)) (node (lf 3359067) (lf 8781442906086034505770) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 83571944439832) (lf 1368199) (lf 1368199)) (node (lf 125355869642884) (lf 7896125281440327368728) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 116555749425204) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 8781541968785162420236) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 1053936877918584843) (lf 1695879) (lf 1695879)) (node (lf 96768634470564) (lf 8412670146501176623132) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912791199944) (lf 1026922977138868282) (lf 114912791199944) (lf 114912791199944)) (node (lf 1720444884563640382) (lf 909818389160312854) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47832447049751) (lf 1035930178205564986) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107986675685277862) (lf 1035937872303685672) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973385289) (lf 1026940569324912730) (lf 5973385289) (lf 5973385289)) (node (lf 3178801) (lf 7305766425083811184672) (lf 3178801) (lf 3178801))) (node (node (lf 87971467575444) (lf 1053968763756265483) (lf 87971467575444) (lf 87971467575444)) (node (lf 14295867587) (lf 8043699245025388494892) (lf 14295867587) (lf 14295867587)) (node (lf 15772475619) (lf 7969741112153366380552) (lf 15772475619) (lf 15772475619)) (node (lf 3359083) (lf 7674701315354766327856) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 972886383511928902) (lf 548875)) (node (lf 14966841503) (lf 9329164408) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 981879284283686956) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 7969930263337716285448) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 1035913683047514123) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 1026904286380720152) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 126452293746740) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361574202983892762670) (lf 7674566191972782178324) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715081) (lf 117657073008692) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 900814488306286632) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 1035937872975020104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178765) (lf 1071961172301299734) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394325) (lf 1035940071326973963) (lf 119307817394325) (lf 119307817394325)) (node (lf 483357) (lf 119854284357672) (lf 483357) (lf 483357)) (node (lf 1558297154224275482) (lf 126452293828710) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 7453277329477995986980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 9060024331) (lf 8191327250706466537534) (lf 1597579)) (node (lf 2885984291) (lf 1053925882802274328) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 963870381587218484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121098343) (lf 7969660049559096819724) (lf 8121098343) (lf 8121098343))) (node (node (lf 95118293082253) (lf 109960223064104) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 85769960357916) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1026920778115612726) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 7969849205141493235732) (lf 811091) (lf 811091))) (node (node (lf 945853788618653843) (lf 837769595577647158) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1466419) (lf 125351036878888) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 112158642733132) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 8191102050933888303130) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 116557561659476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 8456699944) (lf 105015911309471) (lf 105015911309471)) (node (lf 8523604047) (lf 720650709317632008) (lf 8523604047) (lf 8523604047)) (node (lf 3178833) (lf 999900283486847014) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 981868290710913048) (lf 8781650092559614853200) (lf 10000375941)) (node (lf 29140078370853) (lf 837753101091291160) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 109958679560244) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 7969741114352389636108) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 94567328546860) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 85769423585308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 900822188109135930) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 936833390257324054) (lf 8523800679) (lf 8523800679))) (node (node (lf 702645114753925252) (lf 900822189115768890) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638307581975) (lf 963872580610506792) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101254) (lf 8486484176279750525014) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3277089) (lf 7305676353091263610912) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 119855828107354) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630403) (lf 837764096207568940) (lf 1630403) (lf 1630403)) (node (lf 193520355442768) (lf 8191075019440519381000) (lf 193520355442768) (lf 193520355442768)) (node (lf 3490139) (lf 7674737340853250474026) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209157) (lf 774704900767711243) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239724216359) (lf 7896161310237346398232) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 1026938369496236084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 8781587004781436207116) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 94567329038380) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 963856090218020892) (lf 1433647) (lf 1433647)) (node (lf 114912791167120) (lf 1035930176930496570) (lf 114912791167120) (lf 114912791167120)) (node (lf 3195139) (lf 101166881308694) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279848181766) (lf 102263642062906) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416630936) (lf 1026932871938015272) (lf 12416630936) (lf 12416630936)) (node (lf 66526426865689) (lf 1035947769116541018) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 7453376406470775062560) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 126451891093515) (lf 1302559) (lf 1302559)) (node (lf 15369609417) (lf 918828890439909420) (lf 15369609417) (lf 15369609417)) (node (lf 15772442787) (lf 7305703361494888349704) (lf 15772442787) (lf 15772442787)) (node (lf 3506539) (lf 7674737344151785357360) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 972888582535184458) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 7895909108658213191704) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 1026915280557473836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 666609712141336588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 85770967646236) (lf 1269899) (lf 1269899)) (node (lf 3288670247) (lf 83571340410904) (lf 3288670247) (lf 3288670247)) (node (lf 182524098199564) (lf 8053981236) (lf 182524098199564) (lf 182524098199564)) (node (lf 131407344877742) (lf 7010510426915794632724) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027071633) (lf 125351036878859) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 981879282806915112) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 109959619412040) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293453) (lf 972888576092618774) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349897) (lf 112158239719435) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 1053967664244621352) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 8456700016) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 8191291207615796346916) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 9060614155) (lf 7969930297422576746566) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 7379472332187444281368) (lf 6644097059) (lf 6644097059)) (node (lf 8486466157489704943750) (lf 100064014286900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016361) (lf 936825693675896844) (lf 8121016361) (lf 8121016361))) (node (node (lf 112710479093893) (lf 116553870016523) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 7379472334386467536924) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 1035927977907241014) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8191246162823429537812) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 963870384875814966) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 8053489704) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 963886876006727764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326231) (lf 7674755346455666966554) (lf 3326231) (lf 3326231))) (node (node (lf 120407194837147) (lf 1035945568885194763) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 1026915279751774252) (lf 1564857) (lf 1564857)) (node (lf 122610245099727) (lf 972852292208476168) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375445) (lf 8191246172719034187814) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 1035911484024225803) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 7822320290746845429784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455614601) (lf 1053954470104891444) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545429098570) (lf 7305703363693911605260) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 981879285827190828) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8043618171436002656284) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 7896161328929044070458) (lf 5436448841) (lf 5436448841)) (node (lf 7986667575) (lf 891800691847462934) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 954865384912748602) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1053944574500093992) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 1026938370838528086) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 7674638256163890004000) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 1035953265466703883) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 7896107278036934131756) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 7969930282029413957674) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 819740903148535836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 954846691940007960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 1026940568519524404) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574823) (lf 891794094777614356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 94567060717612) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8634103132980131954716) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 918844283200045128) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 999895880608120854) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 963880280480464968) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834533905444192282) (lf 963886874261880872) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 119311441764553) (lf 119855224127578) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473717) (lf 8781541979780278698016) (lf 3473717) (lf 3473717))) (node (node (lf 6375612447) (lf 128650377510923) (lf 6375612447) (lf 6375612447)) (node (lf 15369576581) (lf 8634031084182186917932) (lf 15369576581) (lf 15369576581)) (node (lf 15369789605) (lf 855785093397463048) (lf 15369789605) (lf 15369789605)) (node (lf 3309935) (lf 7674755358550294872112) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1071975470918910040) (lf 1335429)) (node (lf 10805829785) (lf 83566373699608) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768159698950) (lf 1035922480349102124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 6124985642184786214924) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217805837) (lf 85770362912779) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751766537) (lf 837755296490520604) (lf 2751766537) (lf 2751766537)) (node (lf 13758980237) (lf 900819988549009462) (lf 13758980237) (lf 13758980237)) (node (lf 1076488969238724782) (lf 7305703368091958116372) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 7516618763) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 94566053412904) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916693) (lf 963882478497087564) (lf 14295916693) (lf 14295916693)) (node (lf 3244303) (lf 1071975465952673814) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635262088) (lf 981901276059746388) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823216672815) (lf 1053968763756265512) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489244826) (lf 7674476113383164837896) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195211) (lf 828759099599880230) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 774702708119928856) (lf 8781650087062056714310) (lf 2483101701)) (node (lf 15235063971) (lf 774702706844860440) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 102262098051124) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584129065) (lf 7674539165976971395084) (lf 7584129065) (lf 7584129065))) (node (node (lf 7526974222789667537028) (lf 126450682626059) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167022243) (lf 774704905331245084) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 100063612108854) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 8191264177221939052564) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 1035927978913873974) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 963870381587218472) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 1026937270790029396) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244315) (lf 6493992592248802672672) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 117656804851798) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416589985) (lf 7527091331768779194412) (lf 12416589985) (lf 12416589985)) (node (lf 122610177982622) (lf 6051252706886319079432) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490133) (lf 8781587019075087368230) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 83570400100363) (lf 188423) (lf 188423)) (node (lf 125355869642914) (lf 8633977029991542095896) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270217) (lf 963886874261880884) (lf 14564270217) (lf 14564270217)) (node (lf 131407411962059) (lf 972878683977744396) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433739) (lf 1026915279751708683) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 900805694897848348) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416017) (lf 963872582355566650) (lf 5436416017) (lf 5436416017)) (node (lf 135805122822326) (lf 936838887815544854) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830836387863) (lf 1026922978682372154) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 954873077803057192) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 1053959968602800214) (lf 8120901719) (lf 8120901719)) (node (lf 3162411) (lf 936849888300892192) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 125353386246244) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 900814491527741484) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 891813893100847152) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187435657) (lf 900805696441352220) (lf 110511187435657) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 8486466127796380549144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 119855223881780) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324327) (lf 5903651739295679725588) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 102263641554996) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1035913683719208988) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 8634040106774604464200) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 114361557975062) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 1035937872303685643) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 116555749425192) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311374647496) (lf 1053967664647323748) (lf 119311374647496) (lf 119311374647496)) (node (lf 3408183) (lf 8781587015776552484896) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 128652189565034) (lf 4228112407) (lf 4228112407)) (node (lf 15369674885) (lf 8043744281021662281772) (lf 15369674885) (lf 15369674885)) (node (lf 7449927751) (lf 999900281473581064) (lf 7449927751) (lf 7449927751)) (node (lf 3482023) (lf 8781587024572645507120) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p39962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34438d88190e0601e40039194a25b0344896816a8f2b034438d871f10322024381879500ee002420b448b8136122a8dbcba1174e19fc5d651b580ce0c1c07751b183f6023c8d851b3869e1d6a8d8c123235f0d3c8a751ad807602923b1c7070ec5466e07e84af233546a6253805d079646a28d5c05d235310fc20c51a5a34a03428d3c7af09c1469638f870700f11c9639280d0a34701740bd816aa343194c237519f869a0a128cec7070f61466e15084450de7017437951998dee10728b7c17b22dd465e38d80d0a32b099c13c4803903a200c35a519380ba0a4401f8074a3230dd41d0518f8e0e1daa8c6c17b01f60a54179875aa22f07bc8c6475b80ba44d43e8875b04ee00440039116a26b01743858735226944ae895827ca31b1b8c1d247898fea1e228c5d12f0e7d446600b80d122321bba3b2c7d10ec946160fd808f23094626131918784760ba23cdc78d0f3546161d081af0f161f443a146f98df203428c1c05105c2460611d825c8e3b1c74068517fa2a6086a890c239224145f61c58ce6a2f7017407980a100ee45e63838712a2ef048c0b442a786ea0a9a8bac4f90b52163a3fec0670ff945ce27b8514a2e302441534783903a1e0a8b7c05d01f607cc10d816922db44bc3a6516b8f6a1e3438c47178eca1f4438b5147812a042c1719146a2d3088c0f35167860e0a128b2c7c90b1d43e627b856f21f11bf637e87be8ffb0c1c3fe50ab90461f2640e87c889e3174427886e0901f204440747238e4603423dcc81d0f711d7e3af90ab063d458e36885ad0dd1458610583b0a2030424880481f9042207c878515f898203ba8aec4cd0b81456e11c825c956b0e2c55a515990321d7a8abc2330c1609fa8aac8090ead454e3a6870790121c1a8a5c061052a452a8a8c17b0435453e02f80d1225a05c28a6c7610ed20c82853c049214d452e01e80748e23206c3885149a20a0c82888c6b522221f728a3c051017944ee40d8760a25744ac3ab512780c244ea3a9c1f1039e034405186f98e36206438746f78f36034437c87248ddb1d4c3ad86ed0dee1c0c3cc9126a28b1c7c06846f381a21c6c38f86ed0de61c0c3ca9127a24e01e28a1c0d108321c7c8a0c8090f2944fe3ad87d10f3144f626285c4a27708cc13c5139879614bc20f5137824644a289ac075000a05a23b4c81b0ed144ce04d84bb01dd44c689680d0a25344a4068512f90121cc2896c7312257202438f51298e42428c0b4476f8dee1dba893c0090831440604a81e322011cb640c872ca24b017c01f80fb02f6448e03a910381a2440c38151218626019c1ac82848e831fd43a05113a2261d4a88fc1f902d144761898366a23720643a9408180ca020239ec81b0e791e4640c8790a233206c38e41c7812e071a399c7330fea1d6288bc16900ea4456396911390321c0a394c81b0e5144464108800a21f0404883509d81364272886c6f70eb5442e41187e9903a1fa2133c75b01a21bdc391425f84be007c1335109846609da883c31f220b03443b3910390321c6a880c04f017943fe06b80d9076143f603383130ffb08e4142408780ca021a37dc6fb0ff941e6010803504b91e0602690788393025c0e446ff8dfe1e0287dc243048a1b0a87cc51721ef1efc37086fd8dfa205287ad0e70e031c0440f50f3842e1742878c6c70dd11dd640e87748e031c0440586e0a1df19d482650ed8d8e1b82875c23f006d43a63dd8516a1cf1b4c374477d90421df2872c5cf21c71ee440e87d4a1c3088486fc14903cd437627c858ea1b713f42bc90d98292148a86bc4f70a2d43560b08352900b201435a47bb90221eea39cc6fd0e71434e3db87c790421f1a868c6b50f96204440247c390421f0a867c383070a0d0416150cd806200cc2f850cb84920c4416150c9844a02c40f450c78dae1584862c1610a69430e18782c0a1830c3416147fb903e20843fd50bf8b9e13c640788110fad139e27380db09e142f627a8514a17700740198402a17308f411d8386a16f0e0c1c3809904760c3c16150b580ca0444040508187ae4202859c09b09860f5c24550b199da18dc5ac4447888e383c21e8e08888f111c2208e06a15f0c84856c753215720643b3478590321e12854c06908621b6421750a780ca043c0c58082800300240028001095210ec295841702d642963cb90a38fea1cca850c0e101ce00da11fc23d047e1b0a2a4c6d90a9201a42618430a13f01a4261842ea13b1314245509b899a03ba84cc1290a1d425e35b86bd0a9542567628e7d0a563ada849c2090b7942460198156a11f16ac2e9508d821e01940cb8080a117043c032819908be020a844c18f0b09421e25f84eea10b01940888084a1070c2c34e50818136130c241454f8a9e1ae42a4507f897e13bc06b85c0a0fb0824114507b8a96152436c85bea0e7026c1e890728b7f12f4034844f079e10c22ddc5bf01d616ea83cc06502261174042507780ca12f422b8430a0eb0194089845d010541ce24d84bb090541c625e8457085d41be22b84eea0db1b342ba86e0a0d70904160506988ce196a3efc81d0fbd419e02b81eca0cb119c2c950638c2e414a830c6e71016417e410881ea0bb1b2c2b286e0a0b704b40e250598d7a1ae4310861b062a0a1269bc55f0ad234da82bc6cd0dc141562808503006d414e120830d051941462d484f90b19) (ReplayFast.packedGroup 6 0x3413c528d812612cc3ed528b812a04240775289803a0972943d0c901de02540f45285879e1144217522b843648ac050528380a602fa940c05504c53c360fc81fd03f63c327f5c7110f253bc610182011de13bde7f581ff1ded49fe1e5844524fb106493dd1c700f149e610481170e6149de02f852f102242940b852758082017c07a9271100e49ce396870ea4e3075c050526f85ea0e82936c5e70ccd49ae17a92698e461e2c1d05267a38e01da932c047017d498e2db85050b3949862cb905aa4bf036c06c92070bce1a6a92ec6a10bfe1a2292dc1ff069e05a292cc125040a07740e152578386071c096859ca29b0b34117914ca4ab118404452538076073c05151e58bde47921edc60d0c261b0a1ecc3db07b21b0a889d11304f149461a791770e6609da927d1c5080549362148a72a49712f421852498fe21f2c2c6524789ee163212bc39304ad49161c581aea48708b48c9913fa22609da13dd13f04f549061c8813ca47f073c10d523da2f2028a91dc2fd228948e61ba82fb0e76456491b8011055948de1ba81fb035d48d619d8386a4670eac07752318612083c8cf509b841e426a917c69d0d3648b62f3866ca4571c443a55229a38a101a913c4cd240d489617986010d461a2284dc3172135488e2f0866ca27f44fc20e52218e561c4a90fc5e70c41155e383872b225e155c03b521d88be021a90dc4a30805486625e842ea42f1ccc13f521582d6005e8518016a42712f427452118b461712907c3cf0805483601a8404a4171f6c39287030f3601e40048416a15f0bcc30086a3215e09e2904c52f02e1469e3ed91a6a40f0c5c34e50b9a1720972902c7d10d15480e29285bca4030f3c21b51ff8a4a17ec21b51fd86e206ba8fdc4cb23f30f3c21851b181fa11248d851f7809602028fac317099603ba8a6c2f1229a0aa28f9c72d223d477e38a874f0435473e08684a1018147361e784068ebf0244166822f0ebd155e09f855702d547161ea83d30d85470603a9115223d46c635284ad09c146b6087818b2357012404051a38fb2173a8d0c11709d1466e0bd911e86d30e2c09e436186c21aec1b4519784fa44fc20c471f80ce1c7a3afc2f10ebd1be604686f8a32b01848ca512b80c244aa3a9c0f50ea5424602b9090a31b04148e6517b8126466a8abc4af23891bb603186eca24b07cc89245498a92152a153c091054d44e617a83249043024c8d0481d8126470240dc2ff236120660319156902312c489c4809811a45ea403c1f323bd201603491ce900307cc8d147ff83e646323fcc4a923551fde04691ac80f3017403c407580ba01d203dc05d00f501de02e807680fb017403e41af811e06ba13bc06104ed029604680a4814f023405342a981220aa20d8c08f036106ce04781b28837018c20d441980c61062050c08d014111ae049846a882f018c20b441f80c6107a20ec063083909ee030827a84ff018413f427980c209e213ec06104f905c602f817082d7017c0b5416d80be05b20b7c05f02dd05a602f816888d3024c234446d812611b2051c08d01451fd626d8490855b0244156446f812611ba155c09105551fc640888048fc320443f047a7903a1e9a3a3c81d0e8d1bc640486f08e57202439547db9032465a3cec8190fe11e3e40c879c8ef71e3c3bd47d98fb61f623e7c7db0f9d1efe3ed87be8f5b1f6c3d647ed8ffe1fb23d5c7ff0f551f8e3ff87e28deb208437a47e790421f9a3c6c78d0ff11ed63c687b48fa31f443fb474f8fea1d3a377c81b0ddd1d4640d87508d6b201c35a46f590021ad200bc6f5002d1bc637880168ddf1bbc00b51eb81f601748f551f186ea07ec17d83a0a37f01848df511f8246017c88f51e783e2479a8f7c107008e02028b3c06722cd432e04c90caa183026486050c38132430a838c06920e147b608b90868907026c24140c1812a0302831c06720c50a160338284890b026c242448981361222146c06705190a260338288850f019c143428b80ce0a2a164c09905910b0604c82c08587026416142c581320b12835c09920d50b1e04c82c6886301a4218408380ca020a044c065011102fe04a80be817b025405e408580ca021282dc09720b5071604b81c48387025c0e1443380d210ca21ac069086910be034842ea13f0f5c84f508580964212845c04d2115414e03390528ebf1d7c15451eba2fe01d28f4c2cb04b9479e0478121039a06ba8f2c5ed006d452e07e914a9c8f391c0e781cd1c55391e72381d31d191da617a8101063d1d863b48760a2030b2c880516da2da086a8bbc1fb00c20d3c8bb443780d210da3c3d12f0f0d478e2e085c3232314142d15109a26a1e2e3e8878a8eaf0bfc03081fb232244243ab88090f0d1e8e3c687a2a16b012c85a473b90321cea8f0c08d01ee0b5c02180a0a3bf047c0ba8168a3bb025c106919ea3b700d420451d98472098a8ebc23904c14756214854ca28710f48a15075809a41d28e9c06500960212390c4c90c49034639080d0a3a3012c84651cf823212f4077519f82321cc625f80ee8df31be4052471f80ba034402e871f10121cc48cf8168a39b10fc8e5c6a509c14726048914ea38f1e4438151c580ba024c37b91a8a3871cf43c951c187964682895d12b01a146fe17c9108a37b04648dc51bb8f261e7e40d879ea373026418280ee890f026c243471b80ba)) (q (ReplayFast.packedGroup 6 0x233a497c3c110f9240e1c5892090fb025404c82e8902f4e0c497895b11a2205c9ae887c902f4dec12689670262240c198834b0ef6205c4a888ac92cf025404b81ea92b70e344abc3911205254682b864d0aa6157c2b489510c6e256c4ab8967272313f49c7c6d923a94e36346938b8fa21c8a9c4c4670b194e1e2b590d6a70b026c04b937ea1ab1b5c86a5383a6ca25ca9c0c4670cb94dfe27f85a2a6fb088c1b7537b812a02641755379805a09729bbc03b00e949fe257927ea6eb006c0168262a6e7190c31d88c6a6e30d4c37f8816a6df13bc251536d8b56163a9b5c09b012e46429b4c03b00ee45e43fb5367844607a29b2c38b124d4d8e04a9361812e07a271fc1d7039a38fa9afc7f110494d761c98902a6b7074c7255359861a09041435357a22a05a29aac30726894d4e02980c0a6a31aac3578532a69f091c12486c2a69b1b0c1248386a69716a49a4c7c90faa17429a3c09105e21c8a9a2c239050d46ee25783cb083e46ec2375343823213b29a0c4b30796182c20f533f824644b299ec09309621f6a99dc2ff0406451299cc04f26694cde0bf816ea66b042c16f80c0a667082c998c37d03854cbe36786e6a65b0454995c20701dd4ca608a9327841203ba992c30505ba4c8e11d82c0a3ef043c8fb53218c8218ec687531f8c5e18d43148d0a903f207c405531d89ee163a98dc50510694c662ec85f4a4cf499c20b53179c5e05fc70b5315a156163a989c0690a9d4c4608b81091c5949ee254843f24f61072987c65322994c3601d848f01451c5e1678716a2e301540aa471781421c5c8b8530b8c2e0a328ced19d09c14c268bc80a0a60f03fc253912ca60b026418780eea60741cc71553018cd242ca97fc11f0246386297ec12b03914bee3778704a25b017c89652f9823e074c0fc81af231605aa3b1c76322e14bde16792f5846645c2979c059006d4bc6087819901054bbe2f492ed8db61b0a975c0db01b21a6a059c32b01660ba23b0c2f1063e1d848b852e985e208bc16682a8a5cf12dc2ff8418a5cb03b406d8287003e0212971c6a50649102e261840aa26307cc898816ea5c30df486152df860e0cb296ec65925b70e5c1518380a5b31f3c41487cd0fda19d432b92d78d561b92341c3a706760e022dac5b50d061b9287ac39b21e94b5605d81eca5a74b4c96a8b370c7e321a96ac6490c762cba969cc9725a32cd43218c84a59f02fc17452cda58e16b43db92cba0be1b92964c2731f494b1e27a85550a2d3f0e33b8fc293eb13d44fa52c58aaa16b48b192c18ba239863ec882893eb15548b185170f7620924f7c5050b3d056609281c282a7056400e815293af19d437349c9872e458a205c3d70861076e0ed89ee88031004010840a934b014c24f898f87a2100a4bfc5ab0ba122fe27f852283b7076c45f89d6911f13d4249c7b90a29076e04981db101a1f2404787a70926269494889c90ad2202c82f87e90f7227d4048851509e61abc4bf898f1cc2223a7a9c0bb037a07aa730c6c70bc211e42ce8e610ccd25fe0ed880d0f4e024c04684968927024c04683f307f225fc4c784d70925076e7a981daa54f1e9c3ea52938dba15423f3c7e712c93d4e4fa86c70dc215a41f989a49cc319c44dbc5a70dc9076e4fa86c712fe076c37045638d7a17e402c83d30805076e0ed85530ada158c4d289b71ca713f429148bf8c8622fa4f4c6dd06c9279e15b838692cb19d432d48578bc2199a0edc857134a15a409892bb0262076c42b89a50ad2259495f89c90126023404885cf0b4e27a440687a70f721fa428b86af092a19744c789e71c9f11e42ce49e993ea215c4d2856921d91f9e3f387a492cb4afc4e489f509e6141428b89b70f7216b448d485783b627d442b84ff09fa4a4c4e489b70f9216ac2af891b8faa173a42bd2a703b627d436381491236215c2ba86e1102a1f641c585cf12ca169c2d589c9106b06f42cf41db83b6269441a855f0aea26dc42b90db254d25061e88036906b076c4d289f5106a022c0468091258227244f485a70b5a172c4db84ff0b3e167402b852107a2049401b8f531ca6392c1238249048249643618e4f06fa1b747308941069e38e27a9c12507a2015c0f0849f017e035c06d81090386121415f8f52a587179401b49e993ea1b1c4f486e0a58327d4363808f012616ac94c859093d3202c82f86e50d4227a2959c5ab0b214a4e047809309e613fc95941db826215a40ed87d50f72146a0edc1310ad24afc4e481db25264a9a95fc08f01264a4495ec4f721d343a43e55293a526172c109856913ea1b1c0de81e9009e1b8409889f50d8e20d404580930122203440587b90fd2417c28b86e909e61abc1cb85a30706049c1a080370902223e32e89e683b715a42e889f50b5a26dc2d589c90ad21b1c0ed8747901a1b820edc5050b4e04c4047808d0e8e076c447859f037a4a4e9498964a5771f543eb87b9101e145c35686e0a57317942f18036a56f133c2e752b589fe1672959c59313914ac615b8668a55f06540f352ad8bc217e2955c2b707014a9e953888ea5531eac3e652a78726246a952c23b05854a8e049808d25394a86049809125294a7e40787eaa53b136c24a529ba2ea4a663e59297901e1b8294ac5d90cb94a4e1c5891a86ef0cdc1cd8376a52313dc2c95161861e0df48b0528f80c21e648a0910d228a) (q (ReplayFast.packedGroup 6 0x1c0c39688010aba399481b4f3580d2019c9fc8fa69ccb047c0c0803d0e061c143968729100204fc29285110afd1d8ea0d8dc70c46060407d80e301aa01a403380250032072c0eb81cd1fca3ed47888e651e6a07cc05e81c305960dc47e2914705be3e447e79193045a0be43b14fc5804a038c0e1837100d23c440338fb51fde3f148a5829523661c0c811915926664bd47e754558e161dbc18f4fe58896371a7c6c3c11f193f16034802505e60bfc17c8fe526663f127c6d41b00d2514c8064e0785223e326e3c06500d237e41e18dc708724fd470394538b96134aa27c1d7289d5146020944f81ea028aa26d313137d50ee2b889aa9c7b010407a8e3ca8730d3c3ff4ea78db21542704c2d7014936a607380d509d1188e7538e09004a0064a1d94390c4610e4222806501ce03546d45439887a188e753862300d2506ca1c8eb30b960f0c74554399d4e50e47044f6380d21af435b85509d4f506c0328ea71ec611146fd4f638c463a9c0328e09087e36947b185cb1b893a9e704862300d23a9c8068f630b963d727b1c18f1ec5512e36586e0a88f1bf428a4e098c46506ca25944700d2019470385c71c11512e2228069284d512607e829505e61f6c8968703000a01d2a23c06900ca1114223544587262212a21c2332329449e17c9126a4870a449215441851e4faaa1fc1bd27cd50f61c5896e9ec714847b154398a4250e2a1dc521032a0552a1cc1951ec5509e225844d206d08d611b82350de9188e21c80e701aa01942698623284e36a62778da8a85b1e5c8a090a3228a002c0b55427a85a188c26994390872039c06a806509de509c707543981ce035421c80650c46134c2778dfa90a3218437086350d8a21543208850a86f177c2fc54358d7a1adc2a654338b3217023a9c08f0ea550c63cf8754a85f0bfc8d9542d8ae2159c2b989ab10c20524a15c92324430e4c44b46238c464884269843901ce03540348445089a509c27790368c471114269843901ce0354034942a8c3f188c35b861ea85713bc759542983e6385a910c4d308721114910541b88724fd2910c06927ea4032269c06900ca10f42698f23889637e271ec1d72441380e07380e30b8537866f08f2303a639126f0c1d7039a38f26ddc72d02d136ce0348ed702ee3a2a6d3c82f0fb5367636386e4906f11e433344d3889610f4034806509a6154c2b885670ae617342ae89bf135621846e3818d1ca5134e26e843d00ca01a4705883709a6137c07380e31c1236740b981950336369c6e38db30a4a170a6d9c06500d236cc0f9811f00ce378489682ff05e6380c1d98dee9b3b01a421e80651c12019c6f08db309a6137c21c80e301aa160c292941b1b8e08a41da8e0303fe0d3c17f881b1b76077c0ee8d9d1b4e023408f914ea83710e4034843d00ca38242c28db3283605d42908da6a84f06542908584a84b0f2c234533f83f24cfaa11c81504261f642e852218146488409f5421a25a20cc2bc882ca4fb0054003927ca83f01a4032843d1b8d503e032940e929f0e2c4a74feb9fd6028a036c06d2231507609b851aa837137442e4fa180d2019c0328de11f133e2414d8fa0a31f463c190541581ce038c03485c3282a1702a0cc06909fa1532a0bc06900ca384c6dc852b1c155056282854ca82737f40be8db0a81f3a24a078da500ca50460ba8db0a81f3a240328dc49d133a240bd81811ce93a2674481771da5503613f873302e13d8e012801902a9373e0bd8f629b5b01946dc8dcf02ea36b2a05c6030c0240fa965d2cb0fa550260349010a80f1ba48d1d1a3105150160de81e6a7ef4fdc8634851a7fa21429dbc38b108d4ed69da93b69d0f019c0328e870532368aa01c33b06d550060bd8f5ca7ff0a541488f8aa7fb01a403393fb8bbe18829fcc06900ca37e414a8fdea7ef1f0c3e953f581ce035427753f3826e4b1a9f8c01f05094fbe3848797087e105c0048076a7db198c332861aa4df07d493753eb85e64652376c6ed04f14fa6095812703cd4f9e19d8382a7cb08b49f1c30104f14f86023810701054f7e026921ca7bb132c21853db8d22179c30d53d981b6036434f53d7893e4f561e88482a7a704840e981b0a7a30bdc07b91448b2f165c0e44765a1f60a1238bc375059e1d940d7800500221c5a3b2c7430e821d9438a82a7000e02829e7c58903651c5e1788716a79b07e40918170a797017c1008722a7930f7c36153c7803e053a9e2c2f904fd4f0e02b84050812148423153c183c205629dfc1ff02e14ef62389262a777041c042538ba7161a229dcc7ed0f994ede41d884b027221029dad3b510e604dc44153b5826a04cc48553b380ce0a1c01680eea76313f49d7c6dd0d854eb60248086a757081c98253a78b564e9c35786ad2753195c88586e4a74f16ac9d2d2d927314e8e35785f4a74307a40f3804f01814e7e3d687e4931f17e402c898ea73b1b742a3539b88e6128a9ccc5ab0b194e5e33985db0cad4d9605d82e8a45b0f941fb8036a227026c04c922c9fbb3e747d486531f61240e4f8863311952306324862f1181205e40b8903102e3f74324838b11493f769b288169ddf1dd41a54957a22601e24a8ceef1f3e0d3c7ee48d192a2255c46853958f8614d29c9c09b012e16829c1c1611e054d76016828492a30e344a8495b8d6a1efc28a492f92b6205c49789518716) (ReplayFast.packedGroup 6 0x4b1aa3ac4550c3d51ce61f838f159d51c62b385690aaa340a537c55f14dd51be1c98882a8db3a4476085cb1d8951ae188869aa8d30e4c43f54678ad2155463954658ace15a462854638fb21fba38bc2f50e2d43d636990f4a7df03fc9f753d1811a4f4299dc10525c54b36030933aa4f71b44966527781fe49ea92ec20124ed494625b925ca31b0bfc92850af852e42ba8abc4ad2319382607f91568087010c70453a78cea4e9a9e7c1fd279d4c863149320a65b0c2499654618412170a938c11906593bde02092709de33bc477b42a785f60a9a89cc1012271517e2598820903b12bc40e481985fa2062408c0631021202601d8808a5ef090c97b4697841a1a5aa27c041289d4eee08892dea6170c54985480780be201a3fbc0f30fed165e1068596808f011c9dd5261841a4982865c661219541ae186906aa86750cca2d80c0a8bb0f44242545b803e0084a2cc2c301da1212a2bc60b0dd9514e0de85a0a8a306f4a20c59f28771b041c3543381b2036c161803509093e3e2668df1862203ba6eccdf11bb20a547c74df1851e0a446f85427899214f4942542189b6173aa0fc6bb07014fce1c988908dfb4fcc37e905ca83706f47c453f984720a12476c39111d94f8e19d8362a78b417c3d246ab8d5619729adc57b0a9d4c7e183828aa61300c400e82628f2b1e54001800f24cd4bde1ab8288a5eb08e4144529fa53e1b8293ec6bf0c4149960bd942ea45703f4376521b8d820d9a90cd11500ed456e025915aa3270b343b44699898e0c4433186988ddb49f4376518b899a083c2e0514b84664f12860c05502ad40de1c98395177937d66fa935b1e5140167448dfc9f8b18f47e24fe58c7a18c43238d7a9f9f1b6c2ef861a96cf3f3c317864916cd3f3e5b686331a21111e7e784469fbf0e1c16e90b69f9f1114a134d0d827227d25b2cfc51a1a19245b24fc58c96191c5cd4f918c4e18f431d8d109a13343498f8d089be700ec6f94597825a165a7c6c10724c9098611d82609f1313fc2cf4159841a05627a7c0f9095a1be276bc6c3238a39962f580369c23321c706c38b19d1381e1e792189c0b0e1c1d84e03848243026f9c0f3261201d26f2cf89052a381a34bc4c528651a5634a80ed0d2d372e15b82e69b930c1c143498ba31606ca428c08f024607e488c4831804210ba416c5690abe2672311c56910c1103e30593e2817b01942078ed7017a188c41683c31b5d20b621c80e701aa13bc21f83c31db1188e05e844500ca103ca0d94531b6914760ef80be881f20b476b840f0c4620c40ba898b0aa610e403485830b0a214428e88150fb2173c1b785a7252520c6311882d081e262c7a78831087201940bb93f51b9520c62a98851106220526dec4f7092536a638086e49317514c4c54d9f845a51024c5c0bd1dae10fc1e1941e89a700a400c921a881f02f43118ed7105a3994207898b0336019c03284d328a63702269c0bd0c463b5c4168e65081e262c254819b02e6047c0328d9f1b92024c26984df040214bc89682f30782370a6cfc623017a3b5c4168e65081e514c4c5d41b1315366e2c385bc9317066c0328dcb13160f046f9498b80ca3834257809300ce37940b9811f05e63d74292852f1c063842207ce65105a3b5c0cd81730c46047c05e81310872039c06a806700ca00a400c8da9081e100c24185110af2262c6f28dcb03e638146f98d9b05e604046cf80bf03ce166470884b50a5e50824c5c0bd09ae262c29784d29b3701042c3811f1b9607cc0eb813f0e4e1cb439d8db3036238442cc8dbc881f3b5c1e0849f087220b46d48e651dae066c032840f011a367ca298d9a881f10e44168da91cca3b5c0cd8065081e507c6e5440f893e123421c8da91cca019420794531b3d3d9e2cc81c4881f07cc73281730c46047c05e806700ca016c0eb80f528a21c44a29840f1bca0bcc6f94da9893636a27aec1f3020244b2207c72f0e3a103c0b54e4181ea48aa702c3c11dad37d60eb81cd1c81379e14a88c8905b399441648318fb21752416c0bd0c4604c4416852b106215c44df48319ca6159ca1d482d905a10e49fa80651b9a514c707482d9dae02f4a0d8623023e3d740328e0f0952019c0328de700b60efc1da8df51c0a0bcc082834f03fe44a4416836d10613d76032862302ea37347a7c3c31dad3d1e360836a9e6b12342014ed79cca019405e941b087a37ea732c4450179371e24d84e89b6708046d3c52f02d502f66e38db300d210e43118efb02ee4fd480680ff00ce3e9c02d8e652022080425580bd1fbe3cd4179914b1b4e1c0a05ecdb31b8e188c0348efb02ee047c21c80bd27ea403407f8e652022080425583b900d23bec0338fa700b60d8480282ff069e20c48944e659b6601a421c93f5201a169c2694db3878602f23b1c49b20e622fc20140bd80d21d8c7ae80bd07823d5205ec62300d21d8c76b811f00ce3d1c0988dc71b66038c012914b05e61c0c8ac872d24b63d9c73281cb017a39146f0933303863d3c1b892f6817b188c6e3876300d239940e581311b66019c7a3914b0e161dbc179829501fa035400c80bd05960c7a732c0691dae047c0988db300ce3d1c8a587050e521c4407e803d087204fc288844b1ee201a401480190806123425080a31c891d8ea0d87631f1a371c3118181087201a403394531f6a3c447f7811f2296)))) (q (q (ReplayFast.packedGroup 6 0x310ea5884e70b7631246238c6d189a191c6214c79992a16ac63c50e1829243849a981ea988f311c2b8855d18e5311e628855f188d246e8ba85a91235565623384d7292d55d627c90c6aac7176c3398658985f1b343658c2ea92f173ca4b859098ff191c3188c8c98db316463d8c91189e119cab14c49989231fc2d48c74989316b42d58c6c9887310c6239575189155a662695690c8e314c621956f189155a662c8c7b193229146278c330b5655a2ac9c5c11ec5564607282c2ab1f551c0f381eb003e0894060558d860a562e085832cab13562432386491649562659a864d189d561e3248637191531366268c90a963324c63e8c5b08ce52c2ac2c383070a0264abc5583812e02641c255818aea157c2b88a58aaff55e401b81b92a8d55f606d85bca05730448ba8c049edb55f481585cd1ed955f62e485c71ed155ee7b590290b9640baabcc341068600da983c093260d55de07680db065955d626d84672a9d55ce18282c2aadb0a8c1c250cb8702432c3614bd397a6555e27f81bd0b46506c2629556aacb19d426d9564aad341b426b90beaaaf0fe4a2e52dd8cea36725e9d56925ba0fe42dd83f32ada2f4caab951b2abf119c9d383911851555e1c88bec97a70ffc1f983eb09fa55ac1c88bd308ce4e9caab88eb11de177c36c955eaae30d042f286c2aadf119c9d3556d9772548a96ed2dd2ad3545c1f983911856191c5f0554f8b52246c828513780be44da96ed2dd2a9e55a4a8d555faabe5542ab4c3f9072255a2aa7d52325bb0fcc1fc954f09ce2ee496e956b87224cbe607864717b14b762d5839117a6119c9d3904309ae2f725e9cbeb0c8e2f4a953c5db0cfe4b749974cff89224a9c2e74a5f8aea15c467f90db14bd55a661493a708ce2fb2a8ac6ad072e19642c782a32a29559e2d6855f2acb468c6ce556389ae410aa94c1492a5155861d39402aabf0d0c361555d8c421874aadc4cb085d553e04d954f098a1a5c2e0955981d2083c86755578b564e9ca968c1caa9f506caa755438546550aa6fc4f929bd555609895538426079aa2cd45104425162aa8c03706823b5aa85c683074e542a5dcc391177132f636386cd1979553e1fc952b87a212225dccc230c8e2f6a566d52b17722b3267fc55f0ae233fa6a6c5ab1a99553612a8253163d552e1c98b00aa93380c1c05547870e0e0c18782c2aa8b135c2e75543872e0e12aa0c6bf070140de81b8ad095830e4c5604b0b8c862c2aa9fc643164154f602b8404aa771b6436155398afa148aa9bc5ab0f96209495994afa95e43c2a2dc67f28b6442c997553587222ff2a99c39117f554c61c88bf2aa5f0cec1c4552da8b6442ca8f4abb87262aeaa95c39107262af2a94c22303d9549e35d82850c49549609b8516aa470e446124ab987222ae2a90c8292a3f19fc36786e4aa3b4a5c3d48490aa370e446085519872230623a3c33110061d1a604c3911811545e1c88c2caa2b06a41c255138aa6118a9d1c32f070d44462978e308a2717641a493a32632144c88855118b5a1b92565c39515954b0e2fc83fd25850886a7a8471037a51442cf86c107060c3c24f83fd058607a411080272755543e2cd86c2aa1b0e446494221816207a411081eaaa17380c9f15509993619fc64655078db210a42a3539f892e4e7c2fa550597ee0e446324ac187222b029e4c3dd279139461398e50a8b7176c33f8656a8b35164a2d9433037a07a40f5822302a9540e1c88bf685b71fac3f787e10f5a4c6416d849695770e4455d550186760e9c1c14bb9872a2ee2a7fc4f30a2d53f635c859ea8b300c40199458a9f7014405f54f9872e1df41a854f7a5761752a7ac50d0382167a9d1c6e1101a1f7c3dc93a30a292b9e1c98ae6a9e715546ab54f18db2186aa77cc830c862ccaa76c3d709861212a75c6c1070553a61c0820b0389539e1c9838b10f539be1ee812d2142122a72dce6f0d4e396aa5dc0d901b652eaa72c0db0915538e36c8624a9c3026c82a852307a2051401b54df8b661632a6ec63b0c82313a524ca4920da30da4a0c09b128129762b8857514b935362d68d4ca9b71b1c94b54d9817a2622a6bc0bd1309246e3e4891aa9ab044c04254d3806600840aa54d18716336aa67c3310695533627280eea98700a4a6154cb8a0e00da87cc13721f152c6a588c96a9930dfc36154c78c862cb2110c22102a953160da81e8a987039c24554c1a94616ac3e788290dc952fe1c78ac88fcb1efc3f24593a772164aa5ec249047617e2a5dc2c9006a122a635cc6118d631929cbc6c9253e4e5aa5cc6c70ad24a64a5154b78d7a1adc2a354858fda0e5ca424c4d8c8e3132a5ac6b30a2d52ce263869aa9570e4c58150e9a94613dc2b490e898d752ac63554b198fa4e9c64d54af872e06a41c152bda57a528aa56c6cf0cee1b92a55d3a718cd52a61c98afca94f19d433f8d4499f3157c2b88cf8a94b1f249cc54a389ee4e62a50c0370686527e28486c2a1a713dc94890d30a2952762849292a93716ac6b85499820a469aa4bc7c70fa552560108262a92743dc28d54918ad2146aa47c02701ca0b22a46c32b05d9207e40f86e0a9171c048b1548992ca19d4a43c7ed290b209c37354838cee4cbaa40c20501dd44c602f9130a8ff0db41b0547d817a2412a26c5530ad21554a26547b8346117c0cf547984820c3416454778f7e) (ReplayFast.packedGroup 6 0x30945f68c2d18522f1426d8bef104620a43d387d90b9e174c2aa8213180a07a4282809d0b46119424a4bef8cea1b4c3724bc7870a0e0c3388e030d821aec31294ed0b452efe5e98347037a2f8c2d3950104420e445ff856917d2304c5df86cd0dc2202c40a905f0fb24b742e784db17dd2efe5df9565178d304e5f49287178630ac36686e11016417c8738d9d2a3e0e5c3388c1d070a0e0c70186bb0c392fa665e8c2317d2302e26d90be97ff2fe43248b1297e713142424be3837a51642d04bd98b4e4c6a2a3c2a30cb10d1e1a38547149331f463d86491659151e1a38547044252c23ebc5df18c1151e11087d7068e2f4c5ec8be30ad22fcc23394c31932136caa78c75272e323c21486d90a8e177c31094f10f96380c18a869b2966203c34184c1149215ec82045478ad24e5c64786d9085213dc64a858d0352169c9439501186e1b342a386210af609a47018a49070e0e14405832f29f12fce2b484f718ba31642d586751b3a124e249882297c72f4c6358c5497b3319462b8c7909ee15a464884db0b9e124c3ea4bc1826e4e1a355c6d917c50d1e11083470d56546a51dd4f111b70c5414246ab87222fb43558c2c91af10a423146abaabe30921a3cbd30fae1aac1c88bf3181a0d1c5e086cd0ad21b84405905f101a1fa43dc8493292213d45ff86af09e6304c46d88d7026e28ec2bd8bd9271e302a94fc6d90a992f6633f86590dce0a8c1cb8385070206e41a0922c868f2f4c1c88bf30ad2303419d868318260a8c70186c7068e13cc35792ed181619fc94f8658868f1b1c2b486e107220e9c406880b0f72145c09b834714761bd41b685db27c61b6c60546ab84422f641c8856909ee1aacac893a308ce52e45e386cd2877511c37053a38ad232f4ab552979b7a2032355c3910ad213dca80868303520a8ca388c2717de119c83287cb0f9a4a5c3f686aa98c310a4a784c2185464e8a2a3d28708521b6431085471c0650ea5f3c5a71b392f8e214862097b32f645e9950308ce54d49d38bdb87222fe25eccbd307222f8a3ebc22118c2308411087d68f7b1eac3de47d797a6072ca9883910fae30446128bed17be55a461647d7872215a43eb8bc117b22f9c60986cd09ae1b8440688150f4e1ee43ec84992922173c2ea8041026e16c472047d78ad20e44ac887d7178e2f8461386cd09ae119ca8e47d78ad20e4436394b90b564a5c23387d72a8a2f6aac8c4f70ad20e445df8bef17d20cc436694b90b564a5c3708825101a1b943288802aad743dc8b95531aa620e445fe8be317f62f5436385ab0ae2135c85fd0bf0dc13086610822118c33184ac48c5b1936314463e8c932ad3119c26b94a32a674aa42484c95a8ca4a4462e8467192931865e98c5518c23194635c46718d530861108c2117a654cca80956903520db49b78391185a30446128bed17be16acaca549783ce07ac08480c098430884a4b8bd32a0206a419d8c20aad31a0c701932f874e0d82610c3910ac64bb4997947117c218d461054718ad251c2aacc01f006a100aa38c6c728e1525e5e982212a0206a41c88bf717e62ff45f18bd50b56119c26b8571292d434e23390d2a5db177c97654c388ce52e2a38d29928cb13dc9b6536f8ad6134a110c221250e0ff485c85f898ff1b4c3734c43aa6631a2110c1bd07fa025c110936f07d2564434183ef0bf2519487e83a92ab2310cac48c9718fe3142621c1bd07de06a45e98c4328e2546c27b94c2a8e32e046a4864b19f9310e11081bd07fa4dbc04b83e92b221a0c2fc946521fa0ea4aac83ef188651c2aacc6d90c42187485995589887310c2b486e1101a1ee48b9956aa8e32f4ca385559885a48baa61d4c30ace53961c88bdea98714543db83912a2e1f1c9b68c10a8e30e445fc864717a951968c0825d283f0d041c0536f837206d40de80970bca178c85095932afd4a1e35f85e52a8d31166228c510ace31a2622d4650ae23112269ca630ace29da110c4d3037a2f4c1108cf90b86038407384710b460fa41fe86c10a1a00dca5e8386a00b458c8738caa99f30374aac42218442514a626c4c50b85212604a809b01a603849b744d397a60fbc2bf884909a60edc62644d387fa0fbc1f48bd3283e56441c0838506820d0cabc81e121420354a6184ef09a531361f483fd19f231340128065200931361f483fd19f2313404b80dd01be03849434c4d87fa0fbc1f495792afe00c40aa92c3034e3134a7291d2a83f025c011958499f3088c1de81dd02aa0094ac24c47a8e233e46235005834e0552424d59707fa0fbc1f489672b2240141e183bd283e2122802c3e907fa259cac89005076e0e0435f834104ba17e2802cbd307de15fcacc959b07de07b49f090052ad228cc531864b152955a6ab48a610c92288aab4c64d0c8e28c2424cbd30afe56644b395a12afe55a401280d501ce530c9fe850f09de2124251940f03be0ef41c255a18062143cab8559faaf20e02acec02704960ae407748498dbe55c4abf94d710ba191c424559ba8e2560453b85611a71566611181a2ab2f0ff41f4833b0d0631b4ac8d4bd2ad35644abf5557872240aa65cc42f0c3d31b604b802d2a8d313685b81e10f02128a623cd390aba33f2621c6c70d9a1b2465c4bd3aaae2f4c1f983eb07f21224a588c4321b6311cab485750ae22902623c33b074e1a0c36e8e0306d5)) (q (ReplayFast.packedGroup 6 0x326ca70950d0aa615dc62d8c5119ff135c67f4ebf8d4e45223f8c2d10bb21c0419d832f0d824fdc75f8bc5180a304436b85a909f2200c3f887c50f96431c8158e65147d3afe380832f0676176416886c127ee0e4461a8c730dae31f42d484f910061fc43e287cb218e45d45238e65835205248b44c6583d6127ca2e4bf18bd239925f2c24918c92f5e0de838294731b6476b47dd8b5615d42b8855f0b0e2fc42dd8bd7147205241f690e107c62f9424481a908ce1f741a48ebe8e0342dc380863b0c8631b61c88b1c97f316ac363939509e613dc5fc86e10b5631b4406880b101e1fa482f953711d64a9c8788467183a0e5c5f586d907020fec9a7937f0d854e5636392998b1e1b82865c4f70b1f203440587c920be52bc2c750c998ae31c285bc7010c76190c59a500598e2291427c939e85ab207c1cb838303520b5240fc6c7103d144e370880d0f72144c28d4f9b8c860e4458b4cf9a2c6536c4124c5f8abe519c62f4bf18abe15a45f84c25a72a202a380c22105a233e42c3870109fa40141d386832a021b7412f81b5269e432c16180ed0b8242dc2d590c90722309458f82531f3619d461450c9966e18fc64b500589fa42dc2d59005253206a41c885ab184a2f142ec86d321920a8c1c083970dd2208c3e492b308ce2fb49a6c3ed185218f45ef50c98b56432294cc383070e4d341cb82a30d8a1b64374882307221fa46128c1f0cfe511a802c4fd216e16ac6498c350da640140d4929905460e041cb86e910461f24959846718b6542664b83ed290f18f462852998b56521a802cc9307060e1c9a6839705461b64a8494968e0333e42c390050d06540470181a92ac21b6c85b85ab0e024a643e79556a53320a41c88c252a3e307a380c5ab192631cc646870122e9401667c90b7200a06a494c85ab18e654541cb83810546521a802c5ab07060e1c1cb82a3200a2094a438391184a2f1460285d909f24b12a43cc93186a1764aaa5299aa42161c27c951ca16f545c64d4cf999f20b6c124cc6d037a42dcaa383871c06092267cc2d118ca0b6e16d8c1098cb13fc9fb4c578abe315a3eed31908ce1f743e38590988715dc7294c138c7e2e42590cb3907222c82168d29918860b446168bbd184a176460986c106762f146328c1109ee4b143e587eb104a521c6144c65984a176461681bd27ee20d42d185a719f216dc2328c65070a0a8c864d10b1851319647a88f1072e0ea487380ef1046432411287a717da07a404e8496982730946168c13182213dc2d58c65035251943e587cd0f9e1eec3f6882917824a9c51f8c1f258a2f141d3836d0db6546a962c3310da61fc2632d50107062f141cb83310da64d7c8734c1391ea06f41c18387216e551c1cb8e03182609260de8387049200d41c183ab263614142db85a32b3a43242424c13985a319460281312aa64b12168cc4318260cec19786c12a920e446498c350bb21b4c1688c7d09ee1fc43e587eb104a521c64b42d1992617640de93f7106a168c2d38cf90b6e1194a8682d118b554364918927219203bc64b83a92ada442a609cc4318265594a865569872e439aab2d5490bb255941c8950103521a0c1518c7d28ca1f343f686590cea325aab2d549072230d463e85ab2aca06a4a3287cf10522fbc64b55658b5617641c382a32aa9304eaa4950d0bb20e440de83871c060e0c1cb9547216e31b4ab2958f182604c411189f503d231cca199190aacb06f4a808c35070e0924151838307564324ace847128a6169caaad10b192d55261c88c9aaa8b16aca3290ab21cd442e33a8bef22161962a9ac39118dd54c65fa839118c54a66110865d98320e4464342db872231f216ad29926390b4616d865d05a20b523a3c6cd0e8d54861c88c04aa3b54742ec9522aa3b0e448158bc529f21f2a9cfd06d218e1f0c40542d585aa4e7aa8dc33b2a924f8aa8ac6d109f216cc98a86e8aa0702dc0f65397837a11d49cb9578a9f30cc436b87f09813302463b4c1b98360e4464452c1a5821ba2a78c55521795336962955513e9525ea23910b0dd54b5e96b8658a69315849a490508d5b1ab42c754878b56176433a86eb2a2a1b92965d2cb0ba151c62d585ad1aa129ee2d585ad14f55166a4394478bb219629a6d34d2a8d4fde0de88350b4633e462653a388ea55e29cbc147016e07aa9c3c391182d4dfe2f4957ea55f043c0f6529b898e4f2424544e389c65332943d3b90cad41860de937e8923119c2485041821e0222777c3d9086d33f62a5854d09921702609c01f0062304a64ac4d90921323e0f381e9009e055263cc3150ec931d602c825c98d7036c2e14c65985a27d46024c5da0c21b8262cc57319f9315e365929a98ab03ac2744c37899a16f2615d3f70b9d308e28386c298270554a4b4c0b89ae159c872917297ff1f2c3dd917297c7014c0f54bd389f216a48634bc79c062efe1ac83808e031f3ca9045d383364aba1a3ceef104508861a381bd17a608842e98701192e316c26d8c93177a326c5f186750b4e540461a8bef104e1bec354831d166d1c065e98347037a08842e98be30b4e54045df8569178e2ffc3808c5d186e136c36690be8e031b1c38092dc97ff540462b8cbd18152f1e0de928719321b1c3808c9121e2547c6ce8397178e322a5dfcc670c922ca22e9c22117a60d1c0de950117c6169c5df839117f6) (q (ReplayFast.packedGroup 6 0x159c5fd4bfd98a62ff26f6c33f006d36a625f84e8997b02f44574cab862a0a1a52bc5690aea295a62ec6c718b9320e3638da898cb0184a244c598b5a354a269d36f18b2134a629c29b051e3772624c9d50b52270a617c9b10aaa270a613c6dd0a120cfc3614c15a0aa00dc0a28522981b0e2c6284c09a9a231a2603c6dd06cd300605d84a295134a4c2bf4a85951216a45424bfd9f3e4ffc6f64bf9868a47123cac0630f292fde02b815497eb049c09486c28a271b1c2894be9825a1b0a52fca5f1f3e0a646f64be58716258a5f0c5ad12b12f0e2d58c0a977302bc0f4449589b2125258ac50d0b3d2c4e1c58cf296170e2c5ad4a5f852e0a846ee46078c0e1bd21a3c3470dcd28f62f082b70cd219b4263809b146e28f435d8a5f037a51041c2909b27fa489a52fca5f056e17843368669098e28dc51e86bb01360ff49b284772af24ff48414a79875248ca52fc2b714bb178433686691487131c9ea4a41836a0e1251ec09b070e0e040da81bd075203bc014848307764d9251bc0af06560ba24fdc305065923ae264846291d3190c58e48e58db218723f8c3fb037a1fc242dc6c70d9a3302429c1bd0b4520fe16b8df28fe31b049c293a30b451f761e784328c5718ac6c647018c82190c31d8b6a8ca316cc328468589ee13d46a846558db61872328c4f92189163e00d815512cd144e36886d319550b5636885b309f24c5437242d189ee13e469c4249a7724192110c22105a2092460a83911905092612486bb0a260b4411082d50b1e436c32885530aea2974729941910a605341f195788ca31954110851305a2302460d85ab0ca1195616a858f044209241a086bb0d82144c16881bd2636168c2d385b718ca053453c865198361b1c370880b20be4b749c38c848b1f0884124832f0a260b4460d858f0d0a3024a9885ab09ee19422c7c2210a260b44342822105a2144c1248c1b05aa4c6c2d3936b0d8e1b8436081bd0b460d0c405881520be1f6437485d1072e084c1c290cf191e07a407287dc85ab0884124832f0d82144c16893f70caa0b542a9855f0aea148c0a48a7c85ab302460d82d50d8e353437084f9101a202c3e487e91006417c2c790508cab0b4411082490d824fdc2898c1b1a9a16d4604832f2a620b5427a86518d8e1b84a5c880d10161fa4401905f0b1f195432892d684930884124851305a2163c86d870104420b44289824917ca30242c78c1b0b561b1c370880b20be4b74642839117f1163e110824917ca144c168858f0abe0b522c7cc0905aa1b2c2d484f92532306a16ad535180109262c782490a260b441108c1b0d0a30242d586c705aa54c22c7c2d104421fc428985b518363534604858f0d8e318c63784f52531163e36383910dc22fd460084f50b1d1fc611082d10a2616d40de8383072e306c36387f10722522c60047f198c6533463747018aea28f41c88a428d0b15a4a9845b58ad2157c698451384421974168c70106860d04360851305a216d42a98523029205343428a5f0aea0f8c42c885b2af11a164ff89fb152600dc2b983e31a2516d6380851305a216d434287f106760e446068c270b562ee41f68be88fe30cec36081bd0b4620d42628c65029a169c9c2834306820e444728be908ea00da342c5b50a26548a2dac5130b6a324a168c51305a21a142b495048d0b1c0419d82d10a2632f434287f107223034ab58bf68fe31c0428982d10d0a1b049fb936b0d8220d42d381bd0b460cec65e83430722309c47286e11016205482f87d921e217441cb8213070a323c0f487dda72e50ca342c51305a216d611094ee8a271c0419d834306821aec36087f10fba144c6038b1321b616d42a985710aea5064291814d072220fc58a8a368b6b0e44a9f8b0b0bb21b1c0e583710e8e1b8431d880d101620543e487e920be1f649508c0f0b5613ec2da8d9d21e217442e7868503ea040c47788eb11d21c7439e81af0b22119c5208bea9627301c3f88bc30ad20e443218b129787301c28987f10e020cec1c88b0b0bb2190c3a3863b162613dc6074a4187f623de1f380368a271f743f8870106821aec36081bd2636168c2db851318ca053452088f714f3154ca0c94e091ef06f42d184652636169c1c88c2f11ee53842bb864117c12906360931b0b6e06f42d18c65029a436c23285a7068229e45e1863b0c822ff48368841148215dca704bfd867630ca53cc92929c215dc3208c528a2706f438086c10b4611943ee931b0b6e169c9b587f10d76301c28985530ae215d42b4941514f24e5ca2e4a7994ae29e42a6952d2499144e19d8391161606f436085a308ca0cbc36686e11786144c5fe4c2f8d8e2f0c3704c0784424b4a5e1c80d10161fa482f92952a8643c258ac3e3006d1f763f8870106761b049fb8c0707223e6c3ee85d90c76190c5e1874709f22c52603c7010d824fdc6248c0706761fc4a63863b219230cc7329004980f1c0436093f70fe20cec1978c490bb2531c31d8c2f2192319c6198c71200a06a427b822303ce1ad409894768fbb157c3ee8c069823195c9dc85908fe33b5c3f882d107223044616934d2abe2fb276bc7f105a25424a584cffa90e325a3f8c7f105a21c0419d834306821b04a0d81bd0b46169c2dc85b718ca053476b84650b4e4e141c888f129c200dc2a9857708ea2f7c67f8bec9daf11942ec8923186a) (ReplayFast.packedGroup 6 0x1c40368ee30b865642036c071119202f44c2806500da21842be81a504db0524910406d8c0e019403682991b6101b64df883901ce038c034806500b605840ad815f128e1b6c4f685c310ba09b41388dff00da4042038c607017a2614464888d01ce03940718069140201c4209857d06de1b6c4f685c31416217434e86770c0640fa209c0e701aa01a403283ed09da118a038ca01137e039c06a806900ce01c41b7857d07da265427684db1f6a14ac7de40719402039c07280e300ce1b6c4f685c31416217434e8fc280db104c20a807100d9223607380d500ce019400c802707da265450084ed09b636d477483f30522098c76f488780d2019c7878ee50c163c1a42eca0b0b5a26fa415c9370b5a252a303c6071056248c35d86b901ce038c01494d70aee0fb498985c1072223c41c5839312de217444b482b8c0e1b6435d86b901ce038c014882b017a221c4be857707da4c4c2e0839111c60e2c1c9896310ba2232443c6070db220ac44380bd0c5e2602443c0e701c615dc1f693130b820fcc31486bb0d72039c014838b07220e4c4af88dd110e21760de8853070e0adc242482b923251f41f9862912291bfea56891c8c0f1b7436280e701c6019401280190c0e4c4c2d385c10dfe23ec491890b125215a4415884102aa36dc109887e9057242c2b486c50d760194012801910fe207c1098397073606844d388fe8dff039c0718607262617042d386d90dba1b1435d8065004a006437f882b10ba27cc49f89a310aa15a443f881f04260e5c1cd81a112c6269e5eb815690bb4c4c2d389a71096219c2b48c830cee21724d3c9a70d8a01940d081311bd615a4a494deb8c6e22d24d3d3130426169c362887f1096088ca37487f8ad213c2415c6ff0c0e4c4c2d386c500ca009400c81730aea055437094231b6d1bfe07380e30c0e4c4c2e086bb01aa01944d586ff1056218409b856b1b6e50f475583b517ae08a2415c0650342088c91046ff8dba251c19886d913da282c98985a70a4a1b14012801902ae05540e5822302e6232413989a710fe0d5437f882b295a28024d3c9ed1416039c072806700ca280434e86771bd521fe05e89ed1416039c072806710fe280434e86771e9921fe07d81f304361d34383912f00ee00140b546078db21b74362853f10fe27b449189470662282c4d5806900ce009400c94d70af621840aa943d0c0e273c98d92208c0f04dc2d58bc109ee3a6c75b86070f6d21fe29f85530db21b7436286bb01ca038c033887f11f6242c49489190dc251f4406857b0f72269cacb83b111fe0e6c450836f2591565e98d8911292316ac86549a792164ed4a48487f8d8a154c37080bd0a7e1b6436e95970c5e21fcacd89cb134e15ec4c049a7901a1ee44d38bc110b9566e29f931b071625a243fc393004a00640ab80bd01c6035443f857b045220ec1b7940eab2f02f44d1897d0af6215487c89c707160e4c4b1931b111956560d381a50446055aac9c5772831564603480672b1f3e9c2978faeaaff019c35f86b706cd37e66ee860b1bf14bee97d8078aafb43b4ab6c88f101955ae95882b72a815596292882d0aaa26aaaafc61719554fbe25493eea6770bdc99d555782ea555a021c0f700853bde07a8ef68aaf05e42ab51178606445a894c05f225149ae0fa926aa85b017ca16555783e64e7aaaac7590e1201d40038278a4cf05ec9f7843f21462004009800524cd4cfe047933eaaa7012c875554986560ca407755438092020aa9fc057080554de18593289bfb3aac6fe81771e0154d617682eb06520b22a98c5ab21cd548e16e83b307095236057948caa430134043551da7fa0cb2a8dc0970136168aa8bc54d25ae152aa86d03b088a384aa84cded1dad541635c86bb025d53be35d8cfca9c355e401b81410372536e284812e8e2f03dc38b54d18dba1532a66c6150d85531e2ce85a324c6083407754bd8db6188285bc6db20aa42daa5cc5e504b217e2a58d4bd059152be10281c8a2e307b40f4812522e131662d58c58a93f0e2c667548b806e06e4ac254878676301a611c6dd18452ffe5ff94a2a823097411c8c069d133a246e294111b4951de36c949ea893025c04c83869f933f247f082cf1cbd51061078382a86737b49ce53ffa32216849d7c4bf0b852c560dd8b14a73b14149d74cb991ca32e2544ca8927394ff6182830b0cd1315606b8c549be717842fc80591be531d611e8c74868f0cc41a353f784160722944c03125114ee67098fc127470a548004ce598fa0e2c6724db79b6e3a446d5817b1cf536e618186e30ba2173c0fa810304361d343a4874f225e36e402f816b00161f6a6dccf1527de36e29cfc11f02d529362b48a4c9b6f37346db81811db537360ba81771b994e5e18782c88553194c154539587ba120a9c3c0d72af94dfe3388668a6e35054989536f980e27a49a6c313050d313662685a2a62b0c5c34f52d7899210c2953c52f267d4a662a9854f188d49362408856a4670dd4510501fa0124074371901ea39f14340dd90e122d32fcc2d150e18b3a167c24281bb2141433e07781b78b7206dc2cf50c98d8e4dc487650c58db642de6f686c2a05716b46705005807a01da5fecbfd1baa4ffc7c34f23887a3c8a7cdc5390a7e08fa76bc6dd293d2f562b48bd49be7178433691810bf137b619e8dec98a7014c8e74bdf97be))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec0d58873029221040bd84f08357244407180250396071479d81ab2a0223fa299c0e701c6170c0348067004a006427f859f0d6a194436894170a66248c2af903b1f823c74296891511f620b4783814e905b3c7486c81dd10662102299d41709fe167c014882d0726225c29990d903ba3c74430883382f63e02416d4170da201a4033855f20763f0478e852d122a0e4c03384ff0b3e038c012882d21b2070c43b833b1e5e0daa416cf1d004a00640a7883503ba3e040bd93b68ca313fc32846b589fe039c07185c30b5a1946486860787162652299c5532aca158486c8860892715f4a6b4333910a20d44ac415b8dc220543ec880b0f8620343e484f918ae41442e78535011e129c89b406d9e06373c6ff40298c0e01b424989a710da00a40ad89c313aa219c27c905d18ae202c0d487c3218e252ca808c4882b700a4416886d01ce181c07185c3134e124c03686c500b6056c4198933109a160c370881f1906205418187d90ba2173c10a8219095a034439287890f360ccc1a6838b07410cce21c86df0bf610741b7940882b71b14199905d103e320c40583030f8614cc36d86b50ca2056a35acf4d127114ce40f8c8306061b1436f834d02b6271c33b89ca82b7417440a87d921e6202c3e184f918ae14d40ad838b23090cce35d884f06661b6c42a86c50d6e1b84641880d0ce219fc3e4885920a2105623286668667211440f8c57072e0e6c0d48383108d00a6416886d01ce181c07185c3134e124c03686c502e600a44aa857f08720ccc4a786e11016417c20a82378dc220543ec880b0f8620343e487b900b6270c4d889d5119a4b1c27a887f20a245d42e7813b0e8e14d4299810303e60f2c25781a91dbe08dc1378850866700a436286db06da25141cb83a7103e270c4d889f312ea13d461283330f6e1efc35a87c30bfa4d424aac065004a0064498894f06da56524a7c9351e1e24da498c0651c26019c7e08fb5203a207c81783b327462332014c17301ce038c2e186b901aa01a4033806500b600a40128019129e24c421c857d07da3f0478e8e132076436424180bf038a411c7388f3b01260f2c257803b01e607e403b87030f221cb43ed841904ea447a498c0e701c6170c362806700ca536405e86e11906207c4bc880d10162054181839709f2315c3e487c30fb2251478690510a6a14cc2e786df126217ec1a78e091bd1253e4e189330afa02f44bb493380d2019c7e0903b0c0626d436d89371f6a207a416c4930c0e01b42af86b90aa620b42ba884d21b25112436c49300da181c43685530abe15d441688bf125b2614426486d81ce181c07185c3134e124c03686b912aa21b44e1892d10ce417440a87d921e636d2496d4d90afa22fc39cc1490e7121b64aa8ee501ce181c07185c3134e124c036886d125a1b140718065004a02f4370881f102a1f6449981c3044605244a749338d7220d47e1893107da24ca7e1cfb50afa51a27dac0671f820d3c78e492d80da181c43686df12aa269c40f892d072e3ed2496c60701ce038c2e189a7125a0e6c4ac88471e9b0dbc9c1492d9e9a24b27dac0e70c0e038c2e186b90b3a1aec03480670052009400c8381106a053c291858307da187c4b4c663090921b6073860701c6170c35c89550b3a3b944d3849300da1b1435b8029004a006436d8f070dc2320c405867120be25a441a814f0a46160c1f68485256221b24b4c9a71e9a258ca5689689e9b0e2c2494f2f872e207a783c0e300ca00941b68945074e070c1118149033d255677280e70c0e038c2e189a7092601b403280251e0e3cbc36d8f4d06da25141cb83a70386088c0cf838b026225644fa89549e9b01a40338065004a00640aa85811f823c74709903b1d8a05dc30188549e5f1ae47978935103e0e6c4aa883528dd3cbe35c8f0f126e207c1cd8995932a2562787c6c51dd13c1e36289c313623ba6ab686e09dcb039c30380e30b8653f24a2c06728fd21b61c8839310d924ce4999421128921e61c5839310f1385603480651c16182c70a4edf80ce01946f48f2f00ee07348bf494f834215f44a74eab829254e26f5c38b12b1269e24986071bd6270c4d386071bd6104c2d384930d7226526f5c5ad0926312430385ad0826169c24986b9106a1ce61c9889c8313157ca2588150e7206240998db5913a20d4624c38b12e906260c4838b042e25d441a889c984b01942c089b1258e04c409c819f044622724d3c38b17c1265641a9444930b0524a22449380da181c486855f01ce038c034806700ca170c49485ad09263c547058fb7130a2104a04817b1eea22841df82951fe5261603380691f6e3c5440f9011069e0db447d44938c0e243449485ad01ce038c2e1806d0abe019c03289851f8237a42498eea920b05ec2e84493921a14b449485ad0abe111448284931082058447d8c830db617fc48c4493921a24a42d6857d0926242a4c2c06900ce180c48c861f12bf19c46414915903e0d3c612944a91e30d3c781406d80da248a471c065026204e40cf8223112d237609c813b111b03ec10d915300ed01b6303806d137e26ac27a956514162174249885d01ce038c2e189bf2aca26ac012801910c205542c081371d89124e24984158d8a01a403386e90dca0e5c338861f28fe1b7a209cc490b5a16ac4d9407190ce16b4426406d8c0e039c0718067137e) (ReplayFast.packedGroup 6 0x19c411b43cd84de00a400b805b027609ac2a9944b1016417c034806706de558462485ad22c6320c1cb867106d61afc3128be484df0624014801700b604ec13580e701c6170c03383cd06de558462485532896202c82f86cb00d2019c2d6916319060e5c338836b065e502c13743cd84d6154c07380e30b8605cc0ca819b092616b44af83cc892709ac209c36d12950f3605e806700ca16b464184131dd63d2c6f483cd1d35104e034860b1c2a3dd478a8eb7079b03ec403803d24310cce3848076831300a400b805b027609ac2a9944b1016417c05e86cb01ce038c2e18069066206242d69163190619c40ad823704de0d3c3058f1484df01a40338fb71dd6181429686f4846f154c03480672ada08dc457897d0c4a177c321897a846f01a4033857d116a268c31285df0c8626820c4c029002e016c09d826b0aa602f44c4818910ce06542be819b289620343dc89b1258e04e444e80bd0d960e2c4ba940501ce038c2e18413046d06262a9944b10161f0c36580e701c6170c0b981610b0209bc0c484132aea2752137c4f309fe104c29a426b8aa6512c405905f101a1ee405e80e701c6170c1358165131230942be886702c23c0c20984ff031109ae2a980e701c6170c033826b12965584624426ba896202c82f806900ce16b48b18c8320223ebc1cb86710c060d8449f86250bce177c4a1893b0cea08d63218b4482cb019c2d684f122c504ee02d80170aa6243409d81311386039c07185c321da0e2c406880b12b21ee482f8393072223540b28413190619c44dd92dd295a26e44da81818bce4ac20b2c88512b2506c19994ff133904ee00b805b121a02f44bb89c30aa6039c07185c3030204ec2be8165133a26cc0d5d29721d904ee2a9884d0276508c8764181817a25dc4e180e701c6170c20981650b0213fc30341658d8e154c2be899d0c0e13cca1d405b80b626fa09dcdad02763a4c0bd8e7c827705dc0c08edc80b7217402d80e701c6170c0148923027605944a3943d02cf019cab0416582e6056e1a6836e827704ec9c189468277248c033815a80b7005c07380e30b8600a4033886100b6065442e89230276251c0adc367067650f209dc1950262154c0d58a0b13ea09ac1a7959080b7218400b80e701c6170c0ad85531416217449194d70afa26ac328826b107202f4034806700ca016c1b689471192059c09d834f1bd2237474d413b82ca0cc427a8d0d13ea04ec11a426b89ea1b4429a888f0f8908d60b3888d1c1637a40b386d1069e09bc1359163280e208c08184a910060f3488c415b90c2005c2a98065033e084c42e892302b606ae24989aa82b717443ea87b911c64b1a00bc0e701c6170c032815b002e06940d589bf10c215846fe41ab80ca06940d5884d0aea37f20d5c065034a157c6fe80712039005e0ad80e701c6170c03480670356005c363873921da202c82f86b50b5a458ca0b903b1f823c7484a8fb505fe14b4301811f03fe05dc0b48235242d1ad600b81ab0e7243b440687b902b6039c07185c301aa019448687b7082622fc4ce86b5109a36dc09b82290716145c0e584f306651ad603286b48f6f02f4034806700ca40ec7e08f1d1c263b14641881f0c0612dc20e811f03fe05dc3cb90a302d51ce600b815b00ca157c2ba890d109a1ad60d083930446221200bc1ab01ce038c2e18017137e16b4a6b89230aaa26ac0348019004e0fcc4ef88c904c6094c7c9852b1dc1005e0d5815b01ce038c2e189bf00d2019c032805b0b5a1b44a0b903b1f823c7484a8839007a14b40bb811f10c206841098651135622fc4e785d10faa1f4c3e4905f046a41448ba91630796005c8bb46518b5a1744299c88f0fa906ae0ad8065035606841098a0b1386157ca25880d102a1ee43ec85d1082622fc85e89b08357270c03288670ac20f0c6db415b804a00640ad8929138606ac299873910ce053c50589c301ce038c2e1838b289625d440a941b0fb2104ca0b89051e3914ce2af8a0a8357056c4e18131185e26c496387bf102a270ca258a0a831b06f4a75415b8262039c07185c300ce009400c802702b6055c0aa81cb02e606ac2d694172aca3f0478e901d031a02f47c080fb0a663ed417f9439248640047cc825d05960b8c4048e708a6716b440f89f5135509b6079803b238106ae012801902b605540b98157039604c407380e30b8624344ce81ab04da21742b486c70dc2203430387b929fd09b607380e30b860194a2689bf1262088c49b836d034d06ae07380e30b8601a40328413136613dca2689bf2076145c36390e90f6e1ee4257905f0faa1ba46dc8d9c82b7039c07185c3005214cc209815b121a26fc0d5826c89e323c47d7426d84da207a0d5c1ab126e3ed4136c575125906ae03381ab04da0e5c1b5833b1bd509b640f857506da21320d5c06900ce40447d7957f0c42180c4da415b8a66104c07380e30b8606ac0ad80e701c6170ca0b806709e209b443085611f823c740bd8f81077e379c80044f180d23c0c80e852b2021056e0d583930da2157c0338fc11e3a01a481d852d122a06ac07180250032056c0a781c502e63cec0fc8123223e1cbc39e924482b71b442af80671f823c74034903b0a5a2454a0b814909e205ec07d81f3109e157c368881f05fe056a278c55f0da213c20d5d4170da2019c49189110abe13e47e08f1d122a)) (q (ReplayFast.packedGroup 6 0x222e2d288950c76163c1c993631115232e2c79362912b163c1c993631129163e421858f11960e2c4b648cb8b4a192447748438b4a203e49086491149163e749858f0b4a037406982290136026446894492b06088436086bb0d7e0e5c863866f1196238433886c718ba1b9c2a9882519fa203c1c8884291df0e2c45648439086417448748e18b4a282431d89e491971694477863b11c122f646588bd0c922772465d3730b49163e06e80d3045200ac9c2858e8b4b0374069802b119648ac49389d3270a16944d7858f045126be4329385135e15ac04a80971cfe07947238217113539fe9c2802b00360552723c095012e07947488135113516969c2809b012e160429d853d0b49249e723889b1cfe249c9b192171d27560c1dc887c9cff23d41c889269c8f48ac432821701ba034c0e582291196391c0e588650056006c04b8927029e04cc73f4e4790ca085c06e80d3039608a4723858701c200ac00d8589124e053c0998e930b7a14f472992091d21391e0e5809b012a00ac00d80971e4a053c723522b924e025404b839326ce226a910c467250e163290fc2fb225121ae1c9886a9f0b1aec35f861a9d4b48bc3354e9782ee3a926f0c1771d2d240e14c82a1053e3e12424c3ef1091232e4818de11196487c7e751438796450a90fd0c701c2037c34d5217871625ca6f0c8cb1206431c07080df01ba008c06989f50d36187a481c903140918b66f0862ca41b1aec93e52098ad626ba465c9e1119618fc50251db8132025c91a51c781360264336518f8136025c8c785a0a38703748e1936b0b85470e07080dd0b8146962908406a287018c07c9142a32f450420c4c498f3631228c7c09b01c2037404b91e2902320448e193cea2ef102c92584a2a2a700d401983448fd713e423394f90fd6195a89bc1430af2069288cc22302924b52882d1050566567a882c037038256123f8c1bd0fe207a41de8382a1d3178401982b706864ac49118387098e070424150c78132026c9115095856e372c849c2eb021602fa834c3170cd140fe2639206a077136c536502f8c522a42808c11f040205aa7f5c59921253f0e08f816c9f8306f4a804fbba38e124a7dbc49d021a3ed625d84ea9f670adc3414f938e0601d27c5c4a125053dd607c8493091e3faa7b6c1ff273d3d3608a82ec94e715d45394f4b95d604dc5684a85821a041c2314a7b94f62a1249dc1051275304636d836a8b27304423390690d5e164a608c46718213cbe2f386689e2b11949364f0f8cd224343124f0d8a7a427a783c3dd0b2a122a775c2b3070d3b9600f920c9dc3542401b4edf899a54da766c47928a53a6e26684c524d93a1610694409cfb14149ca4e3b83f207c40fe8edc9c2b03f415086a71261382e11c92809bff257c14d94549bd713f4a684de98b5636726f3c4f92711196633a86589b9f543c1c34db985fe09f26dac60305fe465a6d6c4b728ad3436295955699f303cc03c4c4983ea040c3924c2f86220b22612cc25053a0a4c7cf4c259f160a5c7c346ad8b56417c3e386ad0dc92fe65fc8fb30bfe3eea5fcc6030c0240d2316c62d1c512fae34d921f0d392f3e0108084972b38bc74281cf1d2118b674581cf1d010956588862d17362eac3138ba284a32e6c59b8255163d093e1278251190d2c465888bcf173218bc5ca4bcf8c5218ec5d04b118c6e190c3248d788c5b18b46c186331af518b6316863f1b1919163228d8293eb4d74077495f807e257a4efc2a100f9272e01f807693770c5c34d49b9a826061c0bd8f00936b0a54aaa49b385160a1c1ad90fa934f00bc20249a3807602824d0c12302d5267609181b085771a4c15d8668932b4d3c160498984160df492b49858b0e25f626293d492f707cc0bd888c92f3161c0e24977859e0bc418f497583ea3b324afc29b00e925662278e0692ab0f2c2578418929f00ec03b4945897651724a1c38b179d20eea07883a927f02440478e3a92770bdc882933a8ec308bc16687608ebf388c70e875f1c4124de01a803317f124ce0ba8e2492630bc4192492d8226495248acf6d2af52436120830d0509242e9fc804b01b20202482c4c307ae10da47fd28f083223ee0078015232923c62d1859f11c70f445f9468f89721a3a46ec05f00c20d5246ac4790b4516be33d85af0dc9233618a828a917f167c2d184c507a229e4ac248af81fa463c03c48979016512a132c05923b60992442cb1117da19245f5487785020972436c55f19f121762f4842b0c41216635e859f0b460f7c5f94851a6be1ba2426c4c5090520e636086bb0a9520ce240859c905b14242a647c586da088c1e347bd80b225023dbc5550fea1ef485e47398ab255f2398c2f324551bfe1a485188d6b0af415782208ca304148e5460780ba4692302c11300ca083c398453581320c340774493895e0f2c20b4413824207c40d843cd83f205aa137c201241109aea279273100d08de331946a831317843344165826250120adcfad069e402209dc0fd00f1016e2d385d0802f00a40348067002e154c02d813b2896202c82f8189125216b48b18c83072e19c40ad88fb06d61afc31286ff1231056e0c480e701c6170c00b805b027624a411b85532896202c82f815b02c908de2a9944b28fa20343dc857d217a242a0c4c1890052005c02d813b04d609bc1e684130aa6512c05e85ad1906) (q (ReplayFast.packedGroup 6 0x4edc17e8e272a73489c719553781e204446cc81191c5a045470d94ff1c3e090c122803501b610dc2a095238b9a38baa84c4a7095212ac7158e291c6239cc48254ff82f607cc148942f29fb3b7471254f982f6385aa75c2f1059a37faa6cc313006204aca6c86c31dae1b6414654d980620c4c3079297051951f63c8929720c6414c71485fb28df111420e5469895a38b2908c20f0cc64842a2bc37d041e0c3c1d8459786fa165c107830f28ae0ec2a2ed35f1c45515e9ac86db06ba184436154458222388ca228297053a387ca26ce2522423872a22c10f1c36044c71681111c4601fc22c8e2f0d4e05f45185443a84e38baa20c64f059150ee25d8dc6a847004413c541780ca0444077541386e2502e0e581c2a81307d417a87daa76f024417d9144a413031c06684a9094e12ac2568e291c5638c4719809b120a3b7c9048e22a37b0bcc17c8e23237a38829d1c4c10b854bce8e292f2a713019c4af80751c3a00e411c91c5006d4e0e0ff86f6a6e7133434d487590ea38929b5c04d087638bc21c9255010d4da608793111b324b7414d803f26294d9e14f803f24fd4d7e1d98e24a6bb4d4400f845301094d4600f8035048a090c9a8810f022638bc93e8e2ca6a311642a0842f01b60212888d09b2221181625a86051c614cee1a78f24a62b03fc03c53139c460efc712508d809a423471252dd887e10ec6cc908b1c5d4b269fc8e1c9ddf1b0435c85fb0bfe3bbc714529786b23892943c3cb1c524a0622985a4a4af0244a2150af822642bc21c91d2a15f42bc0808e1b23a23892857c6a306020a5c92b90aea4fb173470d52578c1612dc8a09155083200542075255833a38926d6c10506020a5421f8dac928b126c4a25251820207dc1624605895e12a47158e2d01361812925d24b1c42449c3ae878d0d12193c3298e2b21671664859524b8992083c0329305021e50a470d52438186180414b91270eba1e34925864f0ca638ac92190b2a4971a8c14b802305e6489425684b91c5a38c492580070466388418786051b3201e4385876f0649492e3518601052e0bcc13c9155215f1dac19242c58d46180414b82f324960244047800d1c423864857827906fa0c3c165875d058a1e343278688a4970bcc03091950e46452411582330fa20b2c710868925c2430c32783792a8d243e3008957121d490e0f780cd2486133c92293111c3607c40fb924aa48b130c03486a30c020a5c17993051c42449c3ae878d0d12193c24d94eca487033471686511c52490c922524b9c62166470c524587ae130c35190810916123432784e1244a1f443d95243a48638640fc8e16a487166491ace31242f080470b4957800600344ab52098bf6082426480690c2e387c17982970046485c93c80ef1c5a043c6cc844b248638ac9049234a487024c253871aa46b132410480690046485c077810f1b32185c70f829705e63c348c7922b9c4e487e1da8e24a42f185c70f829705e617ec18b83111c4e38840488233224e46548aa876b241247b471686a7094e0c847158e25059a3c3470e91d1231e3662904c209099210a42e151b383fe385a8c7ce17262e46ca8b5d2271c4e07ec34b8e18a2a34d64710477185363872328c2f70d4a04142548063087a194499d82a1052e0a746cc8e251c3e38748e891211c36389c0fa877125ce0f2400783cb0e4a469c715878d0b9612349288e310c9e2fca3b8c65126760a7470e82a11b3238948e88e1b052e387c8908e2703ea1a9408282f706460b2c25480630f3245043e8914524a202443278e031c4119462ff843d05ee1a94254876b0ece1dc48a0879d0f6a4b9c20e92510d1a19441e483cb0b5a193c2468e2b17e638c282ec31711824c52792c3b51c4d3b761d98e269d270efc70d4e7f80461a843518e2d1c460c244024a57815e07b2269c4d30ae2295a50aca150ad2286a2a0c5410a761b0a739c5430a8a43ea723ced90b8e3b726e2cf611b8a05fc7694ddba0ae32ca6eac17f030a061c7394dd381f645426e8cded13d12e5636e854a94130dd415649f582f605ba4f5c4cb2abe185c01a843693cb07cc295816e93bb008421849af8122487a4c1c059081125b60799368925f015c0ab492796620e2c5aa490f86020a6438d490383f2428c3a0816b0b5206c2477ca1f144e04e450848e1a2d61382468c4b92249233e896942d1197004c20b48c7918e0a641498dd4918f3e1c14f8ddc91831afc3308e04917b0e6ca0348b18b82463c07748958256070a440c8951206220444a89031ba5225614e829f0526376a440c2971ba109ae246826a90eb04440ce808890e304442d2c04d0109163e27e953a8047169445e8023218e23441108870804721d42c78881112a431c07080df01ba008c0698451116227d434d8fce912b025404c82e905d6222c07080df0136230444a922f1f9d225604a809905d20bac44588949183037c01682851162225622988949163038406f809b013248bc30f4895878a069a445c09706da548c49748818b4a2304463863713d521d62d288751306192445848758b4a193432388c690e321d41c9887090eb220443a480f89b617522acc4f50ab2145a2c7c5a50b1e203a440c395119d21ae6fa8b948b1f163c2d280950056006c04b88950c9222040aa81e510d521c61c888709103169444a86471116232c1c983f31101) (ReplayFast.packedGroup 6 0x1e2488b428b82f6386c712931700be0a2c07e957a8f1b14bc20e428b840e389c18182091c6212e41028e19011e07bc392878d040e389c18182091c621b8c25c828b0d1a1a8cabd428b81d603a42fd85ff050e4bdc4d98e29048a150477741638ce20d3406b80e9050a243414582391c42387404882fd1bfe23440b18d989bff0d344868e2105fa02440748285003e07bc06b8e250de60204042935d033a10e47148e2f096e14ac46781032af928267128e1d05360f0471148cd83de0c0c25b88cd0a5e38c41068e1925fe023c89448cda85a44c4048875f801e388420f85fb26b11bce6cc80fb1c4e03a407180dd0de638cc3af88cd053e3874712823927f24d54a7f835b06ae0d342fd860f1c521b0c22292431c62083470c919b0e6e428c3cd870925e601dc28680090ff2106471684af260523363af86f31c66366407d8e2703de03ac074805d1bfe0d343fe8e1d007e2334142890d00ea17ec30a861704563884381870721f638a417d93b722b249fc25a8e2b1c623c1c106864f141238626ffcd9901f607bc0758dff1c3a00fc8e080751c321c0c106872d1c6227d4292852f0a5254247144dff8de638cc6cc80fb1c4e53fc7148445248601f47188703041a1cb43b4d19b1c311d7e3798e331b3203ec71381ef01d603a471182a105860d3489a878b0ede49bc3b48371059641ac34e869b1c42185c32783751c521d7c70c9243041a38c2161cd990542389c17a80fb27f2387401f8dff05960b34710824120c6414c1618e290bf6198c93f8e2a8de7366407d8e2703de03a492286f31c32083471886e32212388c35182a12b4a44e41a6876b27f21c1c4af8e1ca213366407d86f31c32083471892451c4e03a407180dd22120a7c70e8e2504724fe4921935506b60d5c71486110d8604b497951099c6212e4884834d0ffa3874892d1252b4f24340488e20a213389c71886e301f607bc88455a581f60a84884d109074953fe07486172689490e07d81ef01ae03a4222852f096a1e5417a82fb1c46388416e832c8de749140f78d99011e490c71485ff096e111437995a5053e08e470e5243842606a4108808f248a03ac3388d99248600d41228239048239cc70e8437053e186489290fb096653fc7155243a48a03a46cc95a5095a12cc7168e2b2b4e490aad4c6a30649569e1eb80eb01d2038c01193f900b216fc22789411bda184476b842eab4b048c04781ef01d21c7a922c0eb01ae03a40718d99018a0bf418182f71c42389c71182412756082c70d8e171c3205ec1d792439c3a00fc14f91c1244b0d3414243af8ffa0ebc99251f580d2008c077930505de0c4c1848e211c3e388c048823323ea09e407e93eb0eba490c3c6844b244a38b432992451c55568e07f860691a3081c1078e1b11a238c20b1c01f010a058c2298e2882c7007c0428439010209047108e3305fa024411c83130bf612dc0b1841d1c2e05cc8468e1b03e650b408081031c4638b423083b30345058e70b81630a5e083c71854ff8cd23c1a0b1ce1d1c2e14ac717852f1c6208ac0168027003e03bc25f84c51c5a38ac0b18d9924aa02020b1c3cb00c600fc8d48e090f26058c37751118482388411c8e1d005a009ca7f861724ee444471454ff8482388411c8e1d0a4a00d401680272b4238a42978e31099a426c10794ff28c24e8c08d55a1899610daacec2fd1c660bc4711927729fd4d9e9b385fb11994d9e062959d1c461ff49b38e1cab3b0bc4acb559b85e20bf47118e33023213048da5597921a3882acad08d02220134040808528f604441b68080a0ef0f2c20c4bcf88ae2f3c83b5591809a0202abfc4571c5955f63c08e2caaf70efc71151f58046180c3008e2923ea38caabac5fb061a38841838e23062a38cc02f82ef268e1f44aba86a30d1955d607680e90dc6551a9c5c30d1c4202441838e23062a38cc02f82ef01da03a408284ad0d4a1c9438e878d0e7a1a2434686530dc638ac71885c50b0e166470c92ff06ea06ca980ce330d4a12b408285fb05de14942148e1700be07fcab28e1f061a184471093470fa21a2434686530dc638ac71893010a7a4e2aab2c1ff00be0d3ca069145229e4554008827ea81b002c006940ca33314942fd8439085238a40319198a71710ac9748e330a4a17ec04882ef01b2166470b8e1900be07e4ab68e232aca36a45f98e2d0c9e1a94082938aaacb17ec2cc8e192ada388c717809105de03642469565210e38b2ab6c2ef060e0c2470f8e2704660d3ca9b556583f2017c08294990ae64cfaa9bc27f0e664f32a4cc6a529314ba671980d9095a12dc25c8e2d1c5238c42149086a4ef024430b8e2900c603c406d80d701b2034c93b8d990226043ca0b8e2d1c36388c25486a705e20b3414e9429229149de30b8e290bf603c406d803f088a0a7c03c927f0e061c2c715915924ee1dbc71182f1059a4ba4190864f0d4e0f44716849b090949de08c8e2d24ee12a42568e290c2e38ca93bc1191c5a036c06b803f0bf654dc71492770a4a385c29795478b8638c2a9bc1151c36024430b8e3305fa449470b5509a50a38baa7fc1111b32045470d81191c5a03c406c94ff1c3e54dca848286aa6f03c40888d99022a386ca7f8e1f01b2551c7149537050d551e08a8e1b022236640bd81f30122017408c8e2d01e210fc933852f139638c438187070fb6)))) (q (q (ReplayFast.packedGroup 6 0x6741e691f8833b058c70f82ff04ea09c47138c551b4e06721e6c1631c3e1bcc717931705320f3400187688de709ec2288e2884f709ec70b42a78b9638c213dc07b1c5a12a40b18e1f03de0a9c71786f31c36040c13d852f1c62083c1068e271c324bfc17f834f011e44a40b9817b0517366422f80d7011109ee03d8e2d0de6386c08184a902c6387c03081ef01ae499c6cc88751c4e082c70c808f1b6a0a2c99f91452282107421c827a851701ec71686f31c3612a408192671b320a9c71781631c3e0bcc711845f00f638b43798e1b0952040c9338d99054e0a2a6dac1630c06387a43ac07b1c5a1bcc70d84a90206058c70f82ff0c065592379c07b1c5a12a40b18e1f211a081410482071b3238647188e2701fe14bc40d42a780f638b425481631c3e14ac1538e1b211a08141038d991c32389c07f881a854f01ec749428b90ea38ba03dc07b221109ee0b9808880f7058c70f8299054e03ec70d8205040e385c70c8e27069e09ec145918d0e6a428c003910d0e1201ec2fd8db884f7058c70f86f3054e03ec70d8e17041238c41038e2704f638a407580d7262e233622a84ee84f70d3c14c8603088a14bc6da801504f50a9e37981631c3e0a640f788cd1c52180c22288ff05fe389c62a82a71b4f445403e4c55840e53e470d48cd919a2a7e07580d709dd0f360b18e1f05321e14718844d079923364668e2b0126058c70f82990f0a38c4379843908aa38bc98b83cd80fa1c0c383872d259a389c1058e171c3214a497f83cc919b113c4664769a62e058c70f806103de448c0478e1904161da2487c2990602243a468d34f05911bce0b18e1f0532031c3c28e31096238ac379843911991bce06387851c6212d471486f30e0612c4715807d262e1154466c49b18a91e160b18e1f03de083c1048e170f0a389a3b4d18f1c4d1bce88d872d019e058c70f86f30bf609e413e80111c2e0d3c7138207041e386c7188801096214942948e2b213e115471746f38e5a031c0b18e1f03de1da471386f31c62082470b8785a4ca386a3b4c2070416083c70d8e1725fe38c440084b10a4a241471546f3818e033c0b18e1f03de12c4715840b08aa463a20dc44b222d0e9608080fd0713386c8468d98854f07bc105820f1c2e4bfc6d38e30853f0bdcad4407b80ea01ec07f84451c5a16fc714428b840a385c88f8e18833b081c1058e1b0ed2385a0b1c29f1c2e0a9c719819d1b320e2414581630de5067606b819d1c52234420d419d833a0a9c71980e926ba0a1caca86db0c22388c3518e251c660bdc8468e1b069a0a7c0f780eb06b20d5c71383d90d8644e43b38785074a1b8c718854308a610ba20dc19d069a423470d82a71c66385caca8e23020223341d7d2971c4d0e261538e331c2e0a7c0f78d9905161bcc07d83af1c5e48cc99b90a30e12113403e42a79c2e0a7c06b80e907120a1420d955f069a38a44688d9902f6386c71282050412081c70c92ff1c62389c153826e8713035c00f83890102495454f43898712366470b821302f60ebc71781a11ddd0e2611c82411c42090c14f8e1b040a081c70c83891c4e38941ba83bf2221445e2558606a223388470e8e2305ca0b3458642a78e5e1cdc89d879b222208ac11c82411c3a388415382cd2af54446143955f0bf638a425a84450f191bce70d82071c4e082471882051c320a7c07486f3050a106c1a68e33223e1cd43c591168de7386c1038e27040a386414f8243048238841c48375043e28821d7cd99053e03ec0bd83af1c66106c11c8e1d007e01d4381872d0de607bc105911125fe05aa1d7cd9902f603ec14f81ef1bfe058c9218003000a00fc8948e1d05ee0bf43798e23075e3882921c17b053e058c07d81ef248601d40059356a4870a2c02e829f03de03ec0b191c122463864181820b1c4d48ce6cc8e2f262e14a49198e30906303ac06b84591062021254fc19d211a0db40d1419da11a386c14f80e9050a24341218e21033a083c1068e271c3207941c4837503a22a7a0cec0e9050a035c00f80811c4a0674717908d1c361724718429f9c2e03a4922834d2486366414f828b02f601cc7198e1b141208141048239268a4bfc718955f0bf638a4137852f096a49fe39b879b0839491606b80e9050a007c11c924502e602045048d98a48b03a4142829f0472387414e8e2301d20a14486823905d64eea921c0d7211a386caca8e23053a389470e804b01020674898ce2f0f023a4e2e68e2c853f3664074829f054238747128e2327f20d6470b86f31d25106e07482872abe38a4142834d0bf607bc898841b27be366422292331c6212d470b852f0f1a42940b75233841e082470b86f31c35106e70b841b0a5e38c410782091c364954379441b81d20a1470b834d050e17ec0f7816f0e6e428c3cd870924aa3664222807b0012106a898c0e9050e557c7148285069a17ec0f78e2f0882385c295816f0e6e428c3cd87090836107400484a900f638b4884c7811b313bbe6cc81ef0472387401f8a091dde389c103820b041e386c70b92ff1c6203ec2948075222a05aa777cd99047228241208e2104860e5c7778e1b040a38641c492329ddf0e5c3798e1691a305ccac8428b91a2387c1458e169bff12dc25c84ad096638a47188e2d1c56115478648d18c020a6470b830102f6386c10482071c62389c1a7827d0eb2) (q (ReplayFast.packedGroup 6 0x20143b492e8a3d700cc22c84310bf610bc17c827123d638c429e8e2f04f636648fc816d262e112471187352146496c88687091c3e01dc003827ea3f300cc22c842f23d638c429e8e2f02da428c98b84490e1242ca8f5c2710066116421885fb085e14242928e1705f2047410084ab229e023ca068e191c3e04ac30c445988721164851870908a636648f58e1f24b6388c8598451262d42ce1d289de9e0f00c425684ab1c6638c498591f9067e42cc783812ea4b700c403d8c55060e4bda8f5c4531b32116485187090e6a443421c82f923fe47ac71180c718a947ae21c82f9053247ac03c51ff852a04ec8f5c00704ed116670b8459040207cc7188e1b211a36648f5816d9c2e0474292853d262e05b222cce17023a05c40b48525079a36649429316879b423422c83cd1c35315670b805f05f204740198c5506160c1c18483051c66387c7138e2103fe02448ff914504e238b498984550c02452c88684570e6a366498b925aa62710bc21885250bf64efc399c7332295315670b82f9023a0094015807b01de2014a0b80f1022a38b46cc8e1b02f607cc0b491292146000c3848c54a5ef3bbc7198617050d4b36183927d806248928ffd12f22aa05c48ff914aa4ef453c857c34d05111d0e3a1878b069e47c26cfc3a50c16367c70e8651215e38b2932c44d1c5d491603d91f4a4870a5ca2e4301894a047401884cb099a131c7148e311c5616249e783cb060148ce03d82970532388ca0b8d98a4330094015807b01e209c407784c11c5947ae03d85c2a2bf0e0c16446198c221864361430188de0dc4a2042f985de00c417c83010509454671693110232044c70d8e231b3205ec22289de860347ac719915f1c520c0417c80cf023a00ac03d834d067e48642fd860f0d221a7c76b850d1c2e1714718826f24ba1cdc715879b0cc61e34710843d22a238b290cc2f905de48460188286a3d70be41778031050a0c0c8f58e26a3f300cc018930b0c2e197c19f91f8a2bf0be48af83af067e0c0417c803306060bec7198e210c2e19848fcced72b4147ae94b82f8a2bf0be4177803105090c0617c82ef00620c0414250a5a79e38aa180c2f9060238cc18183ae8f2742940b8430185f20bbc08e80310602130426584cd098e38b47148e311c561e4c146834d222e385c297826f214b42942495117887e4dac6cc47938602132c71484c71c560f2c2668e31098238b417c80cf023a00cc00e8025005617ec21e84190f261cf488b83712af24f3c34f812d1c31445e18085fb098e38ac2668e31099638a4177811d006201ec1648e2105f6389c1d8834d24ba385a180c2f905de0094015803100f603bc18082c91c420bec713828724ee5132180c02b05de009417c8033003a00c4abc830121870a1c34fc60f29990c06019837105f20bbc08e807b0a1a04b42848e1709163864715869f0bf6185c71488110b8a38c217cc2ef1c3e0c0471991170d36387c17c8e2105fe389c861837d006600ac012801d2af2445c1808e3300f6457c71894db237b48448c6c50d0b89457e70f82ff1c4e0bcc711802b222e00949968e1b22be172c71650c39c3e0bcc711807b00560bbc88b82ff1c4e009407782f91c4200c419590c2a22f009470f915f1c5a0bcc71182ff1c4e0c0471984cd1c620ee488b515f860238cc03d84c123794546acd82f91c3d45261d98e22a2630ed470d511f9b32423488bc5cb1c3544461a794fca2130c04297860b2a6d3bbe25684b7096638b47148e2b01362012749c17b03e6047400292ff281647aa6dac1ff0e0e017c13893b71c421c0c3c8800b00261f6c17f82f51c3e388c6da8d9926b217ec30b87f91c5136d6aca890c93d707fc02f827102f6240c6da87030e0e1e4439689f502d21494005801310ea38cc4f58e2909521fe49db85fb22a136d61388c55889601da481c1ff00be09c40018009000a00fc0b48e1d0e6e44bc9aa879b0bf61fe471486171c6621d62568303228904ee14a813a9063132c03d830b0046505a3c2d427054d1da6185915e8de703ec0c3807685530bf4154438981220b348a442938226421a145d42d082d09ee1e784c9211a386c217853d226109d603d82ef05ee505c711419d9c4e0edc712416385260a5c70e90851c450326886914a80f701ec6cc80c90872035c2d2407b819201ec2258e2c819301ec716827102c6387c06484ab1c6206746cc82990f09067603d8e2d0192129c71584ab1c6209ec714819d1c5e1164786419d80f638b406484ab1c62082493e40c984ea386c0648e27041e38c40ce85c91c5d06761c48d9924aa0e2414540c980f638b4138819d0712366413a8e1b1c2e058c70f806100f638b413880c903de0bfc8a2915504f638a41a7956504fe1494008883122520f360be8e2e819301ec716827104f638a40b18e1f01d6024c04780c91c5638641eb820b041a385c7138e312aca1494294842f08b238ba1c4c2751c3601ec716827102c6387c1c4808f0006002c70c820b1c2e389c0bd921924b50e2613a8e1b00f638b4138819d02c6387c0f782990f0a1c6c71882ff1c4e082c62a8e171c324bfc03e870903a2240a13ac07b1c5a09c40ce81631c3e07bc8468205040e366470c8e27011e0bfc38d8295262509c607f8103071106762fd827b1c5206746cc845304f638a407591f8833b17ec13d8e2901d6) (ReplayFast.packedGroup 6 0x6a40b68e2900660074012802b00f6129425780ef1c564f6433185c5876255e4702446f9c46103c2a58e1f02da38a470b8025005601ec1808e2708de1294254860501de4c446cc87ff1c3511be71183a500e638cc70b81f9011e05b471482f9023a01ec8a785250a5e38c426685c28603103c1d280731c66152c70f8e1703f2023c0b68e2900be0be4012802b006201ec3a1871d1036171430c873d0f3e14942978e2106e238c418082c901de193c3318e2b079611bc2c393868e8705b47148e17004a00ac03d84a5095203bc716811326223664a1c8e1a881f0e940398e330a96387c70b81f902da38a408e807b062e0c447138e21069e0dd43a185c5036612d42c3915d1c6101ce2a58e1f1c2e07e4047816d1c520be430584b7081e206471183a51b3e01cc6cc834f1262389a40cc40f01da05b4714854b1c3e182c70b81f9023a01ec18283091c42389c119956d06ea0d3c8848525103238c43aa873d1b3606ca207c16d1c52152c70f860b1c2e103c1d28c552222388a207c16d1c5212dc2a58e1f0c16385c0fc808f00be0be43918725221a1e6c0398f071c460a5c6cf840f1b320054003841f02c2448a783ce170a96387c88880729dbb0d3c76e407382da38a425b8e1703f20be4047805f0e4a1e6c391910d0a96387c305811d225244ac13f8297002a08b471184191c3a10e403990851b3131560b68e291c2e0474012802b00f603c413880ef1c5a12fc25d8e3124ba38aa2a5c0310a9631541d28dc91c4531560d4854b18aa00c4783830d0626388471390af0b893c1e2a5921098ab05b47148025005600c403d84a5096e12d47198e31062a0a34077833f025e1434487c509270d152e018854b100b0c4c38dd2970509186670b808f03f20be402f92688b8b385c04781f905f2017c391878b23e1152e0d4816d1c52385c012802b00f6152c18a92190b8a129425480ef1c5a4c448a881190226386c3818e231b321cb48cd817b069a0b0a2e2c16d0352152c18a92190c1e385c0fc808f1c52017c17c811d00660074012802b006201ec06890a324fa09bc9e68e310a4a13342e2850d218a0a122a5d5051f0a186c35e812e866704ac096861882db05b470b890f1c3e0d3c7138e25066607cc89843339c2e05b44878e1f1c4a0d3c71391491c2e05b4712834f1c4e152c6cc8805066617ec17c811d00660e9414a8c5509960ed470d817b2aaa428c0b58525085e10e44ab871a98ab0e944028e1702da0d3c71382c51c6524c6184830f1c4638841d2829524ad243e2a58d99100a0ccc0b6834d1c2e017c018861722ce24341428e331c46388418986a3074a0a8471381ff268e1dbc498454b866617ec0b6834d1c2e00c48468e1b03e6243c713834f1c3e152c142842908ae4e2c716490f8a96385c8468e1b03e620141998025005601ec2138457288a38b40778271062e0c241898e331c460b1470f454b8066007413d8085010e036c21790a90a1249542a54805900a243c7134805900a366406683330bf605b41a68e17006600c41a78e1f0c2e0a14974938b20e238b2487c8051b3212941998e1700660094015807b121e03bc18b92e91c6641c4a34490fa88a044c13d8e2d095638c2402c16d069a385c0188c55121e4c5c0bd8dff1c4a386c719930b10093156252816d069a00ac018807b18aa036415082991c4646d470f4c55850a3152487c90f018e033425283330bf6385c17c811d006601f421c842f0a4a05ac85195551c3e185c7198dff24c9243e03580cd094a05b470b811d004a1c0c396911b02d6149488f8e2d094e48247158f071c3e0d3c14c890f1c4e38941d9811aa23f00cc252811d019a385c381872d02d61494217807b08aa38bc2949546921f0ccc2fd816d1c2e009403d834f224e116671393051c410f3670b8025005601ec22c433380660f342188333089e38b222cd2310232389c8da834f1c3d0cce01983cd086210dc0b6834d1c2e009401584591c6214f44878d99262e0ccc0f981ff03f2386c7138e19265a388ca2b8e211b3209c421c89df0e161dbc70a433380660f3421b84591c6214f44878d99262e09c421884390a4a385c17c811d02d60ccc98390a31c561c24783807d18ab0a6470f490f80660f34229843088b309c470b82010956447c199c033079a10c421c84370a4a385c17c811d08b205ac89690a300060cca22cc16d069a385c0bd8e251c361164402d33b1c3d11660188288879b05b41a68e1705f2047400e803101da036c25284c9098612f4265828d1c6238ac7168e331c3e08040498271069e389c7128459225a05cc1e68083076a36640bd8e1a879b385c21c83cd121e366222cce17099238c401985250a5210cc2288e2e82db385c17c811d006605b425284c9098612f47188e2b1c5a08040498271229e14942948e2f08b21144219445982da13247188e17094a080425e8e2d04e2047417c84c31c56024c8a7805f0e461f442658e330bf61a842d6868c82db007422c91eb1c5a05b4a6a8d9882db2014711803308b210bc28485250862385c08e816d0a7a38c41008171214631540bd8e250786386a62ac3a50bf6385c17c89b51c3e186430b812b1c66386425c933e82db201471183a5006611642178509215238bc2a5931702da428c384844d13bd20168f58e2d00661164218842f004a00ac03d8c550232))) (q (ReplayFast.packedGroup 6 0x57c0438e1f06be38c40398e1902da38a470b805f05f20474012860b04ce4514894912b228245540b9829704fe388c00a822d23ba106470e8e2d087e42d46cc426786be38c40398e19004a00ac03d80931c5613142cc938701dd057e1af8e3100e6386403d80ed02be024c3998e2a82bf057c71180d9010e387c70b805f05f2047400e9145225245540b982671c660c4471091bf052a02046cc426782da38a417c860b052e09f20afc0871c3e05b47148e1700be0be418583051c663884305809104ce452a043c35f1c62385c02f82f900f6057c076830d06260c1c18a8e211c4e388c719809103fe0e9439287a3075e480c0438e1b211a36642a585fb1c2e017c0af83071c460e9417c830d1c4202441898e2703fe45148a0816d28de38a2043c15f0a960d7c718830d1c420c54719809105f20c1c71183a51c2e017c1898e2703fe1c943d183af228a44bc076811d003a01ec901912d100255d40b98d992332021a2a5c35f1c62057c1868e21062a38cc04882f9060e388c1d28e1700be0c4c71381ff0e4a1e8c1d780ed023a00c403d920324ed0ebe0398e1902da38a42c38599103a38aa0afc35f1c6201cc70c812d0256385c17c811d006201ec207815f075e38cc34f846f099a0a341a6914f03fe389ca6c85c2875f057c2a5816d1c52385c08e80310ebe366421f92110bf610743cb90a3050a0d349df83ae82bf152c1af8e3100e638640b68e291c2e0be401885250e3e057c40c8e330ebe36640bd8e1b0f0e38ac3a18e08903301cc70c812d025600c4861471f8a960d7c718840f00e63864096812b1c2e0be408e80310e3e36648468e1b03e61d7c719869f08de0a341a691288ebf05b47148031050a56543288e228e3f385c292835f1c62103c17c811d00621d7c38f81ff1c4e00c438d478d899a51823c3c4c51fd51d7e1af8e3100e6386403d80931c561314399c5990b79152e1af8e31081e01cc70c8e1705f20474012802b006201ec7169279097e386c07781f3022636640bd854b0a4a16f42cc8e2b01261c7a2a5c35f1c6201cc70c8e1705f2047489680931c561664839440f804a00ac03d80f104e203bc25f8e2c86bf00c42078e1f0a960c4c912840f1c3e152c1898e17040205b4714852f00e63864096812b05f20474018826f0e6e1e6c399914f0122024c0078e211c56107c1be85fb28f20a34332835f0d851cce018875e8a97103c70f80311c4e152c39983a51c460c1c3afcc550e8717ec14347339c4e1ccc0b68e29023a385c2a5826f0e6e1e6c897840f1c3e080429780731c3204ac02f82f90062453c9db800f1c42107c18685fb08de0a3471989e90dc62712399c16d1c52047470b854b04de1cdc3cd912f081e387c100852f00be0be4399914f276e1d7a399c0731c3204b41d28e23060e26cc2fd8c548a97103c70f92cd1c460e941a68e17040205b42d380731c3204b40188289050a3a9caba440f881e388c0b68e290a9638cc305874302da38a470b811d060a0c247108e27069e1ccc13747439c2e1d0c8888c548e8705b4714854b1c66182c2078e231c2e14bc17c956529f9152e2078e231c2e08040b68e290a5e0be408e830b243211bc8a7854b069e386c302c3b91c4d11be0398e19006600c404880931c4211bc715454b881e388c18592191c2e08040b68e290a5e0be408e912d229e3b74499440f9c2e08040b68e290a5e0be408e801d074a103c6cc908d1c361814719854b225a18660b9817d243a38ba2a5c0310122024c7108e2b0a96198c6174605874a385c100816d1c5214bc17c85c58c160a5c180454b80e638640b68e291c2e04741b8837d1c4e0d3c137878724dd103e1d28e17040205b4714852f00e6386417c803300620a54180860b1c66103c04880931c4238ac188846f898e198c16481c10915103e70b82f9040238940b68e290a5e0474896914f02f60d3c7928e1a86034a3c47d841e80e705b47148e1700be0be404781f90a96387c3a18e2308de0e942fd80731c6214bc25a92a70e4a05cc3cd878d083e10e400a9195052a54846cc40738602389c01587431c46103c012807b074a186407780731c66152c70f81a902da38a470b8033003a206425784a90c0a38ac9888d991c361ffc1a682370b8920661808e2700561d0c711840f004a01ec1d2861901de385c0fc808f0352017c17c811d0066007438e873d10320d341d883712af206cc0978587121d2066047854b1c3e385c0fc87431c460e9423785fb05f20a5c89543018e86388c2a58e1f1c2e0d3c180474380e638cc2a58e1f1c2e07e4047816d1c520be408e8025005601ec18592190c3203bca0b81150232366470d8e2d02f612a47128edd225118660398e331c2e07e4047816d1c52017c17c84a5098e133426087251c5638c4716879b0e8511be0398e331c2e07e4047816d1c52017c17c8e23074a1864392879b08de131c26684c11c5638c47168743879614bc88b841688df388c70b854b1c3e11bc1a78e27069a103c0d48033003a0094015807b0b8a385c03d81a92a0a01cc7198e23081e11bc1a6854b1c3e0d3c71387431c6200ac01280ef074a07e417c808f00be186438e873d023a01ec9ec83b10cc60dc48524743805600940778033003a00c49ec905d076255e4a5091bd070d186670b854b1c3e11bc1a78e27069a388c20780731c66) (q (ReplayFast.packedGroup 6 0x19444388e2280c3018425e8e2d211a386c26482a680c3008c032807304f601847118297053a387c70e804b0472058e1e7803680c309ec0118275211a386c032807b022246e4a0b91b51c420c2470f80910466389c03081631c2e07d422b834f1c5a09fc138915510e909ee011807b04f6387c1498e23022246d2149c27b1c3e4d748468e1b058a38c44028e2703ea0a4c71684ad0a950a4e22b82928a971a8c71688c5118624ea162c6a3004609d48468e1b058a201471342c589721b8c89c868d0f3a1d9a13dc02304ea423470d827b1c6207dc1628e270a96388c1d286a30c0a44e22a5c27b1c62423470d81f70972008c13a806500f604448dc8e2124ae09c48378e2c858b12e4011908d1c3601ec9288e230612505a13dc02304ea423470d807b04f603340fa81f11c4e386473f924a84f7008c13a908d1c36152c71183a50d46181489c8e27058a12b4716845704f51816030802300ca01cc3b5876722aa4a3413c93e51c5608ac70e83d7009600da2a5c02304ea019403d81112372505c71083091c4e152c2dec34f1c2d152e89387590f121d543cf811100e601ec3ab83a11c320dc40e485870b3238ac2599287104111be25481f302fa10ec295846f001e233a237c17d087607cc295828a886f423470d840f899a0a9a1e6ce291c3e0bcc13884a50ca238cc2668e31222e485c30188fe871338cc2668e3100c609c425282390482387471082f1242e1a9c1c443af9c461a9c1d284cb098638cc71582870472090470e8e21053a4c3a182c07b09920ebc183830527650ebea138e2f0892132471183cf086e14947398e17262e42cc381872d05120a1c1a6831302de07fc713435fa9f250a41a68e23074a01cc03d92971c4e0ebc1af8e2506b60d5c70b93891d264d5a1d7ce271c42025c70c952f06ea22b21afd4f928520d341d2837124de1e2c89a8e16860b4c7c08a8e1b023238b4180ce25069a0d6470b89eb1c4d0be6a758e2085870a541d28707262e01f213ece1703fe463a133c4c109dd08b6183871a833b072470c4171888a4b9a0b6c1f72679057e24d84e6819304643b440879c363664064808702bb388c1e08e248193008c03d815d0616467a043c08700f6019c0348e1f1c521ffca1c84af069a389c715869707624bfc70c83710191057670d8d991c46057470f815f1c4e05c41a68e1b1b32021c06684a500f6170c2e0816d0a4a1b742c3850525fe38644fa90fb0e5e1cd439e878b036647c41b88e21059219849ce83571c4905c66cc808702f60b0a0b6c4a500f605b42e1415f9c3636640ae8e1f094a01ec04385c302be05b634b8e2b095e38a430b8e73050d057e03d808725fe38640648371252e0ec20aed4390339032606684a50b86462c292858713162002043c315062e387ca1c8e2680e705b471480731c32021c25a84af1c621a5c715408780e6386470b82f9023a0094015807b06be38c40af80c902e238cc23784cd01de021c716931123ba044c70d8e231b3205ec7ae4087810e08b470d408784ce03240b88e3308de0d7c718840f02be021c70f816d1c52385c02f82f9004a00ac8468edf25ba3664711920b04fa1e643cd910d0e1a47fc0ae807c84fb05b471480871c3e4b74015802502e238cc1af8e311dbe388c133908d1b321cc42fd8e1705f2017c0af80c9081e11bc905849322d638aa133c1711c66021c70f835f1c620094015822d1c36423476f8d99052a388a116c0c902e238cc237835f1c62103c0af816d1c52385c17c811d003a07cc933912d0c3236620b8c35f1c620324207815f00e638640b68e291c2e0be408e801d004a00ac03d81711c464774716822d1c3607cc9338d99282e044426280811c5605cc049912c845b03241af8e3102e2388c0af8e17010e387c20782f902da38a430595650c0905c60b68e29010e387c305835f1c620324207815f1c2e0be4012802b052e0c040f98e1b211a49e46cc8dad1c5903260af80871c3e05b47148e1705f208b406482671c66182cab28e2706120c3c7118e21052e19448938e2d0eba1e6c9a09302819303b40af80871c3e0d7c718816d1c52385c08e80c304e20e947168e23079a0c2c18281711c66388439a860b0191099e0af80871c3e385c17c811d062e0c447138e2103fe0d3c8e4422d82be021c70f835f1c6201cc70c8e1705f204742cc8e2b012608b41338e33062e389c0ff91ae84cf08b40398e1906be38c42cc8e2b0b0e057c0438e1f02da38a470b82f90c1655948dd8e270ca60c3c710422d81da057c1af8e311c2e04740618271074a38b471183cd06160c140b88e331c421cbc3cf83ae82bf021c70f835f1c6205b4714807b0a4a057c13883a5081e38b471180ed079a0c2c18285bd1c663884305914b28620eba0afc16d1c52385c29280871c3e0d7c71880250056057c0f981ff1c36389c846878d1b3238cc11692791c5a36b41dc8e22845b03b4a30415f810e387c0b68e2902be389c1168309061e0c5c7118e211c660244119860b052e4faa116c52504ce021c70f8e2502be389c0b68e2906be38c413e822d052e4522116c0871c3e01cc70c8e1700be0be40189257232a3884116837d25c2387499282cb220e388a13ec5fb0c1654e20afc16d1c52385c29280871c3e0d7c718834f02be09f4719846f099a180c17c80871c3e00ac919912a84fb) (ReplayFast.packedGroup 6 0xb0c3b5829e84eb38cc0b18e2902ba005470f82f300c2366414a83a504ea389c162840b08aa09f2162c01502ba38cc13a8e271c3e0bcc0308d99052a0e942fd82c528ea09f2162c01502c638a40ae8e3304ea389c0cd8e1f05e60e9484f85252aca385a13ac1631c5212f40cd80611b32057400a8e1f052a49120cdc1631c52066c71682c50b7d066e13a8e3102ba005470f82f3074a01846cc8295033609f471381631c5201a425684a71c6638ac04d909a858b01ec0b18e2900d20b1471984b31c5644cc974844f213d0b1613a8e3102ba005470f82f3074a01846cc8295033609f471381631c5201a4011909a84eb057400a8e1f05e60e940308d99052a066c13e8e2702c638a4034807b095612e42588e2d1c6638ac18b9132833712940b18e29033638c425588cd1c59066e0b194271c51058e0cd80cd02c5066e0308d9902ba0e9400a8e1f05e60a54301827482c7058c716815d002a387c17980611b320a541d28e171c4a0b142fd83271c66111413a917b096a38ac718808703363c9414a834f1b721d6488d90a30e064efc002813a8337149429587871c5e066c0f5907c864f057400a8e1f1c2e058c71682f3074a01ec25b85c50a4a14bc9d78e30858b385c0ae80151c3e0bcc0308d99052a0e9402e82c51c66182c25b85c503b6465489587db000e05847c942c582c638b40ae80151c3e0bcc0308d99052a0e942608603088a45ec71586991c42449c88d870300fa4c5c22d8dc682c710340ae80151c3e0bcc0308d99052a0e9403d8dad079a10fc2548e330dda17ec0b18e2101320c440778e17058a20bc166c05d0fb64514303920b0e064554003807d02c209da162c1ff059a389a0b1c0151c3e01846cc815d052a0bcc25483a5087e1bb42fd8dad1c66058c71382c51c2e0b3610092271c610b1600a8e1f0466024425480611b3210fc0ae82f3052a0e9402e87db228a482c381915500fa09dc0b08e1682c7005470f8233012212a40308d9902ba0bcc14a83a500ba46cc8a291550b7a09da00ac163058a0c54719815d002a38b435280611b320a842258b6a82c70b1418a8e3302ba0054716830d1c4202441898e2705de037c03383a500c2366421c82cd1c3a08e415386511c52058c71883050bf610a470b81ff2715058e0308d9900e6080c20d803902c50c0601b83e504c50a9e0308d990542057200ac2c502ba01846cc830105420c5471986a305de0c54719830d1c420c4c713832701da0e941c482a701220e940308d9900ba01ec8ac878f0f3a1f6c345820303f60e747188e190b820ab434b8587002a517c7154389862a38cc25b844f1c510b3601f829b059a515403c4301858a0c3471083151c6605741d280611b320a8435183011c3a4534193c64f0ca62514715430180ce01cc11c87bd047205740308d9905420b141868e21062a38cc06f806700e638ac3298059006e0f3c1ea8e290cde11145b442c580ce01ec1628e2d226638ac19383011c510c9e1628e2d00ce01ec25e832686030b14716806700f60c0471884bf064f008c077432585ee0c9433984e7091a11aa180c2c51c5a019c0ae80611b3201ec01180ef098238cc2ff82f7242e45ea162c06702ba0c640308d9900f6008c150844b01de0b141d78e290ca238cc1c484cd098e0a347188e2b069a485c70b852f0f26124c002879b0e1a0a4a162c0611b32112c0ae86a705420b14714842716d50b162fd80611b32057435382a1074a194471984c70d2238ac8d487990ede38541938e210596380a14ec3011c350a4e21f931484ff43ec1434275888a1bb2030c27500c20a4c7114061aafa09d40308e330046019403d86a7058a0c5421b80ee84f70f2c8cb427584f60184719802300ca01cc06c81111c4609fc70f861504ea0a7470e8e2527f208e41ab92f284eb385c13d80611c6609fc70f860f022638b40888e2301e2036c2fd82751c52423470d807b0b9638c420782f105ea3884713890d23160d749ce85c2881f07cc21e84a900c6103c3c887db001e1062207c6a7054f1d9c192427f84ea38a40898e2d087a12a40888e2301e2036c06c827b0bf6008c8468e1b24660bcc153427b84ea38a4011908d1c3609ec70f860304fe036406d80f10222044c9198e231c5a0bcc254843d054f50a447f427f84f601847198023211a386c032807b054e0b1413f8e22858b387c13a80611c66008c032807b052e0b1407784c1079a38b2162c29704ea38a430180611c66423470d8311062e38847139127215a44e2153c2931c461a9cabe429380c238cc011908d1c36019403d827f81920c2c716840f01dd09ee0308e330046423470d806500f60c549ac93452852388470e827b01de423470d80611c6613042078e2c84f7024413a8e2900c603c408881131c4638b417882cd053a12a475f427584ea044c716908d1c361e14a91427580c238cc4188e230996008c8468e1b00ca01ec07782ef062a0c4418b8e1f1c42389c14b823304ea17ec13c91550ed6464c89c8e1d0d4e55fc8e94275a11a386c0308e33062e389c1888e211062388c18a8e1f052e09d471686a722721dac8aa85bd237d018603085ff1c52180470f85fb04f603649a8828684f701842fd85ff1c52180470f8453010a4b944ee427582262f3a030c0612af909c617b914480c30184714908d1c3609c422f952284e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc7139233285d001e00180cd1c2e005407880db01b2034c0308d99069a001c70f807b022a386c0bd92330eb501ee001834d000e387c03d84ab1c62133c0378e29019a385c00a80f101aa01846cc8e2302360a54904875b0a7a4c5a03dce17002a01846cc8e2d2622046470d87ff1c45001e1a6806f1c52033470b801501e201846cc80071c3a01e471693110232386c711817b053609d489a835f25fe1dbc120807b2abe38ca03dc01500f238b408c8e232622386c0378e290d4612e489c8e310b2e389a03cc06f1c5201846cc84ab095a38c471986170609001e00a80d900de38a4005823900c2366414380071c46185c71984ad0d4637fc9889317034228c2037ce17002a018425484b7096a38b4988800d9c66021c718400b8472005406c80611b320a1c00382a11c45001e00a80d900f604647778e2d1c6612a430b8e288007002c0018e1f000e4a5c0308d9921fa2822003c00b1c2e01846cc80071c2e01e40d6801500f2385c0fc8e190016000c70f800d00de388c07880611b3201cc09d8e2129d6513209dc225266501e600580031c3e003470b801501e201846cc805d2246001401f91291c3a0d3413b400d802a01cc048808f1c423864120933325c20ef452b4003801601846cc8e170006001e712817b2261000e006800b1c2e005407880611b3201e471180030e121c2c90f874f0ede386c18f81f3072a374a001c00d002a03c40308d9900ea04ec00180068277005470b81f31c364c441008e3101e201846cc807d25ba1124a218e28800f01e4711800d1c2e005407880db00c2366402e87db228a448c632870322aa001c292807d04f210e420885fb086a38a203cd35f001501be70b8015022a386c0f981191c5a03c406d80611b3201743ed91230e06001403e815d225a10fc7178525250a38a2006d2430017385c00a80f100c2366471381ff001a388c08a8e1b02f6002c09d8e1e8017385c0308d99002a003471181151c36002c3fe8e1d224a01846cc87fd1411003600580611b32003414d829502c6387411c8e1e801b005407880611b32017470b8e2703fe00348a29155225e1f6c3a4870301b601e470f834f285e44ac8ff819d046617ec037801105264efc7148525240101e600580611b3201e401f8e1d04ef08e400a826f81b20a1203cc00b1c2e389c0ff80611b32017400a80f1001a1f6c38180d9224653e470d931127f201e470e400d802a0354039809101263884715800d1c3a08ec3de419d869e09da0b1c01501b201846cc8295050a387a006c00b1c2e389c0308d990536003470f834f11510036ad3800b9c2e389c0ff801501e203540308d9900e60d340068e1f033a0244049800b1c4238ac12087bd1c3a058c71693110232386c711817b04e9058e03980911c4209040498e2b002a03543de8e1d011e38640058003069a385c0ff80f101b601846cc84cf02c6388c08d8275262e01e4381872d277e14949428e2904de1e1c718407980c2366414d801501e2112c03c427582d244544af419d869a385c0ff801501e201846cc805d0fb645143a4912f033a08ce70b81ff002a03c40308d9900ba01cc03d8e2d2622046470d8e23233649ac70c94131ba5067670b81ff00c2366400a80f101aa034c03981631c4638941ab835b0336387401f829b0896181a0cdc23925e5058e00a80611b32045414e400d9c2e389c0ff801501e201846cc800d02770a64a17400d869a385c71381ff002a03c406d80611b324c5c0bd8e1b26220454711829502c64a14714843f059a000c006913f0275058e0308d99002a385c0bd8e1b04d2389c078807300f6149436e881b06d6386419d822503850576224818700f900560b18e29033a00542649234802b08cc713819d0336058c714806900c236640ae80151c3e0a5403d8e1703f2080470c8e31012e426c8fa8e32846746cc0cec2751c4202640ce8e2d0336058c714806902ba005470f82f300c2366414a83a500ba01ec1e78233228a024c71584c3260a03bc71383111c660ab42fd930112ae10e484f42ad802a387c30081da846709d47108099033a38b40b18e2900d2057403d8233055a10c498280ef085e389c1889300855b01846cc805d02ba0e9400a8e1f05e6058c71484c31c560a542648e31267a1d9c0ce8e2d09964b8c7194275833a38b40cd81631c52057400a8e1f05e601846cc8295074a01740489257228a17ec1e7823327ba24ec719423380c236640ae80151c3e058c714843908a20b0a0cec19b02c638a4034815d002a387c17980611b320a541d2807b097a067401180ef0622388413a823324ad09d60ce81631c5201a425e807b004603bc18b91b31c4d06760b18e29033a08ce2fd85be835b07cc70d419d84ea38ac71981631c5212f403d8069058a0c9419393051c42194c00a8e1f0466066c0ae82f300c2366414a8073224e1d5489d879f055a0dc4275848d08da161c0d6819c864b09d4715809302c638a425e819b00d2057400a8e1f05e601846cc8295074a01ec192925707121162192c15d002a387c17983a504ea38ac04980611b3201740cd87250f4638cc946876702c638a425e8295058a17ec21883c906490e260cd815d002a387c17980611b320a541d285bd22550c9e713820303ea38c48f68e1a858b38cc0b18e2902ba005470f80611b320a541d2843908aa) (ReplayFast.packedGroup 6 0x11ba4f2c17d13c92da6368951092ef03dc4bb49df81fa277a4dcc03113711c5e0fd8716966712bca1249b388aa26ca589c2df2b190f3636c83cc857717ac15d494f81e6253a539c03b19f129be2bc8dea90bb1b6442e4237898e08da209c1cd082514d603385348a97078c2a5456583ba159249fc08d127d28260868f8a93eb0194aa94557823e155a4f5c505298d277619f8366938b040493549b9803a473a4dac1791b99166e2cd8e6e936712f48d049a3a13e381c25149a18cce19b42658df093170424941495f889e484a28ec1090a390a762cc829c92af0154875493b893e4f844d290db1f1924ce0fc89a092630b8cac5421f843e0f1a487c2cf1345240e65c843091ff014c1e8849f080923ee2cc909c91e30c4433192a4918b1ae490d46e384061b8c9c648c3829a05145f848ad8b4e506a454c5ad280d1e763ce8c92906311943fa482f8b56501a410d4ed0b39207618a93f890371b2c2b48ee89033480423148058a4a1602400c4ff1d551fee2ef93fb0ff6186a3ffc33b0d851fee18a937285070a0c9b9424b8502092a3d1c6e70ff61aa23cecc910c922cca3ccc7d10d111e363c68d8d0cfe364a3c6c6750cee362a3c4cd911b2e19cc6ca417b9eca3c140bd8e008f0b531c23f90ce8ef7179c2f582c88ee319b433383110d391dae02b91a48ed3036c06c869f0d391d9e94490c08ebf177ca9d475d86ca0d9c189827e8eb73d143accee302f63772124c4670492195a3abc3a7067627a23aac38b17a10ebe83c83af1bda50423a4c77b06951d162ba90ec8e87462412f47339fee3e541478fb88d330c5c10781e90d320ec40de918a8d33133434c80ca8e630e2c5ac471b87162d4a34cc1e903da04941d393f70e361a6404b86dd244e497c9ce835d10ba015ca1947259626325a38fc38b189d1c6e0f4806900ce083c18b84cd22ba170c0de83b10dba2faa376c4a924cd1a669b0909a8d1b0cfc19e922c87130e242f890cd278d1a2e7578ea31cf636ac74894391d310f661ec842e8ca300c401a95592586101a315c4a911fd186633a9446809f07a402781e68c0b015402881ea8b8b04a4a6545bd88421b7427e83f508a637b489b8c0721f600da2cbcf791e6e073c7344565824a08140e2454b821213ae02780be88b315ec8ea44578b564b2a21bc66d05d6131c9eb403980723f9421a86410c6a35e221acfe51b0617cc7f2862a853717bc0434291886a0a6c6e182911e850a6e14d828f1b8110d679f8dbf052a3cf220dc2b705d5104634183a726b20daa207c5e71e1d0f56283842b0a990f362f4842b0c350ebe02a804b03490e961ab82811dae4bca1cec42927f50e260198021029d0d7e1af8135026e2b3a1afcae90266319a193cc2909b62fb2166c57505990c9625d849d090d0c7e2b48a72860b026c262932685f316a49a442f380be018c73b42cd8ac215ac69c42c59dfe3aa40bb8dfa858716b46a742ada8e235d2153c5ab1b1d0a7e13c8a770aaa2a0a14ec20d22790a4e10681c884fb37f413e8e75030a36c213ec17f02f2369213cc56914dd09de35c86c106c909d623395331bcd09c6033819a848326e46e242338af2394a116d2ad11e106b60dc838705c207920ced4b92459058e15f922c82bb0e6c19b81610aca432209dc14125a9032e10785c2816f0adc336408788f219b203dc02926e101e625582030fb501d618b932a80e70404138406f9d96073c71a4061895603e4247858903621d143a087a30e2a11a400480a2807334249908f911a2900560298940801b1a5434e84c70cd9002e04a80b72915001e239926c800b127c9a94003801a0d340058e1f1c2e000c00a80050ffa3874ace9596800b00341a6800b1c3e01846cc800700060054711811b05ee0bc40028e331c4238a482993670c2a38ac9f68944801b002c70f8e1700c236640038e1b02f6000c00a80f100e600e471182f105ea00147108e271c52090422289df001a1c0c8f98e188073002c70f80031c2e00540378e2700723884ace8e1d047208b201cc06f1c4e002c70f82a71c2e01846cc80071c3605ec00a80f100e609040068e19238200e401f8e1d05ba0972037c015023238b40058e1f054e385c0308d99000e386c0bd8003019e032c0788303120638cc03a87031b6a36ea006d33314ae4b82005ce2500060bfc71382f32291001e0018015022a388c17a8e2705e2388417b8e3305e6387c0678e1700c236640028e29000e1c0ca3e85250a5e1e347184007802a045471180051c52000c17a8e2705e6387c9b4944c800b000c17a8e2705e2388417b8e3305e6387c94b90628007005407880d500c23664001806f1c52001c0029311241212ac03c8e311c3e14f413e922a800f01ec71180611b320a540058e1e800b000c030807b002a046c0068e2b1c3601bc7148e171b32001c70f80050e061cb488d844f213e102c29285fb28462002006ce1700c212cc258800c800b386c0038e1f1c2e01846cc817b00f6005408d8e23000601bc71480f100ea113c00285bf1c0e17ec29289b521462002003c007002a03649648e1700c236640bd807b1c460054078895f05f21c2c3b7807b1c46001c001806f1c5200540789063053e38ca005c07b1c46000c0308d9900161dc203dc003019a385c00a80f101b6036406980611b32046408a8e2d1c3601e40bd8e1f1c4a)) (q (ReplayFast.packedGroup 6 0x8e4712845308be08e40329059253e0a1418a82ef01da03a487e87fd121a17ec0118439009617dc1f7922d1c5e186c27586530e2e1bdc350827b23a246b4a82851d13ca3f845f4cf010f3240224f2c09101263f523ccc1ff00be04148d38e5f091e405a37bc65320623c7c7ed903d2092400c0ff805f012241dc08286f68e2f114c71783f307de1e0422f929f0bf61c5c3cc8f8d0ca6170c70a86a70d423fec7788e5b1fea024c8a147999c2a088c649471788a60fcc22f929f0e2e3852329c4a9095a129c81a427b84f63e0c7bd8f6b1eb23dcc76d84ad012641dc0828063270509ee4f284ad04f63c5c7858f13012641dc0318c4884f712b4081805f03e609ec7f890331fa24d1c329879884f707cc02f810317d23fa48138fcd04f636d25f4c05f17d238c47ea4be983e6017c08193b70b96450483b85c3208d279608190311e3e3f6c81e904903ea017c04884a90dee41da3a5cc930d4e1a8438b900289d701fc11c804b0646050412e84eb17d10c8e19195048e2f1a9c3508ef908de3fd21adc21312ea40a478c8f39023e07341ad8e6d1c823ff4080821b0e9a1d2c897873d100e48dc1a6890d1fad0d6e11c8e3284f30c8c22f84530f0210e402591f7216a242c04091ef069a1b6c07881e506b6279413c89750e2e201c0ba8e3f22d9285e36d929f286a0e9413b471792ea047c7938f7d1ee23d5c7248f6903a605e4295871725f2285c3c98f5106e24a7c2828f7927da52ea13cc43908a6117c191835b00961e048fb91ef0046279408f81e512161b6c1a6806522420d740cd812f0d7a140c284861b1ba209e47938f7d1ee23de40fc8e2284f305d471f901904f2286a4f2c2391d9e3c6471b8ed903e2060c719435ba3ee47bc0f2890b069a1e0411c804b00ca3a0c7478003039e39e40f88eb31d82048c295817d0f26285c75d929f0a122502191c45f08a61e0421c83231cf23b04759852b06b617ec68691f712163a3c1a689e50e6e1e6c249841d1d7612dc6e88ec29a1b10e43c083231cf2114c759845f1d8214ac1ad804b047201940b98d0d121a1ff414290fd1d3a3a8417783151d5a024476181ff096e233c0808e8f23a23aa2686c2630bee38aa1adc23900964bd4143934d19560d3406c8ead1d8602040ff85ff096e05cc93f816e8647008c025823900ca098c2fb83e5245a04b4191890b010203648629344864708e403280230096098c916812b025a0fcc1f785f70646456c22f84530f0210e40b9835b23a214745f4834d1c564d641438cab01da38bc77f9019201a14ac7e187370f36124c80a4be9921a1ff4174435b84723df40d186c306b61ff414292f5062a11646498e148647456c109802308be114c025823900ca0c8c3b6808101b24d145f4860f1c56098a5f4cfcf1c411db611c8263034617dc648922d06b62fa2191c45f08a61e0421c82390096019448687fd050a242c87e92f520b2387407480ed05de0c540b985fb253e3cbc686876d06463c2408f8e6e8edb3c6c7ec904d2072047c048852b1eba12d4257904f208a0f4447d432383ea04040b982cb0d460c8c3b6874f0436072c0e382631c5e170c2ce4d0d9de63ff47f78fff1a1a14ac7164e6f9e123f9c811902d1f9640a40f98101096e0244295912c9cd33c447768ef31e123c6c03192e7012207d425b914100e5390617192de9c67073402091e91c8138c60498c4920ed387e11c804b1ba2387c486828501da098c717c3d11c5d387e1e882390096387c9ac828701da098c717c3ef031212126e8c3d10096019411c894101360c549fc8ded1ba20fbc7104e2d896e49fa4d7c1ff135d38ae1f28097245a04b48624e298a5649fa713c12925da098a70fce1f1c41389602582629c4714ac3c94e218096476270fc4531f9d387611c804b00ca560cacf838104c600cc19d819d04dd386e05b84c72561386602882629c2f0e3c1c58ad09c2b34dc6b085551a9138266aa85ad1b0906560ca8e078a42054a6ffc451081537f62f782b50cd1369e0bf8da702d525d64ba81f903e607fc790497592ea07c40fd8ed492eb25d47644df19d2e37da6f5c2b705d1208635e8821296d374e0338037050e0a1428692ec9ba3131c65593d50a1a1a7a4b4c4c712d1225604d890d26b21b6c6f693ed28f212240e0850d025d0dee04c8f8e8417082c1bd889499ff33fc84b426f84de021255ac39307222ad26e6c14103c9371e1af8a19027229126e2c4ad2931370e82686a31ff937066c88d970c4e361a337c0e108fe16842d1909b0d7a19ba6dfc6bd0ccd36ee07480d7065936e62f385409b6b024417891449b631494ac0856114c51e263c687889b5b0adc0c44dabab022a0c2b98d029b431aec35f861c9b3f08cc53783cf0285366e2bb81529b33043c8e949a78036269a6bccadf0c922a826a7c0f90df134e626384829a1305f46d04cffa5ae50d267cc0df1bda1b7488e8dd094ef03cc9bb46f9891e129c37c413394ee3d2c09a813318d129de53b8a1b0272291a656d4dd19fd324e6498f570d463dfa649c6a70d423d6a648c33f24590bee17f82fb1f3931be014941898cb1aec2a64c558d761b044684adba8e60e2c1c98ada980f31bc1c58cdc97db1b343638cac8daf144c36b8cc297a331646bb41438286052c01b44598db21162208c33f082109e62ba8278979f083c9d1446f8206) (q (ReplayFast.packedGroup 6 0xa3e034806700ca37947d08def051e375a4f2c06900ce19c433b94e313d927161c988408ab7156c85e49af84ba22024cac587090525d66378016922b16a4a10490b81760bb2468c02900d2005c2bd941526b5030e0618076919f01a42bd94d0912b15dc00b415b82b63c02408c06900ce231494948078a422fda3fec06700ca2ff23ccc06700ca4ee23c9c22517711dee15f83868edb015c5f1474b95762b2c5db4717957e0e4c5dd47018d860dfc4ca46f98d7e1aec360862118f23e1237bc30f18a91a8e3518cc509b63332351c4d709ba334a34fd571294119165fa851f12ad18b62f282390bf1184624787f680930124042460f8d421a9c801459b812e52022cbc4bd09dd0d761ae870116ca342c275c64d17310d7618a8d150c8a2eaa18acfc516ca18fc5b6428b8b5635a2137d437080d0186032804b04720184042826f01a6036406d9345051618441e78ded059a10ba145c065009608e4030826f010a034c06c93450516183c842826306ba1b6c6cc84eb062a493a275c065009608e4030826f010a034c06c93450516183c842811304c61b6c12e804707d237b413c84a32536198c174435d87d642da18ac35706ba0f1a145c04b00c2021411c80d9268a0c54137416f9c5a05ba007c8cf001e0a2a211c595098a4e521adc6dd0a9a50d436082cc84f718dc13d43339afe35546b38de71a410c8e3658bec859b308c770429f859a0a7a180cd871b0636049d38d6884f733b41c58c8a84f31b0c0cdc50d0a1600da0bcc56916fd01be2118333006d0186025823900ca008c13d890b010203649a286db0602066c191817904f6242c025808101b24d1436d802300ca08e41808453033604748e291ef23ee09e41ad91d90bee3f3c7158dd3184e37449c38ed31d963bf471a8f0300de07c4030435b8046012c13d808101b24d1413c817912161b6c03282390602114c0cd80db01ae47bc8fb845f0f02448450b8e1f06b60c548c6869e86b7448408e83150d3e04b44ba835b0b9a21ac7688e391e2e018478e435b9c8e3b6a135c3f304c505e613d804b010203649a2823904d6012c13d808101b24d14229845f00ca08e4011890b06021b6c2cb8279033604741a691f70c361b0c6138dd10a0604b42868179270e166c1ad84ea8b3707cc71d82011e5513ae22f804b01024e1c8f781e50bf642d4229843909d6166c3168ff11ff24974800462d859a2852275c86b09d618b22cdc45f0d4e47bc0f28aed15e238542d4901c82f3117c13d890b0096020406c80650472008c18093450db6066c0bc8c270d8614343c0804b010244848fb859a89d71bdc275459ba70e24522cbc90b0096020406c93450db6008c11c806503360c8e5fa826b8bbe098a0bcc065009608e4011827b12160c0404080d9268a1b6c0cd817917ea177c705417980ca012c11c8453004609ec04080d901b64d1448586db06020e5c8e283230b2e066c08e845f142e07fc2fd80f1069a47bc85a91f70f0210e413c826b0b3604b428681e5270e1a8c31686f902f2286453d86a71fe505e60ba81791ee51be60018e811d62018475b46a383fe1a8c1b8906b05961be437b8df50e2e39ac92e8e708e2f49d47948f7b00c23e02351c1e503fe017c351808d0df21bdc6fa87170d4e2714576852f1f011be60ff946d09d713ac295817d0e95166e02f85fb069a008c862869f25da1dec8eb83710596166c351808d0df249d44e285cd1d451be60ff805f0df214ac37b874b8f263a3237cc08d1f063d647bd8303091e3712351c1ff00061a8c72586f782f213aa351c1ff02ea201c27587351cb21e2c937459b80be166c7228e571cc6194e04989c48b3707fc02f859b1eaa3a2c7b782f500821be22cdc08d00be271493a8e9e8b2f4fb4701915f0b362344882848a84d7012c13d808101b24d1413c832312161b6c032823900460c048e2819b069a47bc8fb845f08a612b4254835b1ba222547bb8e6704d63ae21adc4a7095240cc2e68f6e864709ec85a91ef05d2456a180c33f060109ee011845f08a61e0421c804b047201940b9827b1b924bd49ac8287269a32ac1a680ed05de095471785f707ca0fbc1f9922d184e37b408e835b23a246b41b283232a0a194c28e85970d421a9c72d8fc71df23fb407c89ae8b2f194c08e81731c2a2794780859703fe1e6489480f91cb1165e3298be91fd10d6e11c8065004609ec97a87811956372412a922d023a012c2fb934d050e03b4613935907e60fbc71782ef069a01fc0b9845f08a610e437b89750e96165c3518e151efa0d6c76046a39926370c3b686a30796388c73446a3a08a1a8c7fb476d9fde1a8c81c459792ea0474613834d02e610e40c881411dfe3e340b4872f0e7a1db46e1900d0a561e4c2cb87fc8edb385480c474baa5e1e0422f84530e961db40a08ada8edb1e04229845f0e9654bc0f38ada8def04943b6427b8046117c11c804b00ca09ec71083e507de48b46f686f71f1a0504408851d0ed920460a086db10220d948e881e690234484acc47fd9e6e409491b8fd28def09ec71080650472008c03f86db0096114c18a83e51bda097430786f723a238ac1b280750d220ee41749501185d1c5e77a8f311fe23fe440890008def0194025823904f6008c71083e51bda48b422f86f71c4e068a37bc36d04f513ae7148168862b08e47e7826284f7) (ReplayFast.packedGroup 6 0x49224a8c393189d252e09783fb006d251e0da88a092830e2c5a4493985e23e72012c02503d524d649b8404877f0efc667492987262a82322c64507260e545d94645958e0e4455b4017802e19121bdc01706f5166e00b859a86b7005c1ad4279802e09e2037c01700dd066e00b819a859b005c166469f802e1a7a491c0171b3d247600b89568287005c0a1466f802e19ba48cc01719f1244600b89a0833b005c0ce48f7802e32421d7c017075d230e00b88c28f0b005c3c245bd802e16f20b1c01702c51a3600b868c860b005c1824651802e19421d2c0170749171600b85c491ab005c5f848d1802e28e2005c0170015005600b8014919f005c97947bd802e1ef2064c017019101d600b80749193005c47b48bf802e441245cc01721891fc600b87f0916b005c95c48b1802e22c2455c0172941229e00b959e9143005caa4489d802e22fa44ac0171dbd221e00b948a9107005ca704879802e27aa439c0171281219e00b943290c3005c53c4855802e3052427c0171bd9138e00b84e29097005cabc4847802e5612422c0172aa1210600b92c2907b005c916483b802e4eaa419c017237120ae00b93289023005c98247fd802e4cb23ccc01725151d1600b909a81df005c0774037802e00da399c01720a9195600b90588c472b841c98c508a2f145c1c6838b1765145e5e4839118710efe664863b19990ed61c5879c87630adcaa080b686a7005c0de9061090256120c6c18d10a50cde3608852851f0a3c1be88d4853313348f1428f88f2021c33585e7244d038e7278ecd0d7a038a0b3c6d90b05039e0de838481c711e404389890b4102f600b819b106600da03dc6c300d3005c8f240679b6236aa032c55f217d00a60dc8dcc804f005ca2888350566066a012d4af03d900661408654802f005c00c88d127e9006600b84cf004e0194012801900ce00a405e883d00d209f44ba815480d3228441e80250032154c44a8155116a503c09b821329ed00a601388a100520dba00bc0271142005c01388a700530e2c455802902cd005e034807b002d01a60338895004e02f43668069101a1ee445a85530a3642f409b88b90af620f2034c06900ca544c37040bd804e2322038c6c118c9019e65e8027804e535c05e80270c922602013c0270052564c00b4027802e009c034807126b6038c03340e5a1464fba033c02500320544033806506de4ed46d282991d29038e03480670dba204494986c101ab0edc1b54071804e01c436e80e501aa038c11485a7282a154ca1593b501ce009400c81511106212c10b8e8681cf019c95d80e710e6227440f8879072e500a073c39321e62102072c06706da2314467407191a2009c012801902a20354071822906de20eca0789c480b70dbc1e34027804e039402d80170426039c07180710b4e17040de9501126a251c1a9894a80e3084c98d83b5126a251c4a589390d8e16ac43f405b802e016c013822310ce016c07280270426282c36689b110fe169c98d89d521f224a202dc0e5004e088c109807100b626ac2b5833707624c6c4e7828f12fd0ec636980e701c6169c2e085d1258206f43e9839720be0e0c37286bf13ca280219bc0e701c616042e189bf0c4616b41df879880b7009c109822301ca01c48368575102a1f6402d8337002d016e109805a866f009c109822301ca01c42ba906d102a1f644bf880d0f7201a498d899f066e13cc28b8137122101c63698861109621fc2d380710b564c6c42740e5804e088c109884501ca212c43383530b4e01c42d5884f0a0a1cca1a9c6c710fd03964228027042615d41a989b10e8a20543ec85d106a6009c4d887fd01ca24d21a9c845004e084c03483b1108e1b1c43f85a70b561ff449c835310550ed603480670769211e2ba821312961ff42e892bb026e24a23fec06900ce169c1dac01710221b7494983b51e8d0ec64228575004e084c366905710fe20343dc80e50ffa45cc1d847fd8ab6270a1d8c5a700d2275428285510db218dc4f940e58b4e01a42d580e5073625745f083538a0a0cde014855081cb16ac2d380e501c60d341d888450aea009c034806700ca3174338833712ba2f844f78f6324b2538c4b18273110e37846ef4337908a15d462e86710b56415c405877d0b4e0394071834d07621b34013822300ca0cdc1a98847203e37c42c092591ec627bc3fe4847804e0d349be4845804e0f0c0138067108a251c1de8360908b25bc50580e501c6019c032834d07360ec47d28df7052a0f144a84623935621842b58a0b01ce038c2c085c3137e16b480e428f8faa1ee45e08922804f009400c802711a2005c0aa836f281e218442588450c460a3c43347fd80d2019c31b89c70db21882399c0690aa21b6431b8854851f415c40687c900d2079c0d49465109e501428288470c6e43d442a85a71d4d009e46880250032055414780e701ca035403380650032009c27692d5135d0a3e00c802502aa07b400b8c8f0052039c07280e300d2009c4f6828f04c60b8434181c90a0a4a4c34b922f1f9e1ccc5f2863728791cce491891d0c5e2462148c3b714bd0a3e033828f07820eec1b0428f8a4a039c071806900ce01943fe828f05220b9c1db836b0d821afc19d92fd2526523c2c386970c9e1dc42fd91bb1bb21ccc7738fa31bc6041437649ed8032039406a806700ca009c4d7c32d135d)))) (q (q (ReplayFast.packedGroup 6 0x1bc0d083a507ee0fbc14380d926aa4d6412e87c5259d1a6e0198c908c6b05bc00c93590d0609f4a5c862d98f20a1a1ecc6490c6e36246938d451b1e530c6b643a580460fdc1f2884f050e03b44f4858110310d9e13d835784da18bc61741a1803201bc0b783ef03420a1c2f2823906ad0d660b780190c5a0d5e2fc816e85030e04586427d961a09ee324827a84ef2e943178bac84db2cd4133c3931559068606c80ed09d901be0378b6716d618dc687406f8c9a191c31a8ba0803305bc0d083f303421b6c0b783f704da0064040845318ca036406d8fcf255a1a6a00cc1a1003205bc36d802307ee0f944278367076e304200cc16f03420fdc01185df07ca0064133827104da160445c8463109e1b6c1a68281006e09e4037811d17ea0d62138cd370c9215a455f426d86da05bc36d826d03420fdc01183e5109e0d9a136c28106da1b6c0b785df03420fdc1f28023006e2fd445c947b077a09da133c6db004610a49fd8281107a324c3fd949c834305bc0118267297209b41f581a084db09b40b780190db615fc1389521074a0fa4a6983cf238a3f3c9fd844706ae19c413e8a5914ca295453084db2acd0e96136857f188e05bc13382712a42177c2fc825b29721b6c1a68023006e213c45c811d17ea09e4096835994f60f0c2dd8abb1f023cec7628f1d1c2607348b7427184da15fc133816f0bbe17e412d86db04e20fa41e78a3927f6018492783570446069a138c26d0afe05bc2ef82670bf2096ca5c86db004600dc427836d189509b6133816f0bbe17e412d802317e2099c0b785df0bf2096ca5c802304da21741f489be84db099c0b785df0bf2096ca5c802304da154c1ad842b085a00dc42783a5192609c462a426d84ce05bc2ef85f904b652e436d802304da0d6c215842d006e213c1d28c93189609c61ac89bb11c909b60b785df04ce17e4011825b2972309c5f680370d820cec1e783cd252619c42d38c8316ca19243268d1684cf099c94486db004631d413880d506cd099ea1b816e8343177c1ff8ac6803305bc2ef86db069a008c1338019297217e412d878107b20fbc0ce83f3089e23dc1f2845b268613b47e793fb04f22a1406b811725d61da48ae8c93025204b40d0829f157636dc800826d0542384a1ecc5df0bf2096ca5c82670db6008c27384ef09420fe41f48117109e00dc13c907f10ee161426982cd11722fd41ec812d1576079c6db886b2a1a284a43bc6db06da2fd40cf4019803205ba133c4bd09823f3a00cc0190db650dc22783f710ee4fea00cc4e7286e177c02c849b04ba37cc00c92eb04cd324e2f08c2684db39c47098f1d04da3cea648c023107923be36e80230bc2309c0ce86c307ee37cc8c08e7d098e19a2345c1531b6e23bc3454c79860e0b9a637cd330c6e2dda53dc5bb04fa29ec80e4c6b8abe335a632c45300c24fea62ac6db06ce018471381a498970d9c0308bf50349312636e951698733f8414b8fac985f2cc4555c39315553056a7d82e88c5b1afc35b862c90830fa4420462d86ce18b41b245e38bc633fa316c62d269928e602c85df0db6008c51c80590db6100c2b1857f079e4fec03092ed21220d5c0d24bf187d613f445c4bed8bbe1b6c0118c270a8209c49fd43a58db627a41d2836a94730facaae8281158d217620185630b0a217451c83cc97d343346134a718ad229c25f2c3e310a92f8e2b48b7c979316b485f4bb997722f225f0c4fd0aa12f265ce86371af92ee63148643174906de28281b69767068c0d3814701092c365d9838b07222c325d9cb23071a2c225b2cb5d07162ce2588c0d718d52be602981ec95632ac41c98b38959713fc3614ac78e6622e2447c88f10452afe2af8b76957742646db8a7a956f1b042a844a38b76170c10685a2815b128c2ce80ad033529e619d836494830b9c70c82e89473185c94f4a19806e285e02b8522942b1b1c2d590be93db083c077416f82de095230dd0f9071635b47e08cec82df27b40b786430c760d7430d89eb16fd186e0b7863b0c86186c4d78aac8c3705bc321863b13da0d7430d8a3125a60e2c5ac83a7287e2e3c87c86c71759186e21486dd0af611641b6935b286a141413b918b0c35282ea028d6c9403133418580ee93db26bc4f649f386760e9c1b249ed82de190c31d8aad17124b4c2af86cb0c8618ec370880b20be2eb48b1839707162d64a80943f0352315c5c749e58aea157c54049d599120e2c67549c7850252f20b7c9c7135632141ae8b110bf6275421489eb1a7e15a40b789e5151527ae21484fd0aee4a7a4f2c9e50d8e36120b7c52508720d340b9857b26b60db41118f01201e169c7b08d8503e605bc64149d5938e32144d58d5513aa45f24f2c38b21f2339c7e08d6693ab0cec4e783831b0a0e5c43649cf835206f462b8d66938f271c3248b5307164b4a4e3c64913560cec1d39501287e06a45c58c57170e27a41b689c6938b1b1c2d589c4938f2e7451586c70b5615d44e2cc830d4242fa4e1caf90726321203cc2f500f126fe42782cc936316b42af8c82935f0e4c96949aba5a60e4c4d0caf90c922aa2468cd3f0c922dea283c50711a1267e1c9879c931302d4202498190c2229a4bac1810d221a4c4308a4101dd15262a785490856102a4b7c0bb03d10efe1df838b195a312a4b1c6910d2603ba4aec69127b6130c936495789f2) (q (ReplayFast.packedGroup 6 0x1bc1cf83f304d9145e28b8abb156509b6969839f00de0fcc13683930c7626821cfc7c5073e01bc2ea839f04da192454d8813073e1e74136864900de00641ca8b271612136c51c8b2b13862ce2409c39f25a517561f792d28b5f15a4594439f873e0e4c136863b00de0fbc4d0439f8f8a0e4c136863b0c9201bc00c839f134226fc51c8270873f0064037826d0c920e4c1c88a9d06621b34370880d1026202c40a87b90df6417c3be87d911ba17541cf8aa3147242f4552439f90de221455e84db2842203c0fb8ac30b5e275c33a839e8bab0e441c9826d0c76192457184db0ba909b61368abf07e601ba55fcac518ce09b4037801907b21f1451c8abe958b09b4037801907b20e4c5748ad30ad21b34370880d0f721f1451c90bd15d92afe40d8c7095770e345624aab88ca259251dc01914762d1211ac019046a32ba3e2c56d0f8a18bc3248aaa8f8b1f1431b82669533157c5c34a858abe2e2253dc63b0ad223422eac3310d9a1b84405877d11ba20543ec905f10261bec1c98afd11122bdc85f85af0baa275c33a85b1073f0e7c88786a8938719d4ab3426d9386190c13646858abe355228ac6850a2929c62b48c6694cb1b2c3668ca694b31b2c3668ca8947718dc65a4a39885252e42ef8a3b073928b61f18036942715a42af8d3493d306fc4f485a10d823a124f4c1bf0b452726214857b271e1b04742935a8c5318a453e411b80fe046a161c5ab058526fe1c98391153126ee4a18a9907222a6a4a1c393072a2c2247bc57514e121ae4358c3d071a2eda371c4b90dc5145e1ca838f17610e7636c839c82df06e444383bd03cd01be0b7806e89d73054173416f82de23dc28b84eb00460d742ef94b907fe17e41f5888710aa00dc42583bd0a4206b2275c16f11ee145c2758023077e0fe4a5c83ff07d600dcac489b90716332c6668cc519a255bc66348f789d656241c98d7891df042417446458aa6436403345178c8a13ac11085168c8b13ac322464191de0e444a144eb8c8e19340b7802309d6177c32094b907fe17e41f59589006e0e4c1c58aad16b20514443884b077a06b2320c6410442191c1ec46418c8e193432048ef97760e3461f4641963a0e345ac44eb8c8e190427548819e4637ec222900c8e2f050c11943a587262cba0b7c35d0bbe56240b7888106ba177cac4816f0bf2093400c87170c922cec36683a50726288c55082230ad21b3413e86e1071604c44068b49280a1ee48b98b628e2f177c2fc824d193e1b341d28a6107262b7c11185690d9a415c13e838b101a04c466687b9280a1c5a0b7c64d0c8e05bc5bf85f9049a00645a28393155a1b341d28a3104460e4c55686cd29261b841c58131101a2d64a0287b922e62e3a440ccfb0c922d7a38bd1731a090d261a4949287b31c5c1ec8395159d21de2b786e1101a1ee4a0e486b87160e445e5485d86ae2c923bacb2f07262aa23b4c3eb10a918b69ac862c84f709ec31b8d4480ab014402a81ec8c3700dc45a8c228adb561c42e455b8a1231221ecc3910e2d0e9609b856f04f90d662b4857514e90d5e1c88b0e854f45cc514855b170909f6370880d0f721dd4a5a834a84f72df43178b7e84ef2ca41c58b4c834304a45fb416f8c8e15b45bf4019803201bc0b783f3003218d40d086490c6e09ec6c78c8b1a8a0cec876839315fe09dc7e08d6c84ef363c15390ca834306841ab804b003218d4037816f04ee020485a80d901b6044c34e83ef08be09f430d862f1b86136c5b8427d804606841ab804b003201bc0b783e5109e114c2fb83ef04ee020406d80d710ce23bc2e0827d293a067213bc36d03420d5c03080190c6a09dc32486371b1e351436386e104f620343dc9487217a356a13bc01903420d5c030932f04ed0d5e00c806f0342114c22f816f07ca0fdc1f792ad00460d5c1d283d9286a219a1abc35906da05bc00c806f255a06848f7827d29721da4a9a427d86ae09f242ecb310c5e2cd234dc63718391a2e31b8d8e83430064037816f03420fcc31ac63502f218bc5f146358c9218dc2b48d4483430064037816f07e60682140ca2d0c5e28c20d0c635003201bc0b7802303420fdc1f283ef109e23bc1d282808c372cd4518885d16fd0e9632486371b1e351439c8d5a850305bc0d0801900de0fbc31a80230bc209dc1d2819d02c60a046f9903f0cd10e96874928885030064011806f02de0f941fb884f033a058c14042778e6218bc49341a180321a6c0d086490c6e363c6458a911a8a1b1c1c9861b15fd068634d863503420064037816f00460e9419d827710d652e412d8381070617dc41e82cd05ba06e41b0858107861a2a435c01906ad0e9600c83a50d3601bc0b7802307ee0f94427886b04ee1b740d0836a90d721ac6378b83294e26c2435c9270c5e2cd4518885d8dfa2e2234dc635003201bc0b7802310ba192431b8d8f19161b1c1c986e104f62bfc405822120be52e412d869b1106221c4e48d5a90bb006442e8277872e09da1d2c3a5174d21760d0947e8c6b05bc95681a100320d6431a83970766220413b47c595fe0e4c6454769a97217e464886b708210d5e11083568c6b05bc0d085f90d7e1adc1b5427784ee31748db8675074b18bc5cf41a1803201bc0b78023034218d411c828701da0e942fb883d184e20641b685808e631cc459a43a5803218d411c934d02de) (ReplayFast.packedGroup 6 0xe545644437856e10da5b3d09500a6106a455c6d911552d96232867110ad0ae615c898096c74d645df4b57a55a01ba5a5c6430c762eb25a4c2b5086d17c68d68462805b00b401785f0968718fc5824b41950e119c5364b3f9462136c5124b3d9a4635a42338d80967711cc0774b3199b615546704b2996ea18fc6964b1d975218fc6c94b1b982635ca584cb811a8218fc6a44a4d8aea293257fcb5b19e618fc6744af797f615546024aeda9e63502574cd5f0aaa351a475c5551a3d2066475881895c715ac6a048c18b0a134c6db48bf917e2302569c4cd0ee12b3e2b48c6a958f179c6304ac59a2633dc2338d0695874ef423c8770957f2a4c54a8675152d19862f780690cc202644374abd837a142c24085a294f7036406d869c8cc31a54034866101be29ea55dcd490cea352a55bd09305cd234626e88d095672ee46e04a998f124082548c5a91ad52a1618b800c94f717b443790a10d3929d6626859e94d711fc931489d836e227443c4a61878a07a252ccc5917a216a46b14a5588ee488a505d113141528ee21586f8860f0c1c3b24a0b8bce141ea3b8507006d273e20593dd10ad27162f3858e937300cc203491589ae13745b945738ae615c4519490f83464f8246eca93152a43bc54b48d19a2a136c67b48c194c2136c52a489d88f603ba3e2c89d1bb9019e3e28066917f135c26e8a6a8f8b56043e248ad9f5a05fc77148a7ab46181c0798e5c8bff17fc3008603202517fe7d385ff1f6122767d3843f1f5521de006866890df19a4335809b00d10b4e7c38e4d05a63e72278c4f12015204e85e8c02800700f401d800285cb228417247c58ae6157454147c389ae34b23c2d0130c063ec23bec8b5109e4ec23a3d2ef11aa22e237ec57f1f591bde35785188ddb06f442c46d78abe346a365c4ff22d23e2234dc3910f391a2e2ea81bd191d022604493e1275a4aba342c87318010d7e6e3835f14e9178e2ef85e28ca31aec55b4027a726009a320c6cb0dad18ae079890e850300b4140460f81f61bb20d0c51f0341175601989b88adf0de437b4437886e19a22b6c05d22451566a8d889c8aaf017497d4515862e230227ac2f71b890e7e0fd91de869300f42ab42a78a0a1e120b1c09902c506b61a181ac8503007c328427b82025022136c26d17bd09deac188be84e3560c453426d8ae22f520b0c6c3238a147ca9f406f80de0584138826d0ada0e2c1f9828114762a44858827b0d9a09dc11186350dc20a9c40686370f72146c8b9813114150a9e5d085db14761b343708747101613d427b905f073e2e3c98d85a72a3e1a2a13bc27b04ee1752140c56d003218bc3248b43124e2df414082230c6a1b34370880d0f72146c8b98131280a2e32140c28104ef04dc1538a3b04f609dc2ea42a7803218bc3248b4305022df413bc6cd0ade524a138c1610ab252e4037801900460fbc1f98a39286e067413683f707ca26e4138827703720d0c44383871fbe43f4170802906de160461c82a68053088c0144277803201bc2ac816114720fcc011819d04da09c41f783e5137209dc52c834918ce0e2c66c4277803201bc0b085591472008c0ce826d07de0f944dc83f30c9209dc307838b16ae2d2c5a7851516a1183e595879d164e2cb428ac4670f6d0a9e1538b3d0a2a415a2acc26d04422c3432486408a6f0e341c88c3e854f0a9c3df881510dd1456406880b0f721f0c1538a2716f22f4c5bb43558d3618bc3248b1a869343dc28a43338c1e370a156cb590c86339a0b0c161055a08d217fc34904f90ab655e816184aa058403782ad05fe190c3e285d925a60ccc40988850e8e13cc27a845917110cce0378161055a0bfc13692d30f8a17643218abb1d562a14279874685ff0ab40b0806f04da3214561838b19ce088c17f86851386415c4e7880d0f721f2486f88850ab204c4a0292d51ace16a419942ff8032436c2148813110a1be482b8d851016417ca488d6726362b4c5eb42ad82c201bc31d864904da2e5c969838b16a60ab45c38a992896203440a87b90fb20bfc85e88d085ff0fb44008b6f122a2e2a156c6490c76436c53d8b9d0cea27143158c8284d31ccc755416184aa1b3403784390bf609b4969833107162acc46e857520da202c3be87c310ee270c37e816117a643544428355072e09a417f8abf0c862d6415688ad0a6d2afe6738d67139e06345eb941b070a1314a358da090ef1b344f5887711092ace969838b066209b42fd86cd00de10e431d864914562acc5a9906d10161df43e18abf170e1bf40b08bd321aa23441aa8b8b28360bfc5674abf8c9218ec515906d1016417c40687b907162d4c5cb806f08521b644f58b9d158a2afc5634ad38b4e55a2567c5a70a6d18ae5ec8b8a855b1b34370880b0efa17ec6a8816121aa0d5417f82ad0a6f1b8440a87d910161f0c85f85d10a6e040c10a862a958f34ec6b58d652a4a2fbc27985a70aa12b1631d8bc1138a350a561c22110d52afe98d85a717dd2af6324863b00322d0255dd0db04d92ace2ba8a2a954b19d45b448db873a236c3eb4a9d813a1262345c68b175927de4fb92a113b51a6e34d8b1c95232e9c31b8d8893872e243218d54937f40bc54548dd9462190c54548859a7e190c5bf486fa896415c59f481382f215a43218d3e8f8b35fc3218ba68bab2a4431b8a30873f356c31b8b8884db))) (q (ReplayFast.packedGroup 6 0xe9c1b68bd080171b6c00580c986da27ca005c0190bce1b6c19d86c30342002a054c14d0e65002e7d98a3b2a020cec2f386db0d8604b4005926d0d060afca2481b512c608940f680a9238a00da005cfb30016006451d400baa020cec36d868328920af400581b512ba03ba056cac1049e55345de400b8d0602b42f386db057e0ceca249501074e035c06d86c327924e5482d800b1592089483340ad8bce1b6c19d95012a1e0bcc1d3836d0676512434182bf174a54040df8fc124c23ecc93689631be6089c12f83c7019202b456f42f38db654045d285052ac20cec7e092610bce2b2c7d983a706e20d340a98a7907820f0c9368581053e185c179813306be19244dd42f39d8a3af47488eaf1d460bcc75a84b50ca52e9636d833b0bce1b0a56fc8e914752b065cd824f183128ee5609036805f00bc51d850692a3083c408471f9a2a0d74037895115be313c1c88bdd0e3e315252ac5e107fa0adc52a884b17492d9e27c85b3249110de2f08a3d056e10dc0438b6697db15ac5f64c55947a33325b1c33b16c6500a5b0cb611a0219246814c4d877a221a625c25916ad312621f8002943b0e4450e4ae187262b8214bcf59052e3d2261ec25b04b200da001c00300ed23ae4758d1c96172c2c59b4c39952e0e6c52847bd8d8608fc09587bc985f03ec03e4c2380c6024c2579144983b01640299534948351e452049bfa3b626fa4dac9b51a9a3562130c60504c1305e4f386bf016d09262ec906504921f343d586a10921305627e83eb07fe1a7a2a2c5750a89304e1f788e88a8b15a451345438a8a150c11f4415901a202c3e4905f08292a4607b8db49447069c1208a2291971cb43c8852f096a232c6d949b59a9a2a420c1cdb71baa304c4da81831b5d304e6ea8d091b452a6615882ea937300744dc469d89821a7252cc6950b76296454c4721899a1c82608cfa7096a3eba180cb3d0601092e159824a980b40ec54a413b87d204ec4204c03a6b24d341c04841a97200dc12d884097ff0ffc39948ef91de13aa5f8c5ab21ca435a5f6cbed12fd151e2a3868297db438c86b49dd8dba27725f1c5e110ed2f7e02c8036906f178441b4bd98b9e3984a564911898624425eac5f900b20b325a1cb43155d2f4e9a5917497a32dfc5e5c6db13e504e609c8b80977f30042328bfe804b0fb40124bb7a79212225a5c1df05d12b4e2bb8ad295bb019c2c1904a95a7285c5f2485587ce0fec42a49c39c2e31041c98adc8eab1d545de838d18811d561c88754828f088c0a348a989ba22a2447c88f16d12346a338c688f8723443e18d1490b7216c11046d78ad21b5a210c4210a9926fe19d87469363258c33448018566507a012c14910023aac1fa83e30d7a140c39980251691242e05a8ab4910b0e9c9f147438e86242a42dc3fb177d1cc64b180068c8706e41c345f395a6199a23bc477006d0d665db86bd05310bfe58a80bc82f3190c31d89af0be60d7417f835902f2157c86d89c285ff17cc1ae8bcb00de190c31d82ff25a609545188b4b10b627ac39889c3030219c44d842ff80de2f2c17f86430c76008c4d785f3044623a412a8bb10bce1cc415b8e1b171228dc4c081bd009d0d661ac8575137d0bfe17f86430c7617cc1ae92d304aa28c41ac83ed10b718ec2f9823520da20343dc941d11090bfe4d782230c8618ec2f98bcb22324b5442d813125a622140bc82fe9797190c31d85f318da4b4a5e0c1b90282079a5dfc3e71591251e4a38dea976b4b5405d8bb49677258c59d4147828e540a567cacf18bd2ee635f94490bde17b40059067110d2ede23c8852967719a433386b516750a6623c88371d9a06f44f48298976b07a40928bf6804b2e2401282e10cda19a42639394976300d4a4a4bad946e21821a9c39706a52ea61de8c8e95932b244434353837a1db41a94ba784be23a2564c2bf04e110566f484152731038e23c80b707621af40714ab995920e4c55c8ac8974b0adc9558e1b016621824d7c5f3135d2d4e2d69420935f26bc5a94b8d90e602da5a9c63b0c862ab256cc465273129be4368ca693cb19245a9494b80422e221acc3590aa64e444f2489d805e22722adc0330ab5092e2f5824a8c83149432046e387ce252a2dec5bd14dd19163228c46815b034c056428f86061b8a05ed3930179038e14780e291531b44454466f81b619ba474c8e900de2b6431d8643171a2e5c3984b8d95b218ec5ab88e900de2e9456d4ad996ae23a40378b8d15b22e5c38d864922f92b665ab8b8d11d201bc56c8ba58046372c15b90950656008412a85e70302386c5c48963173f21840df8384972f372c20d948d012a02d44a388611c361afc03481b913cd2e2605b8e1b09052b661c5839315b12d2e5a58b88971f3a142e14b8d96ae4b4a4a3c2b707620e14ab584c7128d23a65ab88e8971336143248b9c91d323a458cc39125a523a658c863b11d12c6658c8649182d2bf657e839319112e169c284ff11712be60a38af8882b19c420a4b83a18e324c3be4b7f8d064d641b0477d87fe0fac3be4ab5803a05340124517956a145a125c33d04952df628380370d8210ac2a84b7989fa15e436e8cfc96ef0e9c9cb4b7387ee0f94443416f90aa00dc290816e8ed30ffc3b44b71a17a337a5b5c4dd14292b3e1c58ace94d706dca468a6b054e228415882e696470e3c5914ac9976a) (q (ReplayFast.packedGroup 6 0xf444b4445580d6084c08c87070eb6253a21ec58727a90f261508a728233044c7d581191f5a11246ee810f04af17347a2416d9d2a11547d4411982263eac08c844b1bba043ca1381171e89057e2e58f448233044c7d5843d1f4d045e2e58fae8227046408681131f3e39346ee861d022e0a8453b411782be3ec40898ddd022e3d140868e4d02323e7c069816d087211347d6869d1d2a061c29085bf079e256402b86130c1a09bc29d84b2830f37742228fa682db045c7a2818702be3ec4089810d1c9a045c7a281191f3e03c412b816d079111560e581cf1e5a04947b343c98e0a1c443838ddd00ba251483986631f3a36d43158c11039e1664796427b92da010c16582cf1f0e23c47ce416d82da044c08b811904f6297c511427b87ae1c2c3b7815f1f62044c0868e4d02323e7c2728a5f12d225dc7ce42579f5209ec7d3844f04ad09ee0b68fad0e061e440af8fb10226377402e810d1c9a023408b8f4502323e7c257849312aa09ec29385fb1f4a489c7d7425782da044c6ee81191f3e0a840898117144505b608b8f45030e0f2412b8fa902da132a12bc1191f3e043472681171e8a044c6ee815f1f6218740c3869d1d2a0f2422a8ee30e0a1d4438887030e5a00ec06d80d307ae427c20590a90a4a14ec1ed8a5f02d6049c008891d1f0e478416b825682db045c7a2818701e204647cf810d1c9a044c6ee861d0d3a3a54384874f0e06017406b816d05ea0bc47d28f9d0436072c0e78f2d024a4cc234ec7050e220b6477b43c99f4e1c243a787030e5a18740af8fb10226377402e81171e8a043472681191f3e03c41e484af18223ea434e85251dc624cc34bc6971e591a7614e923f1e590f2638187910e0e023413d8a911f4a3e741e48525179e3ebc4658ee28793105c24983c91f52126c4b4461d8226045c3ad44cb9f5e14f458844b983ae086a25bcf2d039e07c410d44b397ea24720afc1171e8a057c0c3c1f31dc5057e0af8fa7096e04647cf82f7022637740868e4d0076023408b80f1030e1d6c2b641878226377408c82a11f3d057e08c8f9f05ee044c6ee810d1c9a00ec04681171e8a03c406d80d3089e0f3c4ac90a90a4a057ca13853b1f5e3b8c3ad84b903ee15b47ae8bfd023a08fc5ef415f92b2113c08c8f9f05ee044c6ee810d1c9a00ec04681171e8a3eb40c384cb1dc61874259815f1f5118760f98525079e03c4069856d1eba2ff408e854317bd132e08b8f451f5a17247d7448b8446020a187c35904410c3630e8621099651aa16ec0b505d902f6a7a85e1010e0afc1fe80bc82b70e2c59a413b85ba1a7405d94b907d2210409d815b003a0fe4a9a8887077a2ed216ec09b01a603843c6415b87d221040ad92d5024a25ba0adc15b078a4d920adc13b23ee087411283e91082096ca5c869d05ba1cc4076830f061a0c441e18a5f0f1a122c1fc819b037629d44ee849b07de134c2c2815b06662d123c6cc0107de13ba398cc4d29611a7605d85e1218e0fe42fc813b0e6245c41e28225043a4d9415880ef08e64e6c34e88568e630fbc86385e101760fa41fc85f9027645c41e28225043a4d9456f87310a6a32e209dc22302751abe9fe84ea8d0b0a8c555465785660afc1104363815e3d3452b4287991a552c1b18bbd19de2f4414382af06520e145a58d8d06c62f441438329177a33bc15793651a520e140de8d6f283e3644ab782e71b16015451e8262850f0d8c6c68bbd19de2f443c686950cae035c07581b5043a25bc69484ed09b60a1a32bcbd1177a33bc1b1878d1b161a143608d910cae3634357846517d91a1632b8363177a33bc5e889f107020e0c5eb82b3037235bc1a78d2908ce1aba1a7c4e307e21a12143cbd1177a33bc1b181b5070a0adc1439053196e1e247df902d069e3c6a3c6d2ab056e1afc43b46578cae3442357cd9106c636345de8cef17a227c49d38d6f17ae06f4360879314ea20d42db80ee8caf2e8c6c643639b1a2ef46778bd1050e32dc1cb83a90756364436983631af6300c6c5878d13ae208c60c8b010cae0a8ca4486af1a222e8e3258ba28d5f11946c589f1183e34a42338d6f0baa067232bcbbd19de2f443e48287196e1b4c4f88ba3146e03bc3258d110cae1abc6278bed0d820e1c0d481bd26da35ba627c465098a4e9ca288d6e97db2ef46778bd113e2214c6b7956f189d195e3f48287196e32341988bd113e2200c32b84f308ca2fb4627cd29183f138c6004c1987263232601c2b717c50d8e1b18d8c97db11946468bbd19de0e4c2338b0110a635ba5eec21717d91efe09583448def17d43df86f686c718fc5d14287850e2ef467742879b1a0a1c36e8d5d1b22002c6468d8b2a0206a4552839310462c043e48fc122ea35ba143c68317a20acc157833b074e2f4c143836297a70e9c5b14bd1991a0e4460f4bbd871632325d2c56117a52b7e88989628dab1b543678cc2852b3ef47fe82951c1d2b2e1c98afa95832bec1c98c8693e716b48d18b68909b1664426448383a60104090808f00c612dc17b80d10e3a1d0438881b10146161c246848292bb1c541c88ef68e6712fc4f64653812248ea30bc0fb22fe30ba25ac6a109c10d7e2c385ba85e7002c110425f9a5234b4a568d2e84a30894077400b8032002a056c0ad04a1002e34182bf0676002c6018fb3265e0f0c51d8255255a093e02a825c844f) (ReplayFast.packedGroup 6 0x43c6ee803b00f2044c7d580f10c2202947d4848d27a904660848e9501ae036406d87991c9a043c6ee81190e0e253c088c1771dc50426087811500f2032c7d785651e5a07f452f8043021208f406b80d901b61e64726808d021e377401d81151f3e044c7d580cb1f5e12ac08c8a73114e1c1417a82f705e21c447d28fb11f3a15bc1bc82c10cc60b2c3088fa88213035c06c80db0f323934046810f1bba00ec08a8f9f02263eac0658faf095604640788bfd1f0e29cc45382d70e0a0bdc17887111f623e7430880a509663ea203cc0cb00861b042c3859f02263eac0658faf00f204247264079808601e40e5820b1f4a04ac06b81c306fe3e740658faf0406044c7d584ab01e2057c7cf811502223d146ee805d08aa4eda0afc04300f2072c09580d703860dfc7ce809104163e9417d80cb1f5e080c0898fab06320b3c16c8ddd021e057a16cc1131f56032c7d784ab00861afc35d86c1023201ac02e803b2b46353c5fe87bd1f5101e60898fab01963ebc255811901e20b64726808d063a3d1408781151bba3e7c02e803b08d23b8c18d899d1e5a033424180a11f4a01e4387431b80760174046873f0e821c1c38a80d114e60c6c0504483822a3e7c0878ddd0086046410580cd03ba20240bb8e9488d3032c2728fae863b044c7d580cb022d0b660898fab01963ebc084c10902bd0a8622f8193275905b6295860e8197032c58840cd80861afc35d86c101b20b2c16782a0819714940898fab0196033c06684a91f4e509c7d68ee302da0b64088810f078d0b6602186bf0d761b0408c81131f5603c406d80d701b2034c6ee84691e8a1e644158e4d1f3e297c01d86a71b4e22bc09182cb059e3cb4150c7011f3905b60898fab019612a47d394271f5a0c746ee88ad05b1032e292804302263eac06582a11f5a14f47d38ee30906132c6ee809f27de3d14851816c8997120c7d380430d76046407880db01b204440878f9f1e8a07cc00782f717d63ec2241c17327be05cc0218ddd02ee3a5409388068543032c2a9831d1bba22b4150431d8aa6010c35d86c101a601342a683cf1096213c87f42a18196044c7d58ddd0542095a16cc2a108d23d12150c5250086046406d80d701b21e64726894f0e061cb4771816d92663cb4112820a8197036c06c80d31f4a05b472680cb1e8a043c4158f9f05ea0a840ff8ee28543377401d8f9f011a046407882a10c0d032e10980cb1bba04441e340cb8226032c7d5416d82263eac08381091bba3d14065c0cb013f14f429d8fa68087044c7d580431f5a027c726810904ad027e16c80d301b6027c06c84831e8a20ac7cf816d1bba010c7d6811902263eac265894f12da1c3416582d7059e1ed47c38f9d23624a947d88663063a129c7d442d981a6036c04f80d909063d144158f9f02da377408c81131f5612342478fa907a2213479684cb05b2075440444cb82da377402188ac86eb0dd425bc3bd1f49120e0218fad08d3044c211c5cd1f5505b60898fab021e3d1402180cb8b9a3eb2021c16d021e3d140888f9f0196393404681131f5611a47d384a900c6027c07880db009a117c021848d091e3ea41e8897d109a100c2c38f2d0a4207c474a841309061d047d880d1096624e2021c16d02223e7c0658e4d02263eac2348fa70952046407884231f0e010c38c87b50d4e1382211c16d013e046406d80d701a62c4422f804d0a7e14e47cd91c513ea1b0c2fb9229080a1dac37185c103820efa0b6c0cb1c9a044c7d584691f4e12a404f80db01b2034c6ee816d1e8a20ac7cf831d01a6036c04f80d908d23e9c065816d1e8a20ac7cf8ddd1c9a0464265848d013e032c72681131f56123c7d483d1109a3cb4471842301a6036c06c84691f4e05b47a2882b1f3e12a403194610a7e1b0c771865f03f24f447d8416d9c9a377401d81131f56084c22a853b0eb61c4c3a687a102263eac07893870b0e05b42478fa90b3212da0b6c0f101ae513c0518b3302d9032e08c8107021604246ee8f9f0eb6277c0898fab013e11a47d381071bba04247a2853b02163e7c06d870b0ede13d452f913901963e9229dc5250c1e3b8a27ac10b1f3e044c3538faa88d3027c29e8468896b12b425a44699622027e0898fab01b6035c06c8faf0956172c7a2810f0f3204546ee8e4d1f3e027c18ec11902263eac07883c90d4e467204fc09f1f4e035c06c80db02263eac7d785cb1e8a1e6472685c71f5a12342478fa929da4a146dc8dfe813f035c06c80db02263eac7d785cb1e8a1e64726810f1bba00ec08a8f9f02320c747d48469091a136c29d8fb107a24f5417b8485013e0a84457409f9f3e0b5c167809f1f0e3e7402c823b05fe297c5564469863a3ea406b80d901b6044c7d585cb1e8a1e64726808d021e377402e81151f3e12ac08c846905960b5c1678f871f3a23c49528fb10c9e0bdc35284f522ae16c490287b288d3035c06c80db02263eac2e58f450f3239340878ddd022a3e7c08c87f709961c4a18ec1131f56172c7a281151f3e035c06c80db0f3239340878ddd095604641e5848f063a1844389870f22821e3c24985a908d10c760898fab091e046407880d905960b5c1678f871f3a4a94327846b0f421e3c38387af14e60c74270453b822a3e7c0878ddd02263eac255811909663e7403184cb152213961008ee289971c1c1e444b3891a))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc07784cd1f6212d432982f7091a123c7ce8f9f266a393204fcfab013e3d14771804908a23e9c22f8ddd0196201430740e59262231a04fcfab009210e4065806b0086015c22f84511bba3e9c04f907d02a23ebc08e8ee30a5e03946d9409f9f56377407f8fa700d6072c0f181dd1c9a3cb401d894f0e061c1439d871101464c342468fa9100e047477181f9119606c44c28fae8093027c0658049188e3eb204fc049019615fa024c1271f4e149402482a11bba027c07a818f1e8a3b8c30784e71f5503d606580f517ed044e45f8faa813f14940938fa71bba027c7d58ddd00d61284726849b1f52111408a409f8092044c7a2809f022d044e03581271f4e14949f790a30225012629281271f4e3eb40248ddd02ae05b485181591f5617347a28113819601ac0898f2d12663b8a0acc06b0942126c72681711f51055e0938fa7019601ac021953f07a23ea40b88e4d0a963d142e48faf0b9a36a47d540f5824e3e9c065806b024a42ec7718f2d03f2055c2928933225e428c3a681591f5a05b46ee90a71e8a17347d584a11c9a073c07a821a82db1c24035844327de253c7d584a11c99056677181251e5a01ac0ab852512661cbc38880cb217612340938fa70b0a42240c98f451bba03ec3078fab0942494c726415781963b8c0938fa700ae1bf4021852b16c2110c0bb412780ae032c8e683cf080612340ab8f2d02b224bc018811d024e3b8c0b685df28ee311c37e416d83f20f3c035840b086610c496b91fb139e3ea429280ed094a3ebc49985890e5e1cf43cf81b308da0dc41648fdc82b3032c02b83cf0806473442480cb00ae47341e784030276056494480430282550c01880cb00ae47341e78403027601ac0b685e10bbe231c11082c7081647ec7ee8a2e82db015c2fc91cc82b3032c02b91cd079e100c01b88b502b204ec7d683cf008616946ee844d02da297c5af856916d905b619680ed0616240a0acc0cb050208f42a0857e82af032c02b83cf0806010c09281131e8a05647d694271f5e055c0f089a322ee10b4277807882b3010c06581130aa6015c0928159176605520acc05702a216940d34113824a077449741098a4a14a421784c91f5d032e0898fa7079e147c0658fab0316377407f85211f5a0424771816d00d6010c2e685c71e8a3ebc264820925ae10bc854852502b23cb449990a30e12253c4e58e4d1f0e02540f185430e2e08a20acc057012e0774092884502b1062e0848049808601220b6c043089201246ee41138316044c29285211f5a032c7d581091dc605b46ee90a704ad05b603593ef02da428c7a289330aca3cb20c5c1130a4a14847d680cb1f5610ec254840d021201ac02193851dc6153c2dc85b701de0bbc2378f45214e377407f8795267e07fc7968fa503ba0ea40ac41138a423eb40658fab087604241018b608213042408984fd07e6116412a4113821214847d680cb1f56044c231818b04ad044e0848149087214840658fab00d6010c1f683e32506114c7268ddd01f2253c38687b502262414ad08fa91f62123c25a41139f5a109c08981ef8b8e3eba089d461034d04262908fad01963eac1f683f3021207bc2298113084e17342e38f4528c23eba089cfad00d620640898faf0a523b8a0f7c5211f5a032c7d5806b1f4e07bc101c52b1dc5042629080cb07e6042446b825483df299c26d8a80830b010c0e140cb8196010c0c281c3897613b20c2c18508ba3774065804312be3e9c2908fad1f52070c7d784bf09d9070e03585270b9205c47a2854b1c99061606584e682ef02146ee4171888604520afc9331e590466221852b022b3eec4a74111a67e3b8a065c5211f5a032c24684a107da126c7d4811103163d1408a8fac8223393403580431bba165c7d38443079612bc4a787030f221e3c20b8b330a4a149c2c381108197032c7a285211f5a0fb408ac0430b92421c7d7411394fe18a454141118b763eba065c3ed00d6148424d8fad1f5247b428f859d1f5e1594796858914b615c4543406b8226377445680cb1f56116c0358f45008605cc0658fab02222a7c114411181963eac0888e4d0226377401d80f30086072c08a84ef09ce12f425d84c1091a3e9c7d48fb101460f2c389914102e10456065845b1f5504460658fab0942032c7d584e701963eac0358f450222078c74a81131bba061422d8fac8227032c7d5817320e904460658a091f55043e6ee808f077a0f147d28f9f05ea297cad140cb819605cc8f78ddd019601ac7a2810f02223a52087c17303c6381c456410980865642078c3b91f49032e065804302e656446ee844b01e2072c726804302e656446ee803b1f3e04247c38bfd23c245e498a410981e2072c726804302e656446ee803b1f3e03e402c83c90e0a1c4431580a11f3a0b2c8c040f19f3e1a9c02181732b223774078844b0e3d03c621c8f9f1c9a0234267806b1e8a05cc0218ddd14be00ec078907d08a2304411481ef040e229c17a8fa481e322b46ee40cd81f2238405140cb80d60f147a240a5895a12ac7d888951f5d01ae0b9804300d63774771817523563a52035c06b0eb1010e0658faf00863d1408980798b963eaa021c0cb1f5e010c06d80d701b21e6408a8e4d1f3e042474a81190e7e01e416582cf019a3e7479681fd048e0b040e9812123f901e608c871301ae036406d87991c9a) (ReplayFast.packedGroup 6 0x3eac02f8fad022e00ec74a804100d60334246816b027e1c9c39d81ef07a200ec74a884d12fa3cb42c3841327a63d140fd84b682d73eac07c805f022e0f447d384a9019a12347d6806b008617342e385551e8a3ebc182884d05de044479640cd9f563e9c254805f1f5a045c09e80f900763a54020806b0086028c066871322821cac09f85cd0b8e15547a28faf083a0c1435385ff06163e7a09ec43b007e3e9a08bc05f1f5a3eac07c803b1d2a010403580431f52123c05187130e5604fc08b8ddd027a10e42d2413d80d600ec74a80411f563eb47d4848f022e377402185551eea4a047d341178892031a02fcfab01f200ec74a804100d6017c6ee81171f52123c98680c70e2610e43e2872b225e509c09f8faf0a2201d42bf411780be37747d580f900763a54020809d00d6003c0898fa70f8a31240b5880880bf154c7d5803b1d2a01ac22f908b1e8a3b8c08b8fa7095204f47d4800f01363eac07c85cb1f5e131414e8f2d00be135c26d871e80bf017c01d8e95008201ac02180a30ea60e7c17789ed1f4904f6254805f01f20104046848f0796028c71e87130e1e1cac89786f10f1e04f4aab833508d614b429885dd12b5045e8458f451f56509c08b411d813600ec74a804100d6253c063848d210221342c380cb1e59044e228909e80eb00ec74a806b0a4a4044771404d9bba3e1c0358f9f17fa20fa009c09b0086127c9418053009a004c228840b1e1a4204a7682ff05760a9a026c03b1ca6010c0268fab1f5a07bc021849f26a6014c1e884092506026c01d806b109a25f45f98f2d03ce0a9c51e82b11f3a0dd41118a4d14a1013624f81c28027127c0358013134a15e47db811280273e9c029849f00864d4c1e885250872117c22d85771bba3eac20480ff2972002400a87b1023a01d2007c3d10a4a01ac007843908a2117c22d8fa71bba3eac07f894f0952002438187b10f22004a007c3d10a4a00ec74a806b001e00fc7868faf1dc608049cf872f21461c44384894f1bba013484593df1e8a15e479a944e801f003c7d580f589360612007c0f51bba003c2bc93de81eb03e407a8fa7095200ec74a804107a2149403580770e061c343c887b50027105c00980759dc601ac9f790a30952026c01d8e950086183c4998f6d1b663d147968fa51f5e0c144268745061212347d891cb1f3d003e4d28e4d01f203d41e88fa709521494021804d0106100c246816d0a4a3e9c04d803b00d6010c771854f286a068c262830505de003c99f81ff1e5a3e9447d883b00ea19a20b6c03b1d2a01ac8458f451dc6513c0f980e50e1d03d61e884cf0a4a3e9c01d8e95087210ec3e28fad009a24ec84593df0af2100c7268f45091a513c7718713225e555a01fc439008600fc0b680f4807f10e40218faf02ee169401f41778872130c84f804302ee062ca1d8faa8317149402184ab1dc6137c2e584d702e23d1472681df250505de21c909f0a4a130c246849b093e3eac72680f909563b8c0b8c08d00763a540358043023e0804896939f05de1cbc2cd8711289e3d1201fcddd02da10e484f852500763a5401e806b1e5a05c4246849b093e3eac72680f91dc6074c01f80a282e3427c4f7908082db10e40218f0d1f5a11247d5849b1b51032e01d8e9503a6048438187050e761c440d8803b1d2a074c02181fd03f63ebc7d284c510761ff4065416b8e0a1ca4920415f80763a540eb804100d63b8c08f815f0a4a05ac395813f0a2215547d684610afd05ae0af803b1d2a010c389944f091a11744af8da92b1d057e01d8e95023e075c020806b2aae1cbc851872912ba04f2093c03b1d2a07340938fac82b3513c726415787a2013422e8762824f17347d581f100763a540908ee3024e377407d83490e7e06c40a8c58720e5049e109803b0aa604960d19074822b16249e940f58b4a3772067c7811bb9032e7ce862b1f3d031e4a780f32479012662f88d0807700ec024843900d6116c22e844f1f5a37747d38ee30a56031c7d48115092639343cb8a09214607840af40c79bba3e9c7d68ee30a5605640c2403b80463b8c01d8fad018e01247d585cd0be23d12063c0491f5600ec7d685cd1e8a031c0658faf099203d42929460818f10e403580cf018e12b425484a709a213540528fb11f4e3ea47cf845314be37744ef87050e161c443b7827b0642440472640f581963ebc10480571f5601240358043079e114c2648ddd004603fc07782ef267e3cb40929259057200da072c7910e5a105c009816a819700ec04fcfad00fb171c7d5403fa4e624ca01dc049007611447d3403b813e063c7a28ee303e6064c6ee805d1f56040c024857b087201ac254860f0a5e3ebc02b802301ea3cb40478009228a01cc7cf803f1c9a00ec0e7888c80e7010c03982f51f621d147d2403f813e064c6ee805d031e3d1477181f31f56040c024857b0c1e14bc7d7805701ea3cb404784a9087200248a282ef024614b4298840d0aa6032c03580e5185e1c0c3c8872d233601f47c3803f024e3ea424f83d112fa165411693c2824f0f2c4aa85570bfa0ce44ad86f5112e2e0203ec43903e6451c0e58616801310346ee806b22821c1c4a7807700fa39340048a5f118e1fe42ff830b126103d66ee805d009210e4035829d041a3ea407a8707129e01f47268a5f118e07848a340f5804612a402187b11846)) (q (ReplayFast.packedGroup 6 0x12da008cee31f4e000c7d4803b1d2a01ac6ee803d0026061c0088492802737740008ee31f4e00247a285250a5e3ebc009843923da1f12009c0091e8a082401d8e95007a000c7d48fa7079612bc03580131f5603fc03b87030e1a1e443c787b512aa2ccc23584e10ce6161c61b8fb0802700247a28209275d00463cb879b21461c34061939e80033b8c0008fab091a3e9c02180111c9a004c6ee845d1b523ebc10080091e8a004c6ee908b1f5a14ac01d8e9500063ea4035939f0e6e1e6c22084928027000c7d4806b002604647d640119dc600047d5848d00063ea47d384af00123d1401d8e9500d628240ef8f2d03f20f147cf87811bba00f407e80111f5a004e22d84e68023110c295807701ca1c0a000c48d00763a5408f80031f523e9c1e5806300123d14049806b0086123c726805313164d4c28e81cb1e5a07e400880ff020a37747cf908b05be0b8c7d68f9d1f0e14ac000822f242900460fc803b1d2a047c7d380091e8a000c7d480110e5e44bc39e8c2303620bbc2c48faf04121e642668fb105ee0bf47cf82df1f3900460fc84cf00763a540018fa91f4e12bc0048f4500d64e7c2958fad211637743e2803d021d00260048079001207dc01d8e9500d6004477180472aae44bc3a68013018a086a009c0091dc6011c01d8e95023e004c21c80031f5212c40fb809300d644b47ae80fb1f3e21c46ee40478a4a14bc4ac8fa68027002401d8e9500d63b8c0098ddd007a03ec03b87030e5a232c023401380263eb422d815f1c9a12842734047aaae3e9c292895880271724004401180763a540e581d714123932004c21300063ea401d8e9500123eb400884af094e3e9c7d58013008e377401e86f30e061cb422783cf1dc60424aab40139f5a00ec22681251bb900460048fad042600442268ddd00e601f40098e4c80e700247d68011089a033a008c0111f4a07d40048fad00063ea4049803b1d2a011c6ee803d01f61bcc039870905ea0bec3a78f9f010a39342e682df18a63eaa023c009042600ec0d19075008d02160fa803b1d2a01ac25c407380ba440c3794011808e033c0048fad089a03ec01d8e95007a3ebc1078043008e12fc4088f9d00123eb437987050e22004472681d7014218ac1658f9f061249c2008c7050e521c0c8ac803b1d2a00f41078043097e20447ce80031f5201ac04a8c5314121d1439982cb03963ec47ee82ef05520aac0088368808f00242118fac802700ec21c890e80133ebca138009002601cc03e80470f8901ce7d780090086421a023c0471c99004e7d7800900763a540358043010a377401e80fb00ee1c143888013097e13a424684a102b1004e035803b1d2a3ebc0428ddd007a03ec03b870d0f6a1c0c39d872d0e0e000c7d494271f4e12bc03180931f5601f472680531dc6047c0f981690fb6004c106820f1e5a3e941cc91e6802702540018fa9095e0f2c3c8841900c6024c02187db05de01cc0778f9f099a3ec432986791f3a004c27040858012010c2d2407d80763a540eb804c801310e40018fa9284e3e9c1e584af00c600ec74a806b0086116c22f8fab1bba040c01e8077004600243818791083217fc3a28fa503ea4edc7ce837b041a3cb477181cd12f5017e01180430d4e1a847cf8a011f6100fe26488cc802b03a47d58ddd01fe017402180151f4a07fc01f80a510664edc7ce403f9f5601ac7cf8a5f0d4e28c200acfab00d60c5c3fe8fb114be1a845184013891a4cd2007c1991259000e01f803b1d2a01ac0098e4d001e044c7d380f51f56013407c81d703a63d14796908b1bba1f1400187031dc6232c3c38fae80270f4401f803b1d2a01ac021849f00a602fc0e5807d1bba00f4042843908b63eac07f80770e0a1ca400984090a22017a009c043093e4d4ca5c8015018e00fc042843908b63eac03e801302263e9c6ee80ff00121fcc25480530086127c05f84c5098e3ebc58a8fb10bfe187ca9586a10586193c34340c7807e0214021849f26a652e400a806b00763a5403e8ddd007a10e422d8fab01fe01dc3818053017e0f449eb8485162a06ec06540858086127c0428fb51f550216021849f00a602fc1e884030a2200ec74a807d1bba00f40e5803f0026044c7d3806b087e03fc03b87050e52017e02f813e80fb014c021803f08be021201fc0c7007e393424f807c8197193c0e58f2d0076010c0f3830505623e7491c84b680fb131403e803f1c9a00ec0218013250651840f3407d807e393403e8faf098a16649eb407d813e010c01f8e4d00fa031e0638fae80fb12742cc820d109a0c9401980210bda0724060915d256100fe0638faf0d2e00fc0938f44807f3eb404d803b1d2a01ac08b8ddd007e3e9c221894f00fa3cb40e980cb02a2013203ec46500fa3ebc2cc9073019900fe232811700fa3ebc6ee869707ae00ec74a81d3007e047209ec0432501045e01d8157019b00ec74a81d90099031e232807d9f5a3ea407a807c809b00ec74a804d00bf047c771404d9f5600ec74a804100d6017c7d6811707a204f40668ddd018e253c404848d0e0a1ca409f851102d6013402c8463080505ae01d8e95008201ac7d5805f1f5a045c09e80cd1bba253c3828729027e144440482cb018e1234a76804d00b209942fb816b1f3e0b3c8c08f9c82d7010ca8e404d85960274021804d13f60b4a066c0432502) (q (ReplayFast.packedGroup 6 0xe2c52840c7814e15f404040a78afa029c02283f3151503161c980a0814f01bc1f980a70afa0284547838b013e294a053c3f3008a029a061c34d02f1029e053857d07da29a2053c6c70aee15f42a984db07e618ec5e48a7c814b0e2c05040a3926e54f2050ca45148e192450f409f801605e2042cb070726326a040ca1b0726291a03fcb41152501f602c85f880f30e6c5254077947e0e44523407587ce2862039c2ed05ce02e4159803680d70cdc1c34063855e0d3a02fc9630301012e02f879d19324b442f0805d18f6012c6338a71009a43b202fc64f00dd017603792d100be2d5c0258c671242178464c805d04b2096c0308c3f14e22b6c17f881b0b4e31c464190f50ce230cc926886680bb0174638804b1036319a02ecbbb19321b1c968804b18ce2d5c490805d00c6169c40f887f0a6e0f641cb8213157a015456440639776141429b883507b101862f080b704b2096c8748481006d017e025806f08f2017496888370ce217840438c67124232641fe83e9111e31c428288671586464436c869f0d864d3c3df405d809629c2029c2af07520e12026c4f70829012e0228c8507e65622023c3f30e3d011600c817880870e5c9f3404184e6000201fc0b505d100f65098ae8807737e4700401387c22b22007c391166d00363f780098f5a1fd2001c00308a6117ca1a85f88007018402580090af6114c001937910fa222c00688c529a1003640b80712891000e2fb83e507de00240078061073a20f461e800d047619a42bd807f08ba114c037866926a6018414387890026065c00140138f120a1c03080130322000e1d7854f11c6000c5fc401383da28ea006c00f107a08ec2fb8061073a2a14004807f07de0f940078c3d26a620f411d823d070200348e8819103da145a006c00f107a08f411d838100c20fcc1f2800900fe0fbc61e93530bee15ec1ce87550476003434a93fd0c6a3f241aa40118d921b52004c00f0096020406988b5033a03648fb8061073a114c1f983e5107a08ec5fb8be30022020453d80d701a647bc004836f0d06219c0e481e50a2d003e025845308be00542fb83f307de1174030839d001e020485a91f714f6004c143836f078e0e5c18f83331b1e2e8440f90190b960a5a009c5f700250056015803106b5004e025808114f60184613836f0011003e229802b00c201fc9ad8015032205043b3803b00250026004800e807717cc26293d50b72228407782b109d50056229845f105a1aec9ad850929a201fc22e803300c204bc42685f30076474400880330a1220b435d812f109a4a2400a9283035a01bc58586330e49005634a8bf900de1a543c480038006005426d848f197e39445d5403b88a6004a00acfbf0c0640e2009c695001e0024008c06f050d0026300878480072dd43198d2c800300040018fae80030004008844f0026027a001c0091e8a005424680010022113c7d580031f52123c726898b00a601ac0078ddd087200ec74a803d01fe01dc3828729039614747968121027e008c25380131f5a010c10484c901de0bbc2aa8110802b01ac0078ddd002210e401d8e95007a00042278fab01fe01dc38687b500063ea425380131f5a00247a284e10b8e3ebc104805e802700442288000802300041e780110a4a10bcaad87dd000213247d7800f1bba14944ac8fab01fe3ec425285fb00763a5401e80031f52024c0358ee3040200540098f9f05ee297c2b640158402003c6ee80ff1f6201740018fa9012600ec74a806b1f3a3f7432982fd0e0e4f2c38e90050fa21e7c34786890b6613642364013800213247d78ee30402003c6ee80ff1f6201740048f4500063ea404980130e0e21d40784013800213247d78ee30402003c6ee80ff0bf600ec74a803d00ba00247a280031f52024c035900507723e94181828f09b255dc58982cb1e9e3932008c00f1bba00040048f4500063ea401d8e95008600447d584bd12b23b8c0098e4d01e600542268fad007e26cc7d7848d0962080403a81710e5e3cb439e8114802b00ec74a800f1bba01ac4a787030e5a3db40398fa48027128490940119dc601ac0078ddd089600ec74a803d01fe01dc381872d0e0e133c011800100123d14021939f126608047968faf0992509c2cd81a50029003e09e80019f4e00247a280431dc60044000852f0a563ebc7d6819920fa072c8f780091e8a3934007804c80030044000803b1d2a3b8c08f80031f523e9c1e584af00c600247a28093008e124c009872f0f3e1c44599846b0b0e193c0228faf0b123cb403c81cb03be393402080a301ee029c3778f9f059608ac15295731f3901e60048f45040a10e40e2801d25e211047d640459f4e000c7d483cb095e3b8c0008047083e004c397879f08d6193c02285fb0d2901167d380031f520f2c2578ee30002011c20f80130e5e1e7c23585db0c9e2ccc39a878b092610e4008803b1d2a047c031809300863ec47ee86810c1219cc33f91d31f0e0114377822b046201e479681f90b16200c3bf807d072e2ddc1a88cc080fb3e941b983a280f3018c0018fa9012600ec74a811f07960114377822b00123d1410484af0f3e11ac3278b330b0e10e402180791f4a07fc1d18371295e071c00e848a80f30df49cb40139dc600ec74a80091e8a01ac009407380120ef47a2404780763a540048f4500d61e5c85180139eda) (ReplayFast.packedGroup 6 0x6e00d81e1028a053404b802b09fa04f436c88d50b1e05841a2823d0199058604b814d0db2212c29083d4827b015c01c801b0a42025ca5c876880f3436c015836e803713f400d83cf07d60f9c010803300ae148c86d802b00f2059c5f0820d126a06f42e0808981da1d9409e407980ae006c1f5803880b7422c041810703d9006e02b84fd0a46436c015809702c2059403c801b080a139c02d8259187a17dc095808906de163c2a082891102297c07b405b85da0b9c0ef916100b5006e0b0801f0036307203cd0db00ae00ac195959106ba0dbc27383c5077607b474482e3023e22fc5ab900700f22a5a0b2d2d5078a0fec05d813b0e85058604b81b902c20fec05d92d511920f1404a416182ca28f40b041658372025c02b8165016a262401b8c3d0566044c0b6c3bb05cd05960f683c50372025c176809500b230f4131416180ae10144c4801b00b2106a07ac23f0bde2d2206ac10f0c5e320204ad18705d901d601a85ef056a05aa02bc57707e613f49c78254805b00dc4258eea805700ac04a80750dba13f411f93752612233a015c05701aa13f401584590dba01d404a802d06da16f2015c02b01aa025477289a7124500ae06a857909fa0fb429183fb005500b601686c281ab0354621805702c2025403a93b1005a03542bb83ed0dba13f41c480f5269e1a0c0b281b710b220849e085b705c9059627e86dd00ae058404a8075276200b406a838901ea4d3c341824517d215dc1f68bb706d615345ca83ad27ee10948f1416193d6035604a835c80574dec03a86dd09fa14842a68b95079e4b5c27e93b10e8e230c015409580ea4ec40b080950bca13f43af86dd0c5a03520b0c0750bee4ec204ac6dd00ea13f43af875c80eb0cfc19e805702da01d404a80370efa0f3c1f18165007101d60b6833d067e01d401b8057067605dc5d8953480eb05dc02b833b067a0cfc0b8807502da05844d3818526c6053c6214185a70a03745bc4177867e05da03ac4fd00ea0fe49ba953482e3058429081ed02e105de011877c82e30cec00c89c282db0cf419d80571839058602b833b067a30740b04165a41a3e14141865082c3058442783c510f905861de83c5067a0f0c19d805707d629041b0405782c20cf419f805710e6058435f833d067e059402b86dd09fa19b404c80370a420f3c2a64169813611da02bc05702cb059402c816882d719a469c866c82d305941fd8161067605a400dc01b016a2ad402c836315320a9a0b2c161067e0cf435f84fd02ca2e0c9bd803707c621cc1e786670cda0ac40b5836310f205b40f3821d15be00e20b6c33f06760a4c949416b82c20cf419f816526f600dc19d83e702d323a44e1416582c21afc8e38161067a0cfc3be826282c305847298577138a4ec42f0803882c3271427e93b10bc217bc36e816106d6382c3164161876e1d720a1c45308be20b2015c143003a00c4015816104d6054a0b0c14302c214249c7802b02a60fb447486dd0822270a0b0c1430056366a0a1c35d003a142419f80330dba050c48c89dd0ebe09fa0a1c02b067e1b740a9819507f2178c0b0402b806600ac018814302ca26e40b4819502d505a6284833f006205a20b2c16502da17dc613416d8062007413181658af60db40b2416b8a120cfc4dc92ed0ab505a63af936e82cb0cfc019801d006200ac0a186dd105a4dbc214826e82272004110401587ee0f9442784290bbe044c283400388520fbc00a83e507ee044c00190a1107a235c06984ec82bf144c3208d6282b721841c1415984a60d2c3bb87790fc61bda0abc38b023d05462ae88a8824f13e4093414189fe23fc2d1413f8c760a1a09ec0e111aa1c8209ac5e10cd22f8c53d86ae824f1584615406b837a01aa092c0a717c904862aa888e823f29445278649018904761cd8c7e818b02841c58a21018a28ac519809f00dd031608e80c50ae60fcc07b40c5946a28cc050811d071628840628a11023e04ec50e411f818643b440a87d9144a2cfca108a150b4e506c514411d9466289c2a2811d144a2d5c12680c3167e28d48768a15102a28a43ec880f04260284363838b072609f451081651421047651980c30c8e0fbc07b40c3966a099c08e8b991756030c11a411d966a31b40ad8b59147a01bc5d5411985661a0a078d0c701e1005600e8014822f04d45ee41158016542a089c5eb138d04461b68756821f012c64b40078d22001a084c6d916f904160b988c081ff0bfc87040fd8aea2b8a07dc5e70cc103e62ef94b900fa22ac283833b005d03de592894106ba2db407b88e900de178402c80f915420e54587825921d22e3207ccb6d06ba01bc5928a3d06ad03de42e8b2506ba04ec4944061886e02dc52a8061148503d627e8ad28083010414340f3a4c25322078c061086d03369a782ea819719d44f940c78726286a053c5530afa029c54a80cb07da29b406680c70aee0284a10838b14a21f4c82f8a8301e22a4c541800b0c822a5c2dd83530dd103c6a1087d320be2a9454b40e5872228fa066c3ed0afa029c06380e514a2506c54380cd152615dc5418553180a553c48d84650352305c03b40e58afa0292066c57d014e193c0668465256a0fb403f40cf844228fc1c68a50819b029c2be864f019615dc5418a97157e1b449d485d907e62a32065c0a70afa031c2d38577150616a454380a12836)))) (q (q (ReplayFast.packedGroup 6 0x2c1a006c0a100c2003403b807f09fe0e4c1c58a1b023e506c471885280ff0184549807714da2a54543956f152d01de0418061010204ec067400d8142031c03b800d08ca0184045813b00fe1754052811f037a2ea40c6408b801a11944328a8d152a022c6008bb5043a023415193650c7a0ca42718a62811b022c0068465176a084c54a8a8d0142055c60084cf00c22a4c0468a87152e1864a31908e811b3d4c0d08852811700342328061180a01fc052811f10a606f44f494530a0a014c9ff93730b020a7c46e400d952a022c03b80a1018e031431f8a8d0276018454982a314da0234006865a811b018455f408b80ee028404180c700c22a4c09d80a10716047c3418a4b01160c6454a8c05152e2afc36987a3274e0e5c0738a8681171a0c525813b14da018454982e9013a2a5c3698a95157e4a749d387a5150e417c4db945081072a34062863f1529018605081570142031c0308a8d014228f40724061952a0284432839107260e2c51f8a1b023e0adc51b805d0c4e0a1a02ec2b712e9011e6de8bbf0faa4ada001c0610106000c02289da8007020c5ab8061018601744e680470106023c62b864d0c6e26f438f81db0af61f5c1ce80031039011e030891f10be030c503805d00c2273404186c721f2193402389a880c3020c030808d003205e4045408d81061b1c366814d12990176041814d00ba1b34363894c80bb020c02e814d02f20184045c6490dc222ec32380f707e615a445b405d829a020c0bc80c300ba276c041806f0c9a1c7c1f7838b028223b2030c80d0fd20184046808313b627dc04f808a811b20343d3891f11da024c0468393112604ec24b8992811725ac1c5810e80c3053440680bd02ca020c0bc880b20be1e9c3c1808b01260234030893d13b2278c366809112c20adc09e811d072e251c05d929d13190476373948302390246047809106ed04f64448393122d04763388f2f03b5018605e880d02ca202c82f87a70116059c33880610f3a23f4495811d1202295421b90e9121230f409e83e5120d01860b38171017a20340b287a7012602341c580610276058451e929d132101869f994e70116018209ac2b714aa04d20b3c171017a20340b2878302ce05aa0b8c0830bc201ba0b5c08f01221e7447e892b1b5a0ddc4804167901a1e9c049808d07164a740b5839302cd05ae09d8161256226420b3c8911b5a21ea0b2c08302f21fa43d38093011a02444b289e312564a744cd813b0726227a05ec80d017a1fa4048809312ca23e41c8892a817b02f434d88e6817b020c0bc816511be2d5c40687c9011e024c05e88d9256623e205ec80b20be20343d380bd2546234a05ec5e1010620dc043867106224c8c05e8be711f105961c888a30c92020a0b0c13b2546254a0a6c019010505064b580f113b504f6049808d092903d607d80b68147386c04cc2b71759020e4928093011e020c4e880a3135a4a443e78829141a050404c8863027a25c40a689c10222252436986e50ce254c41cb80f52ad627f496c8a02829b020c049808f13a2028c4d692910f961eeca784141810627442d58a0c827b0e2c49240a3941a249405180830132218c49289d1011e024c959838b12e21f3c41487cd0fda16ac04890db1382280c16a8391295a259433888f303b606044fe409981062744045808f0126023404889250132084c10b8899141a4acc2d587cd0f9e1eac3f68829071625c450192a3072252b44b2899711e6076c4fe80bb03020adc4a386991ca9026604189d1124a04f44d6809301320be44e0413d826e15ac95f409981322492051c393113102661c98899002e03d2041c925013204f44fe8083113228341108fc112921b4c50181bd141a023c049808d012219d40519489132e0e5c05d818d070a08dc721413d924a020c44c808b027a2af40de839111e60adc5cb89e7127e0144425413d8132249207ac39111e5028e049808d01221f9c94e4099871625c2041c393124901e635e850309fe140403a8b89121600da02dc0990136037c0708ea4803701d4131401781061b6400d801703d602ec02b90db09fa148c3b6805b03ce259c015807901460fac2ef84e7182a163c1de80f50f860b148038c39149503d62ef8b5705c21be429e89ef02d601ba051c01b002e079c10e805701061b640f580bb131205041e78be122ba0f32041d0db00560dbc00d801703d602ec02b90db09fa148c3b6805b03ce00ac04184e729720f141448a5f01ee031448a82c48107015c01c4017814600ac09e801b0eda020c0a280fb102e1b6407a8937002e29aa051c0a300ae04f40a6802b0a4204f404188170ed20964956414d886a0efa051c08300ae04f40a2814d0072015c01586d9138a03d40518345048e0a6a0a6c02b0a4204f440b8c4b0ed103d601584fd0db2271407a8344810704f4290805721b6006c3b68083029a0f9c1f583cf077e139c223414d80361db40a2802b027a205c01b805702c208744b7814c82c3006c3b68145005604f440b803702c21b2c9de80bb114202520b0c4fd00361db40a2802b0a4204f440b803700ae059483d854902c1059600d876d028a00ac09e8817006e1e4c02b909d210e0586600814da9723b9209ec4fd0a42051400d876d00ae1e4c2ac813d108e00b41d594ef289104f61f5835c819b1e4c029889c8107429c041810703d1) (q (ReplayFast.packedGroup 6 0x7d40d08465013616342c884fb035e1d0400188b310b621a20d0c3f910ae0884551419f8ad206aa0c5c16f16ae4a2407f818b137608840b8816314b905c60de819e82df06840228b9d02e203fc022816f21da20543ec81a5010206f40d6881f0ba20e5c109838503d2460c47441ad8b4e16b498d8b86834b05c487688150fb201140b78b6f0b5650840614171808a15d42b4855f14562dec86d8b8682df01140b88b9d21da20343dc80c3034a02045b5917302dd069602281a5155203fc1ac806e834b01141d24171808a15c42b4816f82de039a07fc04501fe1c6c0c581710186006431780ff07162d345ae8b55161a1ce451c8b4e82e30fcc0c540ff834a03fc0b880c2834b011459740ff808a2cbc59188a50b5e2ce454d90ed102a1f640d28b57164e030c26d9421161a18bc50a85a70b5a096412d892701022cac0cd85df0a0e03fc8a983e508562a220d2cb23153604ec58641a1808a1dd20cfc605217105be1f68b7a824b0f9c0b74063836a06e405d9365012a018a07ec221179903d62ce808081ab3e2404040a7855a18ec4f24079814e0fb403c8075142e049202ac055019b015c1ae405586ba15ec11189af042601546318c3119121b3443f85a70b560204282950701a9015611189af06ba15ec1098ae729521b1c43f83930b4e16ac55480810a0a541c31b8af4808332fc65d956f194500fe6ca95151abd00be5848b1d21a62ca200dce11005e321c565865d190e01040068081007e361c00b81a11a8203f409b92bd00362cf2020cc871596010401f81111962020486d82231a8213dc1108d87051636040408d8306022fbc4b7882303524592020c081007e2b0486d8d4109ee088c6c3811119621b4c1458bc11b06197415b8b970122015437280f510461194a52403f8cba00bc01f8d81190e355c04083011596361c4f080bb02f2360c0cf8675274e039c16a84650352014c60f403f990e355c0058cb1066200bc04082b71b0e1b4401f86710cd6119495885d716cd00fe27c8b6905aa208c0d487c915b2305a017cc87159619740178e111b0e02ec0de87f112de06941118a8c805f321c4f0803f044601041c58ce9037a20d442981a721be2fcc066802e8083383427f8505005f0564017403f990e003402084ff01fa0e2c01f4041801a321c4f080411c1a06f441a8853034e014c3c983050d15010600b8d570ac206b401fc02f19d1006e6438acb1736321c4f0800b196254645cb81a7056e006c03a8a37016a00fc8b3805d128e0ecc02041ad8716321a017cd831a46136c6c389e1037a069c6c085d50dda032c6ab8505263646442d38bf317b200d40108287137e00ba0d3c1bd056e0e1451b866f10c106964f081a1034702ec0408179037a014c3c9896f01de0ef4238818c8343350408b814d15f505be1fd816e833f157426e80ca818f476c19d80c725d9065e05d81790702251c0898062810b02140cb8d86810b04ec0424197832e2eba0ccc56b026e2fc20cbc63f1b2d06561e0836483270fe41ae4191a1da376a0c7cd5921ea33720c5c0e70c8e039c32680c281e3038c07841678cea1e72045c63101cd020604080450316022c0408167162e1924607416787222922045c08100de059c51e808b01021924596838b16a1022e0b38c7b031e28f4045418f80de02020c5cb8b010219246b3408181022c6c6b4408197220b6c0b38ce5147a35cc6b880810cea274c319864b050e039c07c83f31aa6048469e41878c7a039a0c2c6930cd105e610e94c4812319c433b809082ef0fbc07341718c8e05ae1f980e682cf2ae40b5816702e20e4c63e89af18ee01bc48982b714aa10dc03a90e92446096c439417195e62bc43248aa682d70e2ca5f416795ae0e4c61d40878bde00c415f8341027a021ca744165935e268209fc627027d058655d8d4682b316d4576415799ea33cc33a8cf0829b15ac0234139872e06a4aa240478b56011a09ac05b147a04d207bc05b0269039e073871f0c9203da073cc5115c20d746068ccf18a2039c6898a3d29c9039e6068ccf0c9e088409d80e7029a3034667864f04421c7c09c945128a61a1468c40e7981a333c32782210e3e1fb4413814d02723f0498d8ca11a32039c5f7414d99ee1c7c683956f1a31050604c85e71c3504e662881390b6e16e457081bd00a61e4c458413996c205041a086bf0d761b044c3871f0c4606f4429864500a61e4c182896f009e1f0c09c8d190196344a0a0ce8518a2188c0de89e714ea13cc68c85a70e3e0534282835d028204ec570414da93e3464689871f0cea169c5b086d10dca208c3f4882509e60d740a682870bb6558c96282a30d0632820a6c6b9029a13243fd414d8d822e3a0a0cd07158a4e9468940cf8bc2033c5ab413d86821dea09ccabd109609e208fc755044228ea08ec6d711d5045606e80e10b85039e5b085ad1a3103962f090e9056e488c0ce898e81a30fac0b740bd817a0e82067c07d2301031e0638bfe818b031408a40c784b2092a062c33b00160e9c5e39402817b1e2c05e40038006034205ec0030e450296744819f001902862c1802b0b09027e12981590d621acc2fa87e50a31024e146905304863812048cf2f050d023e6dd821e811b42ac2c6408b8716338a041c3ef27a902066bb8b930c9235d203fc3d707be189203bc139166d01865828b030cea) (ReplayFast.packedGroup 6 0x2b920bcc003160905de0018c4082e3000c61a416f800631a20b3c003194905960018bae82bb000c5fd4159800630a20a6c0031859051e00188f48237000c6cb4113800634ba088c00319e9040e0018d6281ff000c66140fd8006352a07bc00319a903a60018cf281b3000c64e40cf8006336a05ec00312e502d60018c9a8167000c5e240a7800632fa041c00316b501e60018b0680df000c5ba406b80062c7a032c00315a1018e0018b3680ab000c5a3403f80062bba01ec00315a900a60018aea804f000c6a4401f800601540018027010203f46ca806f293600a4695801f01ce135c6058d47002e139c6af85bb0aba412c48d8e650b05007e00180291a56009c04080fd00de3654a4d806b0f3a007c0068d9309b606646a38017024e357a00fc00300de088c0148d2b1b2a009c07e949b00d602044ff8bc1003e00fc0d4803d1a8e54a405a8268807b000c6c984db1b2a1b4c3ce851109ee4c743e587cf0f924b1441487d50bae1b942e786710f12318401e403f800600fc1cb806f005234ac6c984db0446009c0408d9513fe0e0c0f381e921be013c1c286c10d76212c09893391a8e0f1c5f885d3084200f201fc00300de088c0148d2b1b26136c0138d95293601ac87388230f4e00fc0d48a9d03d100fe0018027010203f4037806b007e365200fc003004e020407e806f00d636544ff801f006a044c0168397035200fe01f9545002e351a014c00301fa01bc4ff80bb02f201e4032800d0052088c4b7806306520eec089834e80f3000c0378d9301fa04ec18a406b80061e74a558003197601ac006950103521e741b88027010203f46ca8d9300f2005c6a38199029a136c69540798006009c0408d931b2a27e46af803f174a0b5410c82150cf619f405e406b8006009c1b6811117962962032c003004e020407e8d9507da351c0a681171605009e3ce8003295601940de876d0006019407e89ff004e01ac42982b30335009e00180fd00ca06f401387931b263f0403c801b13fe1314430862701060a1a03cc00300ca03f44ff807900de17540de87930eda1564285802c80f3000c07e879d027652aa037c003133e2c0a032c00300ab0ed4678404d800632ec65f86751985012e0018c9b02ce043a022cb150101006627f808080070064001816f009a012a00cc04500aa0fbc032806f008a01546098019147a431c52e82bf251220f2032c06f008a01546098019147a05c202ac00304a901161ae8019000601bc2f08a3d0206033c5f1818900fa0c5c138401980de0064001804501ee0d9a026c38b2161011602289aa803305bc1ec40038032000c0bb4019808a03fc00c800310d5004e1f88012803301bc02a804d003101562f391c701b203a415e89b0809b01bc2f3829900c9006607f804500320d741f6806f0006179c040805502b2064460d8415009a13e4698405580de019400c80ff008a0d741f685e7238e0f8403c88f700aa051c4e48ac91676138c1dd80b1023501e607f804500320d7403784290db2000c0c8880b20be306c0408de90ce2103a032c003008a03fc3a5400381fe01141ae806f222601940c082b70ce201e400183ed01c602cc0ac89b500ba320c57e400380de01940c08693003223a49fc80ff0006014688985e717622e240d382b71c36021c6f58f8d00a20a44138408786562e7c450407980de01942f380ff00320d7436c842900f21be40ce407980de019415b911300f202ec9b283bb128d01e603780650bce03fc00c835d010e061435540658006192407f804500320d7403c84290db201bc03283ed0bce36140b28d3f0c4215a4486937f18b901e603280ff008a00641ae83ed02b20644405905f00f205bc6c2816521e101e607f804500061924704406581fe01e4032804513aa16b40228c0680cb011407f801914ca000c03280a702b90596673839b195d029e0018649046a0e6c053415d808a21b40ae4065808a36146928d5909b6019203cc06f00f203fc00c835d0bce1b6428284290df21b0a03cc06f01fe00641ae85e700ea061435580ff008a000c03c86491b0901e607f8079014e03fc1c7816480f303fc022800300f205763248d5480f3063c07f801900de029c889835d0736057403c818c831f011407f80190006192465741858bce24340c28284831b0114040819f136a05640c7819109f206320cfc04514de32ca0cec6c31c3602dc9ca80b7056e373a0c6c8150fb2202c82f880d0f92011404089b50b1a119493686711b3a3494a108d84831702cc0774177974e03fe00c80fe820741e45ab40ff800603fc32680e681ff01bc1f9943701fe0fbc8638103033a43a4567806f286e0fcc07f90c7020606741f790e906461b8440687b902de012c1c58b7119b105be324800282070fcca1b80ff0006040c32483230dc220343dc804b17b60e4440941038c9234da07ec79d07162b341c880fc81ff236c11c839c810706f40298bd7031a044c1c286c10d761afc11b8285106a1c84472807f28c225bc5f9400380062c8403780ff02de28f4558800382de03fc001808301e201ba041c16f000603fc03780810b5617846d68e1b016e19c464185710106039a001c0ff0316000c040830f1375000e0c5816f000615c40bb4003833e16ac0c5894302de03fc1b890ed142a207c641880d102a12b41cb867106061f243ec897f0206))) (q (ReplayFast.packedGroup 6 0x1242011ca3d003e04ec0118017011a032c08c83f309ce071c10681b308ce410c0fa81f3023a03b401a828500fd06ce0c6815100dd047626381f48233008c068c1df07e6039a065c683018e4d645e98884811b008c35d944907fe52e406840238276012451e801f00461aec36294490456046410c8a39297206cc065811d16e607dc23383970b5602343744219803e077c2ed8219045d046608c822c845f06640cd8113066213dc2d5880310460772115c1c7003e032c36c822981ce077a011c13b004608ac0ef82290676158c97642298276008c0e384e70456077c114822315f2493c90786f8804708ac0ef8a3d286e0964011422d874e476c5b94023a86e324401181b92a0108ae51e801f027608640c6863300dd086610c811b0c66059210cc4670b5654b20fbc4db0235008e2ef802319222dcc0fb90fd061904760c6819b0226063c33a8120819708640c68113023a032c0c742198366119c24887a50f8e08642c685ab01fa1edc081422986de134c2c2901883db05ac0e780450102026c1ee81ec842f01bc0d8818d01f60d7a0f6c76d0059073e0b581ec805f073c9698229042e0d7400d802307160734005833b2a020e9c01782f2842f085c00d402f835206e40b58197005d08a62b5800c844f03ac06d80e11221089661e85f8837706ec00f407780ee062210fc4c503e9086e0c686750225086682881a4842f4b4c10ac39303b1084e00d8253009202b2107c20713e5039e04580e7018508362d585a90205082e27b824881cf18e4073420989ba039a103c55d01cd080e2b380e68403161c28741fd8b0e17020fac587090d07ce2c384888103167c04041ed8b4202020eac5a3010107462388080838311e404041bf88fe02020dec1bf010106de2408080834f11ec040419188ea02020c5c5b7010105de2dc808082df0704040416b837a02020a0c50b010104d628680808257141404041178da22d9a084d1130281024e189809280bf444c02f40f98db20f52071cb6314f1019646a810880b3431c52a404980924b4a025c56113e5012605a80e300ca043c09580590096018c0878191108603e40cf84db13e6192c0b5804880cb038c05a806503a6043c08b812b826a077a08bc10f02ee177c095816f002e0ffc0cf811707d60e6c5c281708257018c2ef810f0322136c421851103161e9c3dc81a7036e080400a80e709ce311464a84990a36119404e813124c646440f688a10256088c1129041012a0ba41a280a10a6a0a520d3c511033e012485e418b8a22018c42187d502a200540cf804916a5005600a8a3882a3192c07341358c66018a08bc15102d5019604080b500ca043a078c5df0db61ffa071c3f9021e02d4071804b0276074c078884300c603ee31980f903bd03c60b7819f0092223a071c13b108629540e940758b062152007c00f00d5019603280f102e2038c00f8587108604ec0c8807509b603ec0b78017033e1da42a989f316ca553a078c0e3003e161c42186d300ca28f409d8177032201d41cd84db105e154c0788769009103c636980650276064426d80e3003e28f40bb839b105e0d340788017188903c6071801f00ae28e40b7813502ee038c00f85870a2207d409d819100ea136c5e180e700c603ec0b886d3073618cc078882e81f72f0c07385110bc216ac42180fb2946119442b8671022e20a43ec942100921a345ea4117908652b45b481df002a067a07dc8430f9e1f2441487d5295a50840ef80150091038eab7819125a604ec032c06503e6019402c801f01c605bc08b800d009603ec113817081f7038c0b785ab069a1b4c5f788230f9251940e8806308ae18cc62280f1809228e40ef40e3aade06441f680e70c7a0fe400d4059821e018c02c80a58c66077a02cc2b7016a024400581710da6016404085e7016e119405288230b561b92052c0b50f92016404094df033e029400b94a302dd02963e487a71086016404082b700ca4acc0d481d513ce0e14029929d0d7e0eac0c88e1b031501660718058810f0adc6e58e1b172e021c4a58ab680b3016420d937b034e372c085928280b30adc02c80a50d7e07f407d40a580b6069c103805909fe03c415b92b1016e386c101848113020ba44778277109629ec0868f8d076e0f6c9e180a4840f081c07880b70902260a103c0f10036179c09f420380b60adc70d808684031414a9d41ff831a044c2d68b69154a07743388181003d07f60e0838683f702f41c5884283f303dc06c87eb0341039686380e483ef0d0c32141f580ca07ce1c7817683e30e4c03c41bb8bb20a8c9c040838716020a020c1bb0101000e001804083df000c604416180060582017c003005d006e001801a810b000c042400f8006003a048c0030121055e001815683cb000c57b411f8006047a0f1c0032055029600180a480c3000c0304077800601da006c0030019057e001815e83c3000c39241df80060a1a056c00301590776001825e83b7000c3aa41d980062d0a0ebc0031475074e00189c2839f000c58441cd80062bfa0e4c0031661071e00187c28267000c09941c580061e220e1c003064d06ce00182d08363000c4cc41af8006226a0d6c003140906ae0018a0e834b000c6b041a1800633820cfc00318e5066e0018d1c8333000c65141918006316a0c7c0031a3d06360018d2c8313000c55741858006) (q (ReplayFast.packedGroup 6 0x1e001806b02b2001c31f801a800f000c035815907e60542002c16b00450006a808003044200b409e80230086001406d803b008a07a40f3804f2742001c146803907060e1c1dd83b7009a000444183e904c230940074001800e000435b82270be6153c290858507de0952000c00d0b8a001c0ef80eb008e1b0c01981450bc21454029800102864f82029c425080d01360018221000e010c1af820d0dbe011c0a28bc10b020a7c80e4047806e0f4c03d4039800e000c021884b07c20fa401c40458006010c01d9501044200b409e802303960dc41de83c507860e0c36086bb0d7e089c3338691099a0a342a8820d1e063f8c8058f3309e2048c17a91848077036c001822108e611f49d083bd0eda2b22002c003044200b40118043004e07a40228005016210f2000c17b000200ec30594011df501160018043044200b4013804f03ce07a4011804506be07f406b83ab1d0a03045dc8ac906861dc41f380f902aa174c0474045800608840168043004e079c02781e92a0204f4011804501ae02c40858107008e0edc02680a90b8a04a41e98200809b000c110802d1d4a0de41cb81e9013a013c09e8023008601345e0800d00da083450581df240e024c0bd86010001013603d80690ee2199c36c8615041a297c02a80c300de059487384db278a1262023c00300860884016802703d2079c0278045021a02c4752813d00460e0c35f83430ee201941068047191e14845f281c700ce412a023c023041a0e0c0f381e902160f1c1a180030442013c08680b1027a05242e9824f008e058c90781c72532412a023c0ad1e823e5c2e68f98808b000c0218221005a009c07788610421010e02d82208047008c04d80d301ba037c07088b1039d008e0018221005a008c0df81cf03aa13346df402d8d6a0e1c1c286bf20d1008e0018221004604f401381e903ce013c443884b006e0e1c02281351782254458881d5001a041c3328bf50a7e0edc1204027843a0942011c141036e0752008c18f0226086c16a4003800605ac00880bb14c221f40d140118046006c008801f0bb2000c0b5808500a654043c9807f0a26009c1cb802d039e07542d384f30d8221441c382a328b20124198804c805b009c1cb800302d6014c3c995010022007c0428465013653b4a59945b10c2077c0d384c500ba011435c86bd005a4fc431240278022007c001816b010a560c1c186c103aa020402e84650b4e54b40ef4011800605ac15b8c17070a026c0df809880070044013801f0086000c0088085008e54040534047831a119c2d5802300361764369808d0d660cbc9cc83830f9e0e5c41495308087000c00881ad0195000e00880030176298443e80ca800702140088047003e19d4011801b0bb216acab78075031e005c0cd84f700060a8c885949700860662001c5ab070a0e1c1cb832f06762144369800280eb55bc27c86d103fe208c3f4880318421962023c011004f0adc4f3805b070a1afc05140118046006c04281a9008e0124008801f0bb2028405d80270566507c1dd8094804f008c00d80850352011c0248011003e176405085ab012e02bc03a802717de18fc02a40278b56029c01386d3066203b203ac01707da446403a40ed89ee434498e40af8046006c00f85d90b560dc4411882710521f7c3e486fb0fb24acc98e8465180204942679319004e05840b3908f0d5218fc88581010ec1028600f85ab00061b4c198808d2ade19d45f782d51046063c3e48017263a066a046c18d08ce492408b84f7034a005c0134011808e02142d581b503520adc04683b12ad6119433892b30f9e20a4372801103be28dc02f408d8046042412a40478046006c023808d0f9a1fb4341800b0375023602381a9010a0234005801e808f02142d581a9012e011c00b80a1031e07fc85590dc81430fb434191190cae028442a4047867606e40d48097010a008c00d80af074e065c0238187004d011e1018046815f0cec2d5819b263a1f343e787ed1052077436d80af003e179c0ce40af831a086c30c92db0dd5023623392b2810b03b40578085011a06ac01195010f2601743608019070e056c20082b3084e195202ec0530f2601fc02e950103aa0204a7694b317e6131401a85e92a4e2e3a03fc12b00fe0202076c0af010a044c0fb8023003603b400f85d908ce540407f80490662040c00b80fd09ee12443d487e10f761bfc98c4103841a040c0af895681db02bc04682b702120e12057c085011a008c0da816b01da0adc2f3805f1c3619b405789951762106a076c16b0352021408981f70236008c00d801f01da005c1068275020503b6089820b01f9032e05d896f03d6298411183bd012a0e0c1a1812517ed02365598023804605ac0f680530f2601fc08a808d098a07543608141026a0e0c61e802d07760b72046c1ed02d6014c3c9807f022a056ca3086c106860d04027887303a901fe0bb818b1161008e0248a3d003e04ec01185a706be005c03f81c7011a119c0fb952d03be28e48ed8014811b06340d88113002a19d40ef81dd0bb61b3c411822f0fd2151a03fc023027628f400f807f08ce085a03fc02306be005c51e813b043e169c024807f0d06540415781b526e607f426484bf208a3f3c0e2407f803e01fc0ef81c50bb60044a96822f244213dc07e407f947206cc03f80fd2ade009a03fd2472552) (ReplayFast.packedGroup 6 0x18007000a002c0028013000a00040018007001e0834004815f071605c40118207117900160008003000e003c002801101d206840888209040e083caa786711e2a055a000c00503b600240018015001e0014003820d0092016c00183ed000e00040e9838b004a068406c801d024e003200ac00307da003c0028009000e007c0ed804907e6006c2ec838b02ae07e2007c00503b6000c00a83ed000a012400c80171d560034003800f071600040d0811102ae0074025400f8006004400781b7037e001400a83ed0032005c755800d03f6012400383f5071600040d08111003a15844f98671012237f41588037004e4fa40208145025d005e00281d2802b00140ed8003000a004400380490002074c1c580150342044435180f703c6081c10785cf02ae1f5400787a71061003e00c8007001e3a6c251401582760d72002c02b009200140018007002200540c0867100020e4c03c803b07e600c200ac02b002a0122004c0110db6005c00480c4802f005c02481da802f0e2c0e680170022000c00385df07e6139c0e383eb07fe00a4106835f00420db456e4029800e006445c8097022a0352010c003000e08341af901a802f010c001401580020e4c00b40118006034412a400f803203d2001c00303b600ac001c0490006074c00780010726005c008805901c9004600a800f00020e4c00b800300f20adc0488009007a1b4c008802900ee02940c085e70d2602dc9fc846500a253040e04015801e00041c980170006004421b801b0c7e01da008c00f0012000c1c9803d035e000400b8079056e0244008832b031202940c08963075600b41c282eb035206f412686ad0ee6533a008c00f0002005c0018079056e0244004803d0da60ba46e5802d049a0e5c1a3400f83ae000e1c58015002204c400780030002044406781c90342078c09b800d04464b5407b853328410056007800307160734000838b001e000c05e8021001e000c0414011801e000c0418001001e000c1c581ef022200540e481e303424b1c93d87b90ce219dc0ab87d503be173c93684cf0022007200ac00f00060e2c08881ef005e005404f801a802b000c05e800102760074052801504062fc428d80390f820cbc3a4402f801e000c000838b017a084c010c63303be00540a8400f801e076a00ec4db01ed000608781e107260e44000817880270e2c05a4011977e0702005c38b033d002600580110066002c36d8009074e0cec0ca4009aa020b2c00091db00120074009801100161b6c0648153001a0bb48f78183020a160400a802e803b004400586db0192540409680f1005d004600582cb0002031c00d82150091002e005836d074e2dfa005c00b004200741d391db01c61adc112825480170e9c341800b038a1a541658001003e0a8ca8081a9067600fc9ac8035000e08342c9801100870fb40c940358266054c01a86dd06d500fe341800b038a1a540ef82cb00020acca8091db067600240b7803f145a039a01fc14f0266098c30d8035853e160476340338d060acc001950123b60cec36d80330266054c01a82630bbe03c416680f3025a0a7c2c08ec5006e08340a040358066096c01740338db6032200bc00300c201e400b803b007e00cc1f98121005100ce00d800303b1005e00180170063076400d4017800606bc07d8188801300240de80eb0092035c0ad86bf000617e4021400980120ca415782e68013005c35f80350066021c19d803100121afc35d86c111420c1c02280f50e420952022d4b329da189412a4035806a005c00483e9008900266e5801f009200c400d82e70d82000c151837f03aa119494a83930fde05e40048184806b008400b833b00620d0c35d86c11142069c01a80f4808b005c1a1833b0d761b0401980210322075407a837f05ce228401ac08904a900ce1a186c1109601cc05c88a105d607441bf81d480631afc2fc40178092000c00b8049006200cc0018035286e010e10a801a807700fc104820e807304ac3af4035803e000c0ef813f00361b3c33a808b29720fbc1fb883d156e05bc1518383290a558a019c2b702da4aaa018c049000607c2016c2b707020d041a1956b0762131c1c2805b005a00c40de8033017205a2019c0bf00422652018c2b707020d0cab583b1098e0e1402f897921060704275402d856e0e041a183850762035c0558979036e212a015c00503ad001e00380cc804708240874013840a25e2003c0130466001c1b7800d00ae004c1fc81c709ce0b1402b904100ae003400983f9038e139c7548f5f02ea3bfa009c3f90025005e1c981788027015c27e8013004600342bc883900e213241f5814b002e470c42581d28047015c0158521004500ae0b9800706dd008e27381c70045005e00b800503b5008e77f901902fe05f46fd90a71ebd004e3af8228800f00ac08f8b830056076c015801303ad0016009800507de003c087815100c5001600980230bc2000c0218005255a01f4003825c8047000c1104007806200d42f7800680272c64000400f87220002003c037057e21bc33684c7132900060078003029a0014003815d0442002c059814702b2070c104801302720002007c003000a05342d58221001602cc369800702ba00040ac81a9263a1f3c3e488290faa1b94a5685cf0ce2077c0f28ac704d9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39962 : (runProg 6 (evenMask 217) (s39962,get4 s39962 0) p39962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h75 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s39962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,Z7727,(R u1 Z3 1)⟩,⟨(R u7 Z723 7),(R (R Z4722 u120 120) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1759 98),Z5279,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u52 Z2620 52),(R Z6847 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z188 u84 84),Z4076,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z958,(R Z4873 u120 120),Z958,Z958⟩,⟨Z1914,(R Z5403 u90 90),Z1914,Z1914⟩,⟨Z2838,Z7061,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R Z4259 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5049 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5677 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R (R Z7253 u28 28) u75 75),Z3341,Z3341⟩⟩,⟨⟨Z557,(R Z4502 u120 120),Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5155 u84 84) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5858 u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3579,Z7483,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7767 u28 28),(R u65 Z23 65)⟩,⟨Z795,(R Z4754 u84 84),Z795,Z795⟩,⟨Z1793,(R Z5306 u127 127),Z1793,Z1793⟩,⟨(R Z2663 u116 116),Z6889,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z268,(R (R Z4126 u84 84) u90 90),Z268,Z268⟩,⟨(R u52 Z989 52),(R Z4909 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u98 Z1963 98),(R Z5452 u124 124),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u52 Z2884 52),Z7123,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4304 u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,(R (R Z5072 u84 84) u127 127),Z1205,Z1205⟩,⟨(R u98 Z2177 98),(R Z5740 u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3386,Z7298,Z3386,Z3386⟩⟩,⟨⟨(R Z594 u75 75),Z4566,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R Z1574 u32 32),(R (R Z5184 u84 84) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6731 u75 75),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3665,Z7581,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3986 u90 90),Z7833,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4787 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1826 52),(R (R Z5338 u90 90) u124 124),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2680 52),Z6928,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z296,(R Z4172 u84 84),Z296,Z296⟩,⟨Z1070,(R Z4935 u124 124),Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R (R Z5507 u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2963 121),Z7163,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z467,Z4351,Z467,Z467⟩,⟨(R u121 Z1279 121),(R Z5096 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R Z5777 u124 124),Z2223,Z2223⟩,⟨Z3446,Z7408,Z3446,Z3446⟩⟩,⟨⟨Z644,(R Z4615 u124 124),Z644,Z644⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5214,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6780,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3715,Z7627,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4042 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R Z4846 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1862,(R Z5374 u90 90),Z1862,Z1862⟩,⟨Z2758,Z7005,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),Z4232,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5000 u124 124),Z1108,Z1108⟩,⟨Z2053,(R Z5557 u124 124),Z2053,Z2053⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7212 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4399,Z503,Z503⟩,⟨(R Z1388 u75 75),(R Z5129 u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u48 Z2249 48),(R (R Z5814 u120 120) u124 124),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3519,(R Z7449 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z4688 u124 124),Z683,Z683⟩,⟨(R u98 Z1739 98),(R Z5257 u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2538 121),Z6811,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3778,(R Z7693 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7737 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R Z4728 u120 120) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1763 98),Z5286,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2630,Z6865,Z2630,Z2630⟩⟩,⟨⟨(R Z192 u84 84),Z4099,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z967 u84 84),(R Z4882 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R (R Z5407 u90 90) u127 127),Z1922,Z1922⟩,⟨Z2848,(R Z7072 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R Z4271 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R Z7260 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R Z569 u28 28),(R Z4510 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1499 u125 125),(R (R Z5162 u84 84) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,(R Z5863 u120 120),Z2310,Z2310⟩,⟨Z3610,Z7494,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,Z7787,(R u65 Z27 65)⟩,⟨(R Z806 u112 112),(R Z4760 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1799,(R (R Z5310 u120 120) u124 124),Z1799,Z1799⟩,⟨(R u52 Z2668 52),Z6894,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z284,(R Z4131 u84 84),Z284,Z284⟩,⟨Z1046,(R Z4915 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5478 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7132 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4310 u90 90) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1210 96),(R (R Z5078 u84 84) u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2196,(R Z5745 u124 124),Z2196,Z2196⟩,⟨Z3413,Z7303,Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z4579 u120 120),Z599,Z599⟩,⟨(R u96 Z1581 96),(R (R Z5188 u84 84) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u48 Z2402 48),Z6743,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3674,(R Z7591 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,Z7839,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z4798 u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z5355 u90 90),Z1836,Z1836⟩,⟨(R u52 Z2684 52),Z6941,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4182 u84 84) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1075,(R Z4944 u90 90),Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z5526,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z7173 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z479,(R Z4363 u124 124),Z479,Z479⟩,⟨(R u30 Z1305 30),(R Z5103 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2237 u75 75),(R (R Z5786 u120 120) u124 124),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3469,Z7419,Z3469,Z3469⟩⟩,⟨⟨Z651,Z4631,Z651,Z651⟩,⟨Z1659,Z5223,Z1659,Z1659⟩,⟨(R u48 Z2461 48),Z6787,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3735,(R Z7648 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4049 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4853,Z917,Z917⟩,⟨Z1893,(R (R Z5380 u90 90) u124 124),Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),Z7022,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4241 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5018 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2078 u112 112),(R Z5575 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7222 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4410 u120 120),Z514,Z514⟩,⟨(R Z1392 u75 75),(R Z5134 u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u48 Z2254 48),(R Z5826 u124 124),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3546,Z7456,Z3546,Z3546⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4699 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),Z5264,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u121 Z2547 121),Z6815,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,Z7701,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7751 u28 28),(R u1 Z15 1)⟩,⟨(R Z754 u75 75),(R Z4733 u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1773,(R Z5290 u124 124),Z1773,Z1773⟩,⟨Z2655,Z6875,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z4895 u120 120),Z973,Z973⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z5412 u90 90) u120 120),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2863,Z7078,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z366 71),(R Z4282 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5062 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z5700 u124 124),Z2136,Z2136⟩,⟨Z3373,(R Z7273 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z586,Z4539,Z586,Z586⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5170 u84 84) u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5868 u124 124) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3642,Z7547,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,Z7793,(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R (R Z4765 u84 84) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,(R Z5321 u90 90),Z1814,Z1814⟩,⟨(R u52 Z2672 52),Z6898,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z288,(R Z4144 u84 84),Z288,Z288⟩,⟨Z1053,(R (R Z4920 u84 84) u127 127),Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R Z5497 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z7152,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,Z5755,Z2209,Z2209⟩,⟨Z3425,Z7349,Z3425,Z3425⟩⟩,⟨⟨Z621,(R Z4586 u127 127),Z621,Z621⟩,⟨(R Z1605 u127 127),(R Z5194 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u48 Z2411 48),(R (R Z6754 u28 28) u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3691,(R Z7596 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z877,(R Z4824 u124 124),Z877,Z877⟩,⟨(R u98 Z1846 98),(R (R Z5361 u90 90) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2731,Z6970,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),Z4200,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1081 30),(R (R Z4950 u90 90) u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u48 Z2032 48),(R Z5531 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z3030 57),(R Z7184 u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z488,Z4376,Z488,Z488⟩,⟨(R Z1363 u28 28),(R Z5107 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2241 u75 75),(R Z5793 u120 120),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3489,Z7429,Z3489,Z3489⟩⟩,⟨⟨(R u30 Z655 30),(R Z4643 u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5233 u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6793,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3756,Z7669,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,⟨Z924,Z4862,Z924,Z924⟩,⟨Z1899,(R (R Z5387 u90 90) u120 120),Z1899,Z1899⟩,⟨Z2825,Z7031,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4246 u124 124),Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5033 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5582 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3321,(R Z7239 u75 75),Z3321,Z3321⟩⟩,⟨⟨Z519,(R Z4415 u124 124),Z519,Z519⟩,⟨Z1447,(R Z5143 u84 84),Z1447,Z1447⟩,⟨(R u48 Z2259 48),(R Z5833 u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3551,Z7469,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z707 7),(R Z4704 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1751 98),Z5268,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2556,Z6833,Z2556,Z2556⟩,⟨Z3818,Z7714,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7759 u28 28),(R u65 Z19 65)⟩,⟨(R u48 Z776 48),(R Z4748 u120 120),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1788,(R Z5301 u124 124),Z1788,Z1788⟩,⟨Z2659,Z6885,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4115 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z980 52),(R Z4904 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z5416 u90 90) u120 120) u127 127),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R Z2874 u120 120),Z7103,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4294 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5067 u84 84),Z1182,Z1182⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R Z5707 u124 124) u127 127),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3380,(R Z7283 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z590,(R Z4548 u124 124),Z590,Z590⟩,⟨Z1564,(R (R Z5180 u84 84) u120 120),Z1564,Z1564⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,⟨Z3649,Z7561,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R Z3967 u124 124),Z7826,Z35⟩,⟨(R u65 Z840 65),Z4775,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5328 u90 90),Z1818,Z1818⟩,⟨(R u52 Z2676 52),(R Z6913 u75 75),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z292,(R Z4154 u84 84),Z292,Z292⟩,⟨Z1060,Z4929,Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z5502 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7157,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4338,Z459,Z459⟩,⟨(R u57 Z1250 57),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2216,(R Z5759 u124 124),Z2216,Z2216⟩,⟨Z3437,Z7388,Z3437,Z3437⟩⟩,⟨⟨Z631,Z4606,Z631,Z631⟩,⟨(R u96 Z1640 96),(R Z5204 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2440,(R Z6761 u75 75),Z2440,Z2440⟩,⟨Z3708,Z7618,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4034,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z897,Z4840,Z897,Z897⟩,⟨Z1853,(R (R Z5370 u90 90) u120 120),Z1853,Z1853⟩,⟨(R (R Z2741 u54 54) u61 61),Z6988,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4223,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1090 30),Z4973,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2042,(R Z5548 u120 120),Z2042,Z2042⟩,⟨(R u121 Z3058 121),(R Z7197 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z492 u90 90),Z4386,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1372,(R (R Z5112 u84 84) u120 120),Z1372,Z1372⟩,⟨Z2245,(R Z5806 u127 127),Z2245,Z2245⟩,⟨Z3503,Z7440,Z3503,Z3503⟩⟩,⟨⟨(R u30 Z669 30),Z4679,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1700 65),Z5250,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,Z7681,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,Z4066,Z164,Z164⟩,⟨Z940,(R Z4867 u127 127),Z940,Z940⟩,⟨Z1905,(R Z5393 u90 90),Z1905,Z1905⟩,⟨Z2832,(R Z7048 u75 75),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z338 7),(R Z4251 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5044 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5663,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,(R Z7247 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z550,Z4482,Z550,Z550⟩,⟨Z1484,(R Z5149 u84 84),Z1484,Z1484⟩,⟨Z2272,(R Z5854 u120 120),Z2272,Z2272⟩,⟨Z3569,Z7474,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),(R Z4713 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1755 98),(R Z5274 u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6841 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3825,Z7719,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,Z7729,(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R (R Z4723 u120 120) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1760 98),(R Z5282 u120 120),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u52 Z2623 52),Z6849,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z189,Z4082,Z189,Z189⟩,⟨Z961,(R Z4874 u124 124),Z961,Z961⟩,⟨Z1919,(R Z5404 u90 90),Z1919,Z1919⟩,⟨Z2839,Z7063,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),(R Z4260 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5052 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5678 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R (R Z7254 u28 28) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z559,(R Z4504 u120 120),Z559,Z559⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5156 u84 84) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5860 u120 120) u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3591,Z7485,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3882,Z7777,(R u65 Z24 65)⟩,⟨(R u96 Z796 96),(R Z4756 u84 84),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1794,(R Z5307 u120 120),Z1794,Z1794⟩,⟨(R Z2664 u116 116),Z6890,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z269,(R (R Z4127 u84 84) u90 90),Z269,Z269⟩,⟨Z1023,(R Z4911 u84 84),Z1023,Z1023⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5462 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u52 Z2885 52),Z7124,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4306 u90 90) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),(R (R Z5074 u84 84) u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5741 u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩,⟨⟨(R Z595 u75 75),Z4570,(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R Z1577 u32 32),(R (R Z5185 u84 84) u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6733,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3670,Z7582,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3988 u90 90),Z7834,(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4793 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5352 u90 90),Z1827,Z1827⟩,⟨(R u52 Z2681 52),Z6931,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4177 u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R Z4936 u127 127),Z1072,Z1072⟩,⟨(R u71 Z2016 71),(R (R Z5508 u124 124) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7166,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z470,Z4354,Z470,Z470⟩,⟨(R u121 Z1280 121),(R Z5097 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R Z5778 u127 127),Z2226,Z2226⟩,⟨Z3447,Z7412,Z3447,Z3447⟩⟩,⟨⟨Z646,(R Z4618 u127 127),Z646,Z646⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5219 u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6782,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3716,Z7631,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4043 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4847 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),(R Z5376 u90 90),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2761,Z7016,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),Z4234,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z2057,(R Z5563 u120 120),Z2057,Z2057⟩,⟨Z3231,(R (R Z7217 u28 28) u75 75),Z3231,Z3231⟩⟩,⟨⟨Z506,Z4402,Z506,Z506⟩,⟨Z1389,(R Z5130 u84 84),Z1389,Z1389⟩,⟨Z2250,(R (R Z5816 u124 124) u127 127),Z2250,Z2250⟩,⟨Z3521,(R Z7450 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z689,(R Z4691 u127 127),Z689,Z689⟩,⟨(R u98 Z1740 98),Z5258,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,(R Z7694 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R Z7738 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R (R Z4730 u124 124) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1764 98),Z5287,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2632,Z6866,Z2632,Z2632⟩⟩,⟨⟨Z194,Z4100,Z194,Z194⟩,⟨(R Z968 u84 84),(R Z4891 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1923,(R (R Z5409 u90 90) u120 120),Z1923,Z1923⟩,⟨Z2849,Z7075,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),(R Z4274 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5058 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z5695 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7261 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z583,Z4518,Z583,Z583⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5166 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2313,(R Z5864 u124 124),Z2313,Z2313⟩,⟨Z3611,(R Z7512 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7788,(R u65 Z28 65)⟩,⟨Z811,(R Z4762 u84 84),Z811,Z811⟩,⟨Z1805,(R (R Z5311 u120 120) u127 127),Z1805,Z1805⟩,⟨(R u52 Z2669 52),Z6895,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z285,(R Z4134 u84 84),Z285,Z285⟩,⟨Z1047,(R Z4916 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z5479 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z7133 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4311 u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),(R (R Z5079 u84 84) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,(R Z5748 u124 124),Z2198,Z2198⟩,⟨Z3415,Z7304,Z3415,Z3415⟩⟩,⟨⟨Z609,(R Z4582 u124 124),Z609,Z609⟩,⟨(R u96 Z1582 96),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u48 Z2404 48),Z6744,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3675,(R Z7592 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,Z7843,(R u65 Z64 65)⟩,⟨Z859,(R Z4811 u124 124),Z859,Z859⟩,⟨(R u52 Z1837 52),(R Z5357 u90 90),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2685 52),Z6942,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4184 u84 84) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z4946 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5528,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R (R Z7178 u28 28) u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z481,(R Z4366 u127 127),Z481,Z481⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5104 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2238 u75 75),(R (R Z5788 u124 124) u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3470,Z7420,Z3470,Z3470⟩⟩,⟨⟨Z652,(R Z4638 u120 120),Z652,Z652⟩,⟨(R u1 Z1672 1),Z5229,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2463 48),Z6788,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3737,Z7655,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R Z4052 u84 84),Z141,Z141⟩,⟨Z919,(R Z4856 u120 120),Z919,Z919⟩,⟨Z1894,(R (R Z5381 u90 90) u127 127),Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),Z7023,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4242 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5019 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2079 u120 120),(R Z5576 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7224 u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R Z4411 u120 120),Z515,Z515⟩,⟨(R Z1393 u75 75),(R (R Z5135 u84 84) u120 120),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u48 Z2255 48),(R Z5827 u127 127),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3547,Z7457,Z3547,Z3547⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4700 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),(R Z5265 u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u121 Z2548 121),Z6817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,Z7702,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7753 u28 28),(R u1 Z16 1)⟩,⟨Z758,Z4739,Z758,Z758⟩,⟨Z1779,(R Z5291 u127 127),Z1779,Z1779⟩,⟨Z2656,Z6878,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4111 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z974 52),(R Z4899 u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1946 u34 34) u46 46),(R (R Z5413 u90 90) u124 124),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2864,Z7079,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z367 71),(R Z4284 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5063 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,(R Z5703 u124 124),Z2140,Z2140⟩,⟨Z3375,(R Z7274 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z587,(R Z4543 u120 120),Z587,Z587⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5171 u84 84) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5869 u120 120) u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3644,Z7549,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,Z7819,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z4766 u84 84) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,(R (R Z5324 u90 90) u120 120),Z1815,Z1815⟩,⟨(R u52 Z2673 52),Z6900,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z289,(R Z4149 u84 84),Z289,Z289⟩,⟨Z1054,(R Z4921 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z5498 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7153,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4326,Z452,Z452⟩,⟨(R u57 Z1242 57),(R (R Z5084 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z5756,Z2210,Z2210⟩,⟨Z3427,(R Z7359 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z625,Z4590,Z625,Z625⟩,⟨(R u96 Z1637 96),(R Z5196 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,(R Z6757 u75 75),Z2413,Z2413⟩,⟨Z3694,Z7612,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4028,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z879,(R Z4825 u127 127),Z879,Z879⟩,⟨(R u98 Z1848 98),(R (R Z5362 u90 90) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2735,Z6978,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4211,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R Z4963 u120 120),Z1082,Z1082⟩,⟨(R u48 Z2035 48),(R Z5539 u120 120),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3031 57),(R (R Z7192 u28 28) u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z489 u90 90),Z4379,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1364 u28 28),(R Z5109 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,(R Z5794 u124 124),Z2242,Z2242⟩,⟨Z3498,Z7430,Z3498,Z3498⟩⟩,⟨⟨Z657,(R Z4644 u124 124),Z657,Z657⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5247,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6795,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3758,Z7673,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,(R Z4058 u90 90),Z161,Z161⟩,⟨Z926,Z4863,Z926,Z926⟩,⟨Z1900,(R (R Z5388 u90 90) u124 124),Z1900,Z1900⟩,⟨Z2826,(R Z7038 u75 75),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4247 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5034 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5584 u120 120) u124 124),Z2083,Z2083⟩,⟨Z3322,(R Z7243 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z546,(R Z4416 u124 124),Z546,Z546⟩,⟨(R u30 Z1450 30),(R (R Z5145 u84 84) u120 120),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u48 Z2260 48),(R (R Z5835 u120 120) u124 124),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3563,Z7470,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),(R Z4706 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1752 98),Z5269,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2560,Z6834,Z2560,Z2560⟩,⟨Z3821,Z7715,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7760 u28 28),(R u65 Z20 65)⟩,⟨(R Z779 u32 32),(R Z4749 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1789,(R Z5302 u127 127),Z1789,Z1789⟩,⟨(R Z2660 u116 116),Z6886,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R (R Z4905 u84 84) u90 90),Z982,Z982⟩,⟨(R u98 Z1951 98),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7104,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z386,(R Z4295 u90 90),Z386,Z386⟩,⟨Z1183,(R Z5068 u84 84),Z1183,Z1183⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z5708,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3382,(R Z7286 u75 75),Z3382,Z3382⟩⟩,⟨⟨Z591,(R Z4551 u127 127),Z591,Z591⟩,⟨Z1566,(R (R Z5181 u84 84) u124 124),Z1566,Z1566⟩,⟨Z2339,Z6716,Z2339,Z2339⟩,⟨Z3651,Z7565,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3974,Z7827,(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4776,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z5332 u90 90),Z1823,Z1823⟩,⟨(R u52 Z2677 52),Z6920,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z293,(R Z4167 u84 84),Z293,Z293⟩,⟨Z1062,Z4931,Z1062,Z1062⟩,⟨(R u71 Z2007 71),(R Z5504 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7158,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,Z4346,Z460,Z460⟩,⟨(R u121 Z1274 121),(R Z5090 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z5762,Z2217,Z2217⟩,⟨Z3441,Z7392,Z3441,Z3441⟩⟩,⟨⟨Z632,(R Z4610 u120 120),Z632,Z632⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5205 u90 90) u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6772,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3710,Z7622,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,⟨Z909,Z4841,Z909,Z909⟩,⟨(R u98 Z1855 98),(R (R Z5371 u90 90) u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6991,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1093 30),(R Z4976 u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u48 Z2044 48),(R Z5549 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z3059 121),(R Z7198 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z497,Z4388,Z497,Z497⟩,⟨Z1376,(R (R Z5113 u84 84) u124 124),Z1376,Z1376⟩,⟨Z2246,(R Z5808 u120 120),Z2246,Z2246⟩,⟨Z3505,Z7443,Z3505,Z3505⟩⟩,⟨⟨(R Z674 u46 46),(R Z4683 u120 120),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1701 65),Z5254,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6807,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z7684,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z165,Z4067,Z165,Z165⟩,⟨Z941,Z4868,Z941,Z941⟩,⟨Z1908,(R (R Z5394 u90 90) u120 120),Z1908,Z1908⟩,⟨Z2833,(R Z7049 u75 75),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),(R Z4254 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5045 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R Z5669 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,(R (R Z7250 u28 28) u75 75),Z3335,Z3335⟩⟩,⟨⟨Z551,Z4490,Z551,Z551⟩,⟨Z1485,(R Z5151 u84 84),Z1485,Z1485⟩,⟨Z2277,(R Z5855 u124 124),Z2277,Z2277⟩,⟨Z3570,Z7475,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R Z4714 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1756 98),(R Z5275 u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2613,(R Z6843 u28 28),Z2613,Z2613⟩,⟨Z3826,Z7722,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R Z7734 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R (R Z4724 u120 120) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1761 98),(R Z5283 u124 124),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2625,Z6852,Z2625,Z2625⟩⟩,⟨⟨(R Z190 u84 84),Z4086,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),(R Z4875 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,(R (R Z5405 u90 90) u120 120),Z1920,Z1920⟩,⟨Z2840,Z7064,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z344 7),(R Z4266 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5054 u120 120) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),(R Z5684 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,(R (R Z7256 u28 28) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4506 u124 124),Z561,Z561⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5157 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5861 u120 120) u127 127),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3606,Z7490,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7782,(R u65 Z25 65)⟩,⟨(R u96 Z798 96),(R Z4757 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1796,(R Z5308 u124 124),Z1796,Z1796⟩,⟨Z2665,(R Z6891 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z270,(R (R Z4128 u84 84) u90 90),Z270,Z270⟩,⟨Z1030,(R Z4912 u84 84),Z1030,Z1030⟩,⟨Z1977,(R Z5471 u124 124),Z1977,Z1977⟩,⟨Z2888,(R Z7128 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4307 u90 90) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),(R (R Z5076 u84 84) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,(R Z5742 u127 127),Z2189,Z2189⟩,⟨Z3390,Z7301,Z3390,Z3390⟩⟩,⟨⟨(R Z596 u75 75),Z4571,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R Z1578 u32 32),(R (R Z5186 u84 84) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2347 u125 125),(R Z6738 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3671,(R Z7588 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,Z7836,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R (R Z4796 u90 90) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1828 52),(R Z5353 u90 90),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2682 52),Z6939,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4179 u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,(R Z4938 u90 90),Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z5521,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7167,Z3018,Z3018⟩⟩,⟨⟨Z473,(R Z4358 u120 120),Z473,Z473⟩,⟨(R Z1282 u90 90),(R (R Z5099 u84 84) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2232,(R Z5780 u120 120),Z2232,Z2232⟩,⟨Z3449,(R Z7413 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z647,(R Z4619 u127 127),Z647,Z647⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5220 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2453 u127 127),(R Z6783 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3718,Z7636,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4044 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u90 90),(R Z4848 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z5378 u90 90),Z1871,Z1871⟩,⟨Z2764,Z7017,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),Z4238,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R Z5010 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2069,(R Z5564 u124 124),Z2069,Z2069⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7218 u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z509,Z4403,Z509,Z509⟩,⟨(R Z1390 u75 75),(R Z5132 u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2252,Z5824,Z2252,Z2252⟩,⟨Z3524,(R Z7452 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z699 u94 94),(R Z4692 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 Z1741 98),Z5259,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u121 Z2542 121),Z6813,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,Z7698,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7749 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R (R Z4731 u124 124) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5288,Z1765,Z1765⟩,⟨Z2651,Z6869,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4102,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z4892 u124 124),Z969,Z969⟩,⟨Z1924,(R (R Z5410 u90 90) u124 124),Z1924,Z1924⟩,⟨Z2850,Z7076,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),(R Z4278 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5059 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z5696 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7262 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z584,Z4531,Z584,Z584⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5167 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5866 u120 120) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,Z7515,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3895,Z7790,(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4763 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R (R Z5312 u124 124) u127 127),Z1808,Z1808⟩,⟨(R u52 Z2670 52),Z6896,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z286,(R Z4136 u84 84),Z286,Z286⟩,⟨Z1049,(R (R Z4918 u84 84) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5480 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z7140,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4314,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5080 u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2204,(R (R Z5750 u120 120) u124 124),Z2204,Z2204⟩,⟨Z3422,(R Z7322 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z615,(R Z4583 u124 124),Z615,Z615⟩,⟨(R u96 Z1585 96),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u48 Z2407 48),Z6745,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3677,(R Z7593 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4014,Z7845,(R u98 (R u65 Z65 65) 98)⟩,⟨Z864,Z4816,Z864,Z864⟩,⟨(R u52 Z1838 52),(R Z5359 u90 90),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2686 52),(R Z6961 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4186 u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z4948 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5529 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7179 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,(R Z4367 u127 127),Z484,Z484⟩,⟨Z1341,(R Z5105 u84 84),Z1341,Z1341⟩,⟨(R Z2239 u75 75),Z5790,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3471,Z7422,Z3471,Z3471⟩⟩,⟨⟨Z653,(R Z4639 u120 120),Z653,Z653⟩,⟨(R u1 Z1675 1),Z5231,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u48 Z2472 48),Z6789,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3738,Z7656,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z155,Z4054,Z155,Z155⟩,⟨Z921,(R Z4857 u124 124),Z921,Z921⟩,⟨Z1895,(R Z5382 u90 90),Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),Z7027,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4243 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5026 u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5578 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3318,(R Z7233 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z517,(R Z4412 u120 120),Z517,Z517⟩,⟨(R u96 Z1426 96),(R (R Z5136 u84 84) u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2256,(R Z5829 u120 120),Z2256,Z2256⟩,⟨Z3548,Z7458,Z3548,Z3548⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4702 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1749 98),(R Z5266 u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u121 Z2550 121),(R Z6829 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3806,Z7704,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7754 u28 28),(R u1 Z17 1)⟩,⟨(R u48 Z765 48),Z4741,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1782,Z5299,Z1782,Z1782⟩,⟨Z2657,Z6882,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4112 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R (R Z4901 u120 120) u124 124),Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5414 u90 90) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7097 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4290 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z5064 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R Z5705 u120 120) u124 124),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨Z3376,(R Z7275 u75 75),Z3376,Z3376⟩⟩,⟨⟨Z588,(R Z4546 u124 124),Z588,Z588⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5178 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2332,(R (R Z5871 u124 124) u127 127),Z2332,Z2332⟩,⟨Z3645,Z7552,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3955,Z7822,(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R (R Z4767 u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1816,(R (R Z5325 u90 90) u124 124),Z1816,Z1816⟩,⟨(R u52 Z2674 52),(R (R Z6907 u28 28) u75 75),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z290,(R Z4150 u84 84),Z290,Z290⟩,⟨Z1056,Z4923,Z1056,Z1056⟩,⟨(R u7 Z1995 7),(R Z5500 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7154,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4330,Z453,Z453⟩,⟨(R u57 Z1244 57),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z5757,Z2212,Z2212⟩,⟨Z3428,Z7378,Z3428,Z3428⟩⟩,⟨⟨Z628,Z4602,Z628,Z628⟩,⟨(R u96 Z1638 96),(R Z5200 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2415,(R Z6759 u75 75),Z2415,Z2415⟩,⟨Z3696,Z7613,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z4838,Z882,Z882⟩,⟨Z1849,(R Z5363 u90 90),Z1849,Z1849⟩,⟨Z2738,Z6979,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),Z4218,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1084 30),(R Z4964 u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u48 Z2038 48),(R Z5540 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3033 57),(R Z7193 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4382,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1365 u28 28),(R Z5110 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2243 48),(R Z5804 u120 120),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3500,Z7437,Z3500,Z3500⟩⟩,⟨⟨(R u30 Z660 30),(R Z4646 u127 127),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5248,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6796 u28 28),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3759,Z7674,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,(R Z4060 u90 90),Z162,Z162⟩,⟨Z935,(R Z4865 u120 120),Z935,Z935⟩,⟨Z1902,(R (R Z5389 u90 90) u127 127),Z1902,Z1902⟩,⟨Z2827,(R (R Z7043 u28 28) u75 75),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z336 7),(R Z4248 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5042,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5586 u124 124) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z7244 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z547,(R Z4418 u127 127),Z547,Z547⟩,⟨Z1461,(R (R Z5146 u84 84) u124 124),Z1461,Z1461⟩,⟨(R u48 Z2261 48),(R (R Z5836 u120 120) u127 127),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3564,Z7471,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R Z4707 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1753 98),Z5271,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6835,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3823,Z7717,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R Z7763 u28 28),(R u65 Z21 65)⟩,⟨(R u96 Z787 96),(R Z4751 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1790,(R Z5304 u120 120),Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6887,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,(R Z4118 u127 127),Z247,Z247⟩,⟨(R u52 Z983 52),(R Z4906 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1954,(R Z5429 u124 124),Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),Z7113,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R (R Z4302 u90 90) u120 120),Z387,Z387⟩,⟨Z1195,(R (R Z5070 u84 84) u120 120),Z1195,Z1195⟩,⟨(R u98 Z2164 98),(R Z5715 u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3384,(R Z7287 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z592,Z4554,Z592,Z592⟩,⟨Z1569,(R (R Z5182 u84 84) u127 127),Z1569,Z1569⟩,⟨(R (R Z2342 u110 110) u125 125),Z6724,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3661,(R Z7568 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u84 84),Z7829,(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z4778,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1824 52),(R Z5334 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2678 52),Z6925,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z294,(R Z4168 u84 84),Z294,Z294⟩,⟨Z1064,Z4933,Z1064,Z1064⟩,⟨(R u71 Z2010 71),(R Z5505 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7159,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z461,Z4347,Z461,Z461⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,(R Z5766 u124 124),Z2220,Z2220⟩,⟨Z3443,Z7398,Z3443,Z3443⟩⟩,⟨⟨Z635,(R Z4611 u120 120),Z635,Z635⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5206 u90 90) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2449 u112 112),Z6774,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3712,Z7623,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4038 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z4843,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1857 98),(R (R Z5372 u90 90) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6996 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4230,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z4977 u124 124),Z1103,Z1103⟩,⟨(R u48 Z2047 48),Z5553,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z3060 121),(R Z7199 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z499,Z4390,Z499,Z499⟩,⟨Z1378,(R (R Z5114 u84 84) u127 127),Z1378,Z1378⟩,⟨(R u48 Z2247 48),(R Z5809 u124 124),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3506,(R Z7446 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z679,(R Z4684 u120 120),Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z5255 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),(R Z6808 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3775,(R Z7688 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z166,Z4068,Z166,Z166⟩,⟨Z942,Z4870,Z942,Z942⟩,⟨Z1909,(R (R Z5395 u90 90) u124 124),Z1909,Z1909⟩,⟨Z2834,(R Z7050 u75 75),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z340 7),(R Z4255 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5046 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z5670 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,(R (R Z7251 u28 28) u75 75),Z3337,Z3337⟩⟩,⟨⟨Z553,Z4494,Z553,Z553⟩,⟨Z1487,(R Z5152 u84 84),Z1487,Z1487⟩,⟨Z2283,(R Z5856 u127 127),Z2283,Z2283⟩,⟨Z3572,Z7479,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z4715 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1757 98),(R Z5276 u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u52 Z2616 52),(R Z6844 u28 28),(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3829,Z7723,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R Z7736 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R (R Z4727 u120 120) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1762 98),(R Z5284 u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2629,Z6864,Z2629,Z2629⟩⟩,⟨⟨(R Z191 u84 84),Z4098,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z966 u84 84),(R Z4881 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1921,(R (R Z5406 u90 90) u124 124),Z1921,Z1921⟩,⟨Z2846,Z7069,Z2846,Z2846⟩⟩,⟨⟨(R u71 Z361 71),(R Z4267 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R (R Z5056 u124 124) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z5685 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R Z7258 u75 75),Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z4508 u124 124),Z564,Z564⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5159 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,(R (R Z5862 u124 124) u127 127),Z2295,Z2295⟩,⟨Z3609,(R Z7491 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,Z7783,(R u65 Z26 65)⟩,⟨(R u96 Z801 96),(R Z4758 u84 84),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1797,(R Z5309 u127 127),Z1797,Z1797⟩,⟨(R u52 Z2667 52),Z6892,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z272,(R Z4130 u84 84),Z272,Z272⟩,⟨Z1044,(R Z4913 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z5475,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2897 52),(R Z7130 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4308 u90 90) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u32 32),(R (R Z5077 u84 84) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2194,(R Z5744 u120 120),Z2194,Z2194⟩,⟨Z3412,Z7302,Z3412,Z3412⟩⟩,⟨⟨(R Z597 u75 75),(R Z4578 u120 120),(R Z597 u75 75),(R Z597 u75 75)⟩,⟨(R u96 Z1580 96),(R (R Z5187 u84 84) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2401,Z6741,Z2401,Z2401⟩,⟨Z3672,(R Z7590 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3994,Z7837,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R (R Z4797 u90 90) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1835 52),(R Z5354 u90 90),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2683 52),Z6940,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4180 u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,(R Z4940 u90 90),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z5524,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z7169,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z477,(R Z4362 u124 124),Z477,Z477⟩,⟨(R u30 Z1294 30),(R (R Z5100 u84 84) u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2236,(R Z5784 u124 124),Z2236,Z2236⟩,⟨Z3452,Z7416,Z3452,Z3452⟩⟩,⟨⟨Z649,Z4630,Z649,Z649⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5221 u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u48 Z2459 48),Z6786,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3733,Z7642,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4046 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z4850,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5379 u90 90) u120 120),Z1879,Z1879⟩,⟨(R (R Z2766 u118 118) u125 125),Z7021,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4239,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5015,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5574 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7221 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨(R Z1391 u75 75),(R Z5133 u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u48 Z2253 48),(R Z5825 u120 120),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3545,Z7454,Z3545,Z3545⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4695,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1743 98),Z5260,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2544 121),Z6814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3801,Z7700,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R Z7750 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R (R Z4732 u124 124) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R Z5289 u120 120),Z1770,Z1770⟩,⟨Z2652,Z6874,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R Z4893 u127 127),Z971,Z971⟩,⟨Z1928,(R (R Z5411 u90 90) u127 127),Z1928,Z1928⟩,⟨Z2851,Z7077,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z365 71),(R Z4280 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z5061 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,(R Z5699 u120 120),Z2131,Z2131⟩,⟨Z3372,(R Z7264 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z585,Z4535,Z585,Z585⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5169 u84 84) u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5867 u120 120) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,Z7516,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3903 u84 84),Z7791,(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4764 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,(R Z5318 u90 90),Z1813,Z1813⟩,⟨(R u52 Z2671 52),Z6897,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z287,(R Z4142 u84 84),Z287,Z287⟩,⟨Z1051,(R (R Z4919 u84 84) u124 124),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z5496 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z7141,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z436 u75 75),Z4316,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1235,(R (R Z5082 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2207,(R (R Z5752 u124 124) u127 127),Z2207,Z2207⟩,⟨Z3424,Z7329,Z3424,Z3424⟩⟩,⟨⟨Z620,(R Z4584 u124 124),Z620,Z620⟩,⟨Z1591,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1591,Z1591⟩,⟨(R u48 Z2409 48),(R Z6749 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3689,(R Z7594 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,Z7847,(R u65 Z66 65)⟩,⟨Z875,(R Z4823 u120 120),Z875,Z875⟩,⟨(R u98 Z1845 98),(R (R Z5360 u90 90) u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2719,Z6967,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R Z4192 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R Z4949 u90 90) u120 120),Z1079,Z1079⟩,⟨Z2030,(R Z5530 u124 124),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z7183 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4374,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1358,(R Z5106 u84 84),Z1358,Z1358⟩,⟨(R Z2240 u75 75),Z5791,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3472,Z7427,Z3472,Z3472⟩⟩,⟨⟨Z654,(R Z4642 u124 124),Z654,Z654⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5232 u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6790,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3739,Z7668,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,⟨Z922,Z4859,Z922,Z922⟩,⟨Z1897,(R Z5384 u90 90),Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z7030,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4244 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z5027 u124 124),Z1129,Z1129⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5579 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3319,(R (R Z7238 u28 28) u75 75),Z3319,Z3319⟩⟩,⟨⟨Z518,(R Z4414 u124 124),Z518,Z518⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5142 u84 84),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2258,(R Z5830 u124 124),Z2258,Z2258⟩,⟨Z3550,Z7468,Z3550,Z3550⟩⟩,⟨⟨Z705,(R Z4703 u124 124),Z705,Z705⟩,⟨(R u98 Z1750 98),(R Z5267 u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u121 Z2551 121),Z6832,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3808,Z7713,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7755 u28 28),(R u1 Z18 1)⟩,⟨(R u48 Z771 48),Z4742,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1787,(R Z5300 u120 120),Z1787,Z1787⟩,⟨Z2658,(R Z6884 u75 75),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4114 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z977 52),(R (R Z4903 u124 124) u127 127),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z5415 u90 90) u120 120) u124 124),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7098,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4291 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5065 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5706 u120 120) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3378,(R Z7279 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z589,(R Z4547 u124 124),Z589,Z589⟩,⟨Z1553,(R Z5179 u84 84),Z1553,Z1553⟩,⟨Z2334,(R (R (R Z5872 u120 120) u124 124) u127 127),Z2334,Z2334⟩,⟨Z3647,Z7558,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3963 u120 120),Z7823,(R u65 Z34 65)⟩,⟨(R u1 Z827 1),Z4772,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1817,(R (R Z5326 u90 90) u127 127),Z1817,Z1817⟩,⟨(R u52 Z2675 52),(R Z6912 u75 75),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z291,(R Z4151 u84 84),Z291,Z291⟩,⟨Z1058,Z4925,Z1058,Z1058⟩,⟨(R u7 Z1996 7),(R Z5501 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z7155,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,Z4334,Z456,Z456⟩,⟨(R u57 Z1248 57),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,(R Z5758 u120 120),Z2214,Z2214⟩,⟨Z3430,Z7383,Z3430,Z3430⟩⟩,⟨⟨Z629,Z4603,Z629,Z629⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5202 u90 90),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2438,(R Z6760 u75 75),Z2438,Z2438⟩,⟨Z3707,Z7615,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4031,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z885,Z4839,Z885,Z885⟩,⟨Z1851,(R Z5369 u90 90),Z1851,Z1851⟩,⟨(R (R Z2740 u54 54) u61 61),Z6985,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4222,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z4971,Z1088,Z1088⟩,⟨(R u48 Z2041 48),Z5542,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3034 57),(R Z7195 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4384,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1369,(R Z5111 u84 84),Z1369,Z1369⟩,⟨Z2244,(R Z5805 u124 124),Z2244,Z2244⟩,⟨Z3501,Z7439,Z3501,Z3501⟩⟩,⟨⟨Z663,Z4675,Z663,Z663⟩,⟨(R u65 Z1698 65),Z5249,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,⟨Z3760,Z7678,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,Z4062,Z163,Z163⟩,⟨Z938,(R Z4866 u124 124),Z938,Z938⟩,⟨Z1903,(R Z5391 u90 90),Z1903,Z1903⟩,⟨Z2830,(R Z7046 u75 75),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),(R Z4250 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5043,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5661 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z7245 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z548,Z4478,Z548,Z548⟩,⟨(R Z1473 u61 61),(R Z5148 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2270,(R (R Z5837 u124 124) u127 127),Z2270,Z2270⟩,⟨Z3568,Z7473,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z714 7),(R Z4711 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1754 98),Z5273,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u98 Z2596 98),(R Z6839 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3824,Z7718,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7765 u28 28),(R u65 Z22 65)⟩,⟨(R u96 Z790 96),(R (R Z4752 u84 84) u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1791,(R Z5305 u124 124),Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z6888,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z267,(R Z4119 u127 127),Z267,Z267⟩,⟨(R u52 Z986 52),(R Z4907 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u98 Z1957 98),(R Z5451 u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2877 u127 127),Z7121,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4303 u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u32 32),(R (R Z5071 u84 84) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u98 Z2171 98),(R Z5723 u124 124),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3385,(R Z7289 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R Z593 u75 75),Z4558,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1571,(R Z5183 u84 84),Z1571,Z1571⟩,⟨(R (R Z2344 u110 110) u125 125),Z6726,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3663,(R Z7578 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,Z7831,(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z4782 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R (R Z5337 u90 90) u120 120),Z1825,Z1825⟩,⟨(R u52 Z2679 52),Z6927,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z295,(R Z4171 u84 84),Z295,Z295⟩,⟨Z1067,(R Z4934 u120 120),Z1067,Z1067⟩,⟨(R u71 Z2012 71),(R (R Z5506 u120 120) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7160,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z462,Z4350,Z462,Z462⟩,⟨(R u121 Z1277 121),(R Z5093 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R Z5776 u120 120),Z2221,Z2221⟩,⟨Z3445,Z7400,Z3445,Z3445⟩⟩,⟨⟨Z641,(R Z4614 u124 124),Z641,Z641⟩,⟨(R u96 Z1649 96),Z5211,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6779,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3713,Z7626,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4039 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z4845,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1859 98),(R Z5373 u90 90),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2757,(R Z6997 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z325 71),Z4231,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z4999 u120 120),Z1105,Z1105⟩,⟨(R u48 Z2048 48),(R Z5556 u120 120),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z7210 u75 75),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z500,Z4398,Z500,Z500⟩,⟨Z1385,(R Z5128 u84 84),Z1385,Z1385⟩,⟨(R u48 Z2248 48),(R Z5812 u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3517,(R Z7448 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z680,(R Z4686 u124 124),Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5256 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,(R Z7690 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z185,Z4074,Z185,Z185⟩,⟨Z943,Z4871,Z943,Z943⟩,⟨Z1911,(R (R Z5396 u90 90) u127 127),Z1911,Z1911⟩,⟨Z2836,Z7053,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R Z4258 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5048 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5676,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,(R (R Z7252 u28 28) u75 75),Z3339,Z3339⟩⟩,⟨⟨Z555,Z4495,Z555,Z555⟩,⟨Z1490,(R (R Z5154 u84 84) u120 120),Z1490,Z1490⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5857 u120 120),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3574,Z7482,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1758 98),Z5277,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2619 52),(R Z6845 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3830,Z7726,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39962 ok39962)
